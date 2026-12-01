# M5: minimal maps and semantic Kempe closure

Implementation handoff for Sol, 2026-11-28. **M1–M5 are complete.**
The continuation records the next package and its checkpoint. [Current.md](Current.md)
The parent obligations are in
[MathematicalStages.md](MathematicalStages.md) and
[mathematical-plan.json](mathematical-plan.json).

The endpoint is an actual exterior trace family satisfying `kempeClosed`,
together with the minimal-map structure required for occurrence and contraction.
M6 still constructs a smaller eligible contraction, obtains its coloring, and
uses goodness and gluing to exclude a configuration. M8 assembles the finitary
4CT; M9 connects continuous drawings. Completing M5 does not complete those.

## Audit findings and implementation order

The previous M5 order concealed a dependency cycle: the reference's small-ring
Birkhoff argument uses Kempe closure, while M5.5–M5.11 were scheduled after
those small-ring results. Prove Kempe closure for **any** planar plain map with
a unique node-cycle perimeter and cubicity off that perimeter first. This does
not require a minimal ambient map, occurrence, or an extracted exterior.

Split M5.5 into a generic trace-family definition (M5.5a) and occurrence-to-patch
construction (M5.5b). Similarly M5.11a is general perimeter closure; M5.11b
specializes it to the actual exterior and goodness consumer. M5.5 and M5.11
become aggregate gates. Existing IDs retain their mathematical subject.

| Order | Packages | Closed consumer |
|---|---|---|
| 1 | M5.1.1–3 | Least counterexample and exact minimality-reduction interface |
| 2 | M5.2.1–2, M5.3.1–3 | Connectedness and cubicity of a minimal eligible map |
| 3 | M5.5a.1–2, M5.6.1–2 | Semantic finite trace family, palette/rotation laws |
| 4 | M5.7.1, M5.8.1–2, M5.9.1–3, M5.10.1 | Direct matching reconstruction for the two reductions |
| 5 | M5.11a.1–2 | General perimeter Kempe closure by map-size induction |
| 6 | M5.4.1–4 | Required small-ring/separator consequences |
| 7 | M5.5b.1–4 | Occurrence yields a semantic disk/remainder patch |
| 8 | M5.11b.1–2 | Actual exterior closure and direct use of diagram goodness |

These 31 packages are interfaces, not promises of 31 sessions. M5.4 and
M5.5b are substantial mathematics; the previous 1–2 stretch description of
exterior extraction was too optimistic. Contract gates below must be completed
before their proof code, not treated as solved merely by citing the reference.

## Nonnegotiable semantic boundary

The generator already composes semantic goodness proofs. M5 supplies the
mathematical family to which those proofs apply. Preserve that design:

| Needed object/result | Use | Do not introduce |
|---|---|---|
| Extendable boundary traces | Set selected from finite `traceSpace(n)` by existence of a coloring | List of a coloring search's accepted states |
| A Kempe witness | Actual noncrossing involution on active-port ranks | Chromogram program plus interpreter/soundness layer |
| Matching reconstruction | Restriction, conjugation, union and local mate rewiring | A trace of reconstruction instructions |
| Patch | Carriers, functions, injections and seam equations | A sequence of cut commands whose result is interpreted later |
| Small finite Birkhoff checks | Applications of semantic extension/closure/exclusion lemmas | Another `ctree`/`gtree` evaluator and a correctness induction |
| Minimality | Least natural size and quantified mathematical property | A search procedure for a counterexample |

Generic list folds and mathematical induction remain useful. A different
representation is justified only by a measured kernel-step improvement and an
explicit semantic interface. A reference's implementation strategy is not such
a measurement. No new admissions, even global ones, are authorized here.

## Exact main consumer

Existing definitions are in [words.c](../../definitions/four-color/words.c)
and [diagrams.c](../../definitions/four-color/diagrams.c). For `P` a set of
traces, `kempeClosed(n,P)` says:

1. P is a subset of `traceSpace(n)`.
2. Every four-color palette permutation sends every member of P back into P.
3. For each `t∈P` and nonzero direction d there exists a noncrossing matching m
   on `natCard(traceActive(t,d))` such that **every** m-compatible selection S
   satisfies `traceFlip(t,(d,S))∈P`.

The order is `forall (t,d), exists m, forall S`. Never choose m after S.
Selections are sets of **active-port ranks**, not raw word positions; bits
outside the matching carrier are ignored. A direction is one of the three
nonzero colors. `traceActive` contains positions whose edge difference is
different from d. Do not replace it by positions equal to d.

Proposed generic definition, to be given an ordinary getter:

```
T(M,r) = select(traceSpace(length(r)),
                t. exists k. mapColoring(M,k) &&
                             t = colorTrace(boundaryColors(r,k)))
```

Here use `toList(r)` consistently with the library; spell out the actual lambda
bindings in the definition. This is finite because traceSpace is finite; it
does not require the set of all arbitrary coloring objects to exist. Prove the
membership characterization under the perimeter hypotheses, including that a
proper coloring yields a valid nonzero closed trace. Do not merely select away
invalid traces and then assume this characterization without proof.

Target generic theorem:

```
valid(M) && planar(M) && plain(M) &&
nodePerimeter(M,r) && quasicubic(M,r)
    => kempeClosed(length(r), T(M,r))
```

Use the same list normalization/typing convention as the existing perimeter
getters. No connectedness, bridgelessness, face simplicity, global cubicity,
minimality, or supplied coloring is needed here. If P is empty, the closure
clauses are vacuous. If a trace belongs to P, its coloring witness supplies the
coloring premise required by M4's selected reduction.

For a concrete occurrence the eventual exterior is the same construction
on a proved remainder and correctly oriented ring. It is not a second notion
of goodness. Existing `diagramGoodAtTrace`/`diagramGood` quantify over all such
Kempe-closed families and can then be specialized directly.

## Start here: M5.1 — Least counterexample

### M5.1.1 — Empty/normalized maps and bounded bad sizes

**Checked.** Both C checkers accepted the five contracts below in fresh
finitary construction, continuation from M4, and saved-result reuse.

Search natural minimum and cardinal helpers before adding a minimizer. Existing
`minimal-map-eligible` and `minimal-map-noncolorable` only unpack minimality;
they do not prove existence. Inspect [maps.c](../../definitions/four-color/maps.c):
eligibility uses normalized selectors and the minimality measure is natural
dart cardinality.

Prove the empty normalized map is colorable, then transfer any counterexample
to a raw valid representative with the same size. Given a counterexample of
size N, select from N+1 those n for which an eligible noncolorable map of size n
exists. N witnesses nonemptiness. This avoids collecting all finite maps or
all their sizes into a set. Exit: bounded bad-size set and its witness property.

**Exact M5.1.1 contracts.** Write `size(m) = natCard(mapDarts(m))` and
`bad(m) = mapEligible(m) ∧ ¬mapColorable(m)` as notation for the current
predicates. The new unary predicate `mapBadAtSize(n)` means
`∃m. isFiniteMap(m) ∧ (bad(m) ∧ size(m) = n)`. The new unary set
`mapBadSizes(N)` selects `mapBadAtSize` from the ordinary set successor
`succ(N) = N ∪ {N}`. The witness size is free under the map quantifier.

| Theorem | Hypotheses and conclusion |
|---|---|
| `map-empty-carrier-colorable` | `mapDarts(m) = 0 ⇒ mapColorable(m)` for any object `m` |
| `map-empty-colorable` | `mapColorable(emptyFiniteMap)` |
| `map-counterexample-valid` | `¬mapColorable(m) ⇒ isFiniteMap(m) ∧ toFiniteMap(m) = m` |
| `map-bad-size-member` | `n ∈ mapBadSizes(N) ↔ n ∈ succ(N) ∧ mapBadAtSize(n)` for arbitrary `N,n` |
| `map-counterexample-bad-sizes` | `bad(m) ⇒ Nat(size(m)) ∧ (size(m) ∈ mapBadSizes(size(m)) ∧ mapBadSizes(size(m)) ≠ 0)` |

On an empty normalized carrier the coloring object `0` satisfies the
universal coloring clause vacuously. The valid empty record has that carrier
by the M4 validity and normalization laws. An invalid input normalizes to the
same record, so it is colorable too. Consequently a counterexample is already
a raw valid representative and normalization fixes it, preserving its size
and predicates. Selection membership is ordinary bounded set membership.
For a counterexample `m`, `size(m)` is natural by the cardinal library and
belongs to its own successor. Use `m` itself and reflexivity of its size as the
map witness, then infer the selected set is nonempty. M5.1.2 consumes this
set and the membership equation with the existing `membership-minimum` law.

### M5.1.2 — Least size gives the existing minimal predicate

**Checked.** `map-counterexample-exists-minimal` supplies the actual witness.

Take the least member n; choose its counterexample M. If an eligible smaller
map were noncolorable, its size would be a smaller member of the same bounded
set. Close the exact universal minimality clause, including totalized inputs.
Exit: every eligible noncolorable map implies existence of a minimal one.
No permutation enumeration or canonical map labeling is involved.

The next consumer is `bad(m) ⇒ ∃a. minimalMapCounterexample(a)` for
arbitrary object `m`. Apply `membership-minimum` to `n ∈ mapBadSizes(size(m))`.
The selected minimum lies in `succ(size(m))`. This successor is transitive
because `size(m)` is natural, so a size strictly below the selected minimum
is still in the bound. If an eligible smaller input is noncolorable,
`map-counterexample-valid` supplies its raw validity and
`map-bad-size-member` puts its size in the selected set. This contradicts
the minimum clause and proves the universal clause of the existing predicate.

The finitary challenge `map-counterexample-exists-minimal` keeps the
eligibility and noncolorability premises on the original arbitrary object.
Its witness is the map returned by `mapBadAtSize` at the selected minimum.
The universal comparison ranges over arbitrary objects, as in
`minimalMapCounterexample`. When comparing a smaller input, first transport
its size membership along the witness's exact size equation. The bound's
ordinal transitivity and raw validity under noncolorability then allow the
same bounded membership equation to be used in reverse.

### M5.1.3 — Native minimality reduction

**Checked.** `minimal-counterexample-reduction` is the provider used by the
native final assembler. Both C checkers accepted the finitary challenge and
the native fixtures. Only the minimality entry was removed from the fixture
inventories.

Prove `noMinimalMap => combinatorialFourColor` by contradiction and M5.1.2.
Validate the exact nodes produced by `require_no_minimal_map` and
`require_combinatorial_four_color` against
[assembly-laws.h](experiment/assembly-laws.h). Replace only the existing
`finite minimal-counterexample reduction (global)` admission through a proved
provider; preserve the native `true = implies(none,color)` statement.
Do not remove other final-assembly admissions. Exit: fresh/reuse checks and a
small final-assembly fixture with this one inventory entry discharged.

The nullary finitary challenge `minimal-counterexample-reduction` uses
the existing definitions `noMinimalMapCounterexample` and
`combinatorialFourColor`. Under the former, fix an arbitrary eligible
object. Its noncolorability would yield the minimal witness from M5.1.2,
contradicting the universal negation. Close the universal coloring clause
and return the native implication application with both definitions folded.
The native assembler fetches this theorem after proof recording begins, so
the certificate includes its derivation. Measure that preparation separately
from the final application and count only the other schemas in the assumption
inventory. The two endpoint definitions retain their existing recipe keys.

## M5.2 — Components

### M5.2.1 — Closed component restriction is eligible

**Checked.** `map-restriction-component-smaller` consumes
`map-restriction-valid`, `map-restriction-values`, `map-restriction-orbits`,
`map-restriction-planar` and `map-restriction-eligible`.

Construct a map by restricting the three permutations to a component. Reuse
M4 orbit/component closure and function restriction. Prove raw validity and
transport of its orbit families. Plainness, bridgelessness and precubicity
restrict directly. Planarity needs care: a globally zero Euler defect cannot
simply be assigned to each component without proof. Partition orbit families
by components and use nonnegativity of each component's Euler defect (M4.6)
to conclude each is zero. Prefer a reusable additive closed-component split.
Exit: eligibility and strict size decrease for a proper nonempty component.

Use the canonical finite record `mapRestriction(M,A)` with carrier `A` and
the restrictions of the normalized edge, node, and face graphs to `A`.
Its domain hypotheses are `isFiniteMap(M)`, `A ⊆ mapDarts(M)`, and
`mapClosed(M,A)`. Function restriction gives three endofunctions agreeing
pointwise with the old values on `A`. Transport the product equation within
`A` and apply `map-from-functions`. The orbit equality on `A` follows in
both directions from `orbit-least` and the same pointwise agreements.

For planarity use the M4 WalkupE preservation theorem and strong induction
on the size of the ambient carrier. If `A` equals the carrier, graph
restriction fixes all fields. `map-same-fields-planar` transports planarity
through equality of the normalized carrier and permutation graphs. The raw
validity predicate only inspects projections, so the proof uses field equality.
Otherwise choose `z` in the carrier outside
`A`. WalkupE leaves the carrier subset `A` and its three restricted graphs
unchanged because every relevant target from `A` still belongs to `A`.
The strictly smaller valid planar map therefore proves planarity of the
same restriction. This discharges the planarity obligation using the
existing Euler preservation result. Plainness uses the same restricted
values, while bridgelessness and precubicity use the orbit equality.
For a proper component, finite proper inclusion yields strict cardinality
decrease. For the connectivity consumer the component is `mapComponent(M,x)`
with `x` in the ambient carrier, which also proves the component is nonempty.

### M5.2.2 — Assemble colors and contradict disconnected minimality

**Checked.** `map-colorable-components` supplies the coloring witness.
`map-minimal-connected` derives nonemptiness and connectedness from
`minimalMapCounterexample`.

If every component is smaller, minimality colors each. Choose a coloring for
each component and define one finite coloring graph on D by using the chosen
coloring of C(M,x) at x. Equal components are the same argument to choice;
permutations stay in that component. Thus the glued coloring is valid.
Conclude nonemptiness and connectedness of minimal maps. This finite functional
construction avoids a recursively recorded component-coloring algorithm.
Reference alternative: `patch_gcomp` and
`minimal_counter_example_is_connected` in patch.v. Use the shorter existing
library route, not both. Exit: connectedness consumer under original minimality.

## M5.3 — Cubicity

### M5.3.1 — Isolate the valence-two reduction

**Checked.** `map-node-order-two-or-three` supplies the cases and
`permutation-orbit-two` gives the exact two-cycle. The
`map-suppress-two-valid`, `map-suppress-two-node`,
`map-suppress-two-face`, `map-suppress-two-edge` and
`map-suppress-two-orbits` theorems give the reduced map data.

Bridgelessness excludes a fixed node dart. Precubicity then leaves node orbit
size two or three. In the two case prove n(n(x))=x and n(x)≠x. The reference
`minimal_counter_example_is_cubic` uses **WalkupE(x), then WalkupE(n(x))**,
with the latter surviving in the first map. It is not the N-then-E perimeter
reduction. Reuse M4's elementary Walkup laws, not an incorrect paired wrapper.
Exit: exact surviving carrier and face/node transport for this reduction.

Write \(z=n(x)\), \(q=e(x)\), and \(r=e(z)\), and let \(H\) be
\(\operatorname{WalkupE}(\operatorname{WalkupE}(M,x),z)\).
The surviving carrier is \(D\setminus\{x,z\}\). Node skips leave
the node values of survivors intact since \(x,z\) form a whole node
orbit. Both face skips preserve the equivalence of surviving darts
in a face orbit. Use \(n(f(y))=e(y)\), obtained from the product
identity and the plain involution, to read the affected face steps.
If \(q\ne z\), the two old edge partners \(q,r\) survive and are distinct.
The old face steps \(q\mapsto z\) and \(r\mapsto x\) become
\(q\mapsto f(z)\) and \(r\mapsto f(x)\). The final product identity
then gives the new edge \(q\leftrightarrow r\). The checked builder reads
the two coupled WalkupE edge formulas, using the product identities to
rule out each face-target exception. All other survivor edge
values agree with the old ones. If \(q=z\), the removed set is closed,
both removed faces are singleton, and all survivor fields agree.

### M5.3.2 — Eligibility and coloring lift

**Checked.** `map-suppress-two-eligible` gives eligibility and strict size
decrease, and `map-suppress-two-colorable` constructs a coloring witness
from any proper coloring of the reduced map.

Prove the twice-deleted map remains planar, plain, bridgeless and precubic;
its dart count drops by two. Prove a coloring lift by assigning each old face
that meets survivors its survivor color. Faces with no surviving dart lie in
the removed pair; handle their possible singleton faces explicitly. Check edge
inequality at the exceptional darts once. Exit: the smaller eligible map and
conditional coloring lift, reusable without assuming the conclusion cubicity.

In the nonisolated case, use the survivor color at \(f(x)\) for \(x\)
and the color at \(f(z)\) for \(z\). The two new edge colors are distinct
on \(q,r\), and their new face successors have the colors assigned to
the removed partners. This supplies the two old edge inequalities.
In the isolated case, color the two singleton faces with \(0,1\).
Planarity is preserved by each WalkupE. Node orbits of survivors are
unchanged, so the precubic bound persists. The only new bridge test is
whether \(q,r\) share a face orbit. It would put \(q\) in the face orbit
of its old partner \(x\) because the old face step from \(r\) went to
\(x\).

### M5.3.3 — Minimality closes cubicity

**Checked.** `map-minimal-cubic` proves the three pointwise conclusions
under the original minimality predicate.

Apply minimality to that smaller map and lift its coloring, contradicting
noncolorability. Package node-orbit size three and n³(x)=x on D, with the
required distinctness consequences. Do not define eligibility to include these.
Exit: checked cubicity and the pointwise interface needed by later patches.

## M5.5a / M5.6 — Generic trace family and transport

### M5.5a.1 — Definition, membership and finite carrier

**Checked.** `map-trace-family-member` characterizes membership under
validity and the node-perimeter predicate. `map-trace-family-finite`
gives finiteness and the trace-space bound. `map-trace-family-empty`
handles both colorability cases at zero length.

Implement T(M,r) above with ordinary definitions only. Reuse
`map-coloring-clamped-finite` so coloring witnesses can be finite graphs when
needed, but do not enumerate these graphs. Prove membership iff a coloring
realizes the trace, under the precise perimeter hypotheses. Prove T finite and
of the stated trace length. Empty perimeter yields either the empty family or
the singleton empty trace according to colorability; do not assert every map
colorable to get that base. Exit: membership and witness extraction/introduction.

### M5.5a.2 — Incoming versus forward trace, once

**Checked.** `mapIncomingTraceFamily` selects from the same trace space
using `colorIncomingTrace`. Its witness contract is
`map-incoming-trace-family-member`. The image of this family under one
left rotation is exactly `mapTraceFamily` by
`map-incoming-trace-family-forward`. Both families read the same normalized
ring through the boundary-color operation. The induction uses the incoming
family. When wrapping from the last port to the first port, the right
rotation uses the bounded predecessor, inverse to the cyclic successor.

M4's `map-paired-trace-fixed` and `map-paired-trace-external` use
`colorIncomingTrace`; the public `colorTrace` is forward. Existing
`color-incoming-trace-forward` rotates incoming once to obtain forward.
Choose one internal convention for the induction, prove its family conversion
once, and use rotation transport to expose the public theorem. Do not repeatedly
unfold both definitions inside each flip proof. Exit: exact rotation direction,
ring convention and family equality recorded in a short interface document.

### M5.6.1 — Palette invariance

Relabel each finite coloring through a four-color permutation; existing palette
laws identify its trace with `tracePalette(t,p)`. Note this action is
`p(0) XOR p(e)` on differences, not p(e). Derive T invariance by the membership
characterization. Exit: the palette conjunct of kempeClosed, valid independently
of the induction. No case split into 24 permutations unless the library needs it.

**Checked.** `color-nonzero-xor-third` identifies the third nonzero color.
Translating the images of a palette permutation by its image of zero gives
`color-palette-affine-on`. `map-trace-family-palette` applies the resulting
word law to the relabeled finite coloring. Both C checkers accepted the
five-theorem chain in continuation, fresh construction, and saved-result reuse.

### M5.6.2 — Rotation covariance and active-port transport

Use `ring-rotate-trace` for color words. Also prove the matching/selection
transport under the **cyclic cut** induced on active-port ranks. Existing
order-isomorphism matching transport does not directly apply to a cyclic
rotation: it is not increasing in the old linear order. Prove noncrossing
preservation using the cyclic alternation criterion or explicit two-interval
cases, then conjugate mates and transport selections.
Exit: rotating a trace family transports the switch clause without choosing a
new matching per selection. Reuse this at rerooting and at the external seam.

For one left rotation, represent the positions and the active ranks by
cyclic successor graphs in the new-to-old direction. The rank graph is the
identity when the removed head is inactive and the cyclic successor
when the head is active. The latter follows by writing the source as
`cons(a,u)` and the rotation as `snoc(u,a)`. The ordinal prefix in the
tail loses one active rank when the head is active. The moved head
gets the last active rank.

For a crossing of the transported matching, write the ordered endpoints
as (i<j<m'(i)<m'(j)). If the largest endpoint does not wrap, all four
successors preserve their order and would cross in the old matching.
If the largest endpoint wraps, its old label is zero. Involutivity
then gives the old crossing at the pair ((0,operatorname{succ}(i)))
using (0<operatorname{succ}(i)<operatorname{succ}(j)<
operatorname{succ}(m'(i))). Transport compatible selections through
the same conjugating graph.

**Checked.** `matching-cyclic-conjugation` proves the two
crossing cases and composes with `matching-selection-transport`.
The normalized-list active-rank laws and `ring-rotate-cons` give the
cons and snoc interfaces. `map-trace-family-rotate` and
`map-incoming-trace-family-rotate` prove the image identities.
`trace-matching-rotate` conjugates one matching and transports every
compatible mask. `map-incoming-trace-family-reroot-switch` gives the
switch witness equivalence under arbitrary natural rotation.

For undoing a reroot, the switch law can be iterated forward through the
same cyclic period for the perimeter and trace. Their lengths agree.
The list identity needed is `rotateBy(concat(u,v),length(u))=concat(v,u)`
for a list `u`, proved by structural induction on `u`. The empty suffix
gives a full turn. This uses one rotation law for matching and masks in
both directions of the consumer.

## M5.7 — Use the completed reduction

### M5.7.1 — A consumer adapter, not another selection proof

From t∈T extract k, and apply `map-perimeter-selected-reduction` to (M,r),k.
It already returns the empty branch or z, rotation index, tail, raw-valid smaller
map H, new perimeter s, geometric hypotheses, strict decrease and the restricted
coloring. Keep this witness shared throughout the induction step. Check the
actual packed result in finitary-challenges.c before writing projections.
Exit: reduced-family membership for the restricted trace, with the two exact
trace shapes exposed by the M4 laws. No new Walkup execution object is needed.

The trace adapter uses the same coloring in both trace formulas. Its
agreement premise is reflexivity on the reduced carrier. The two prefixes
come from `map-paired-trace-fixed` and `map-paired-trace-external`. For
the external case the first two entries of the reduced trace are nonzero,
and their XOR is the nonzero first entry of the original trace. The XOR
diagonal law proves that the two entries are distinct.

**Checked.** `map-perimeter-reduce-trace` returns the chosen dart, rotation
index, tail, and a coloring realizing the rerooted trace. The smaller map
has the same coloring and its trace is a family member. The packed
geometry supplies the premises of `map-perimeter-trace-shapes`, which
exposes the two exact prefixes. Both C checkers accepted both statements.

## M5.8 — Fixed-face case: duplicate a difference

### M5.8.1 — Direct semantic duplicate-port lemma

M4 gives old incoming trace `[a,a] ++ u`, a≠0, and allows any prescribed
nonzero a when lifting a coloring of the smaller map. Fix direction d and a
matching m witnessing closure for u. Construct the old matching before S:

- a=d: the new positions are inactive; use the same active-port matching.
- a≠d: insert two leading active ports paired together, shifting m by two.

For any compatible S, the new pair is either flipped together or not flipped;
the output prefix is `[a',a']` with a' nonzero. Its tail is a compatible flip
of u. Use `matching-single-chord`, `matching-separated-union` and shift laws.
Exit: one lemma carrying the matching, mask restriction and exact flip equation.

Use the pointwise rank action on arbitrary normalized lists for the common
suffix. Its cons equation advances the mask by one rank only at an active
head. For the two inserted active ports the same equation applies twice.
The restriction keeps the mask bits of surviving ports and equates the
two bits on the new chord. The actual trace flip agrees with this list
action on valid traces.

**Checked.** `trace-matching-duplicate` supplies one matching, compatible
mask restriction, and the exact flipped prefix and suffix. It uses
`matching-prepend-pair` and `matching-prepend-pair-selection` in the active
case and `list-port-flip-cons` in both cases.

### M5.8.2 — Apply to semantic colorings

The smaller family's closure supplies a coloring realizing the flipped tail.
Use `map-paired-coloring-lift-fixed` with a', then
`map-paired-trace-fixed` to identify its trace. Introduce membership in T.
Exit: fixed-face switch closure with `exists m, forall S`, not one successful
recoloring. Do not build a new trace-validity proof for every individual S.

**Checked.** `map-perimeter-fixed-switch` obtains a smaller coloring for
the restricted mask, lifts it with the prescribed common difference and
introduces its trace into the old family. Both C checkers accepted the
duplicate and fixed-face laws.

## M5.9 — External-face case: merge adjacent differences

### M5.9.1 — Adjacent matching smoothing

Prove a reusable fact about a noncrossing matching whose first two ports are
0 and 1. Delete them. If they are paired, restrict the remaining matching.
Otherwise, let a=m(0), b=m(1); replace their two old edges by the edge (a,b),
then shift surviving labels down by two. Prove involution, no fixed points,
domain/image and noncrossing. This local rewiring is not merely restriction.

Given a selection S for the resulting matching, construct a selection S' for
the original with equal bits at 0 and 1: if paired, choose both false; otherwise
their common bit is the selection of their newly paired partners. Prove
compatibility and agreement on all remaining ports. Exit: matching plus a
uniform selection-lifting lemma. No extra enumeration of possible matchings.

The deleted block is the union of the two old chords at zero and one.
Each chord is invariant, so its union and carrier complement are invariant
by the existing selection laws. Restrict the old matching to that complement.
If the leading ports were paired, the complement is the whole surviving
interval. Otherwise their mates satisfy `1 < m(1) < m(0)`. A crossing with
the replacement chord would cross either `(0,m(0))` or `(1,m(1))` in the
old matching. Conjugate the repaired interval by the inverse shift by two.
The lift uses the same shift for all surviving bits. With a paired leading
chord choose both deleted bits false. With distinct mates use their common
bit in the repaired matching. The flip equation only needs bit agreement
within the tail's active carrier.

**Checked.** `matching-smooth-interval` proves the repair on surviving
ordinals. `matching-smooth-interval-selection` lifts each mask on that
interval. `matching-smooth-leading` and `matching-smooth-leading-selection`
give the relabeled matching, equal leading bits, and the exact surviving
rank agreement for the twice-shifted tail mask.

### M5.9.2 — Merge lemma for the three directions

M4 gives reduced incoming trace `[a,b] ++ u` and old trace `[a XOR b] ++ u`,
where a,b are distinct nonzero differences. Write c=a XOR b. A reduced matching
comes from the induction hypothesis for direction d. There are exactly three
cases d=a,b,c; derive that exhaustion from the four-color library once.

| Direction | Active prefix before → after merging | Matching and selection |
|---|---|---|
| d=a | b only → c | Same active ranks; carry the selected bit |
| d=b | a only → c | Same active ranks; carry the selected bit |
| d=c | a,b → none | Smooth the first two ports using M5.9.1 |

Prove the output trace equation and that the reconstructed first two differences
remain distinct and nonzero. In the last row equality of their selected bits
is essential: flipping both leaves their XOR unchanged. Derive all active-rank
maps explicitly; do not confuse the two raw prefix positions with two active
ports in the first two rows. Exit: semantic merge/flip lemma for arbitrary tail
and compatible mask. This replaces the reference's `gram_neg`/`gram_flip`
chromogram manipulation; those execution symbols are not needed here.

**Checked.** `trace-matching-merge` handles the three directions and exposes
one matching before mask selection. Each compatible mask supplies a smaller
compatible mask, two distinct nonzero differences, and one shared flipped
suffix. `list-port-flip-mask-agreement` gives equality on the suffix in
the smoothing case.

### M5.9.3 — Apply the external coloring lift

Use the lifted selection S' in the smaller family's closure; extract its
coloring. The distinctness conclusion from M5.9.2 supplies exactly the guard
of `map-paired-coloring-lift-external`. Then `map-paired-trace-external`
proves the merged trace is the required old flip. Exit: external-case switch
closure with one matching independent of the later choice S.

**Checked.** `map-paired-trace-external-prefix` identifies the two leading
differences of the newly realized smaller coloring. `map-perimeter-external-switch`
uses their distinctness to invoke the coloring lift and proves membership
of the required flip in the original family.

## M5.10 / M5.11a — General Kempe theorem

### M5.10.1 — Combine cases and undo rerooting

Combine the two closure implications, transport the selected matching and every
selection back through the one saved cyclic rerooting, and package the exact
quantifier order. Do not redo geometry or palette preparation for each mask.
Exit: an induction-step theorem assuming closure for the reduced map's family,
with the original trace/direction and original perimeter as conclusion.

**Checked.** `map-perimeter-switch-step` consumes the saved reduction
witness and the smaller switch. It chooses the appropriate lift and
transports the result to the original cut.

### M5.11a.1 — Strong induction on dart count

Prove the switch property for all valid planar plain quasicubic perimeters by
strong natural induction on #D. Eliminate a trace membership witness only after
fixing t,d; this supplies k to M5.7.1. If r is empty, use the empty matching and
empty flip with the original k. If T is empty, nothing is required. Otherwise
the strict smaller H is covered by the same hypothesis, regardless of H's
connectedness or bridgelessness. Exit: the switch clause without minimality.

**Checked for typed lists.** `map-incoming-trace-family-switch-typed` uses
strong natural induction on the carrier's dart count. The empty case
uses the empty matching and shows that every selected flip is the original
empty trace.

### M5.11a.2 — Close kempeClosed and test the consumer

Conjoin the trace-space and palette laws with M5.11a.1. Expose the public forward
trace convention via the proved conversion. Test a theorem applying
`diagramGoodAtTrace(D,t)` to T(M,r), under the explicit hypotheses t∈T and
equality of diagram/perimeter lengths. It must yield an actually extending
trace in T, not a “checked-good” disjunction or a recursive certificate.
Exit: generic closure and this conditional goodness consumer checked fresh and
on reuse. An actual occurrence-to-exterior theorem is still missing.

**Checked.** `map-incoming-trace-family-switch` transports the typed induction
through ring normalization. `map-perimeter-kempe-closed` proves the public
statement for the forward family. `map-perimeter-good-trace-hit` returns a
member satisfying `diagramExtensionAtTrace`, given the length equation and an
initial member satisfying `diagramGoodAtTrace`. Both C checkers accepted all
three modes.

## M5.4 — Small separators: an explicit preparation gate

This branch is larger than the old title suggested. The reference's Birkhoff
theorem says a simple rlink ring of length ≤4 cannot have a strictly interior
face on both sides; length 5 cannot have more than one on both sides. Use the
exact `nontrivial_ring` definition, not an informal vertex-cut replacement.

### M5.4.1 — Consumer ledger and semantic cut/sew interfaces

Read birkhoff.v, snip.v, revsnip.v, sew.v at the pinned revision. List which
results are actually consumed by embed.v, contract.v and the M7 rule geometry.
Starting candidates: Birkhoff at lengths 2–5, `double_dart`, `min_arity`,
spoke-ring simplicity/chordlessness, `fcard_adj_adj`, `fcard_adj_max`.
Confirm exact hypotheses and retain only required results/dependencies.

Define the needed disk regions and explicit snip/sew maps as semantic finite
maps. Prove that their injections satisfy M4's patch relation, that the maps
have the needed geometric properties, and the exact size formula. M4's
conditional gluing does not already construct these maps. Keep disk sides and
ring reversal explicit. Split this package further by its consumers if needed;
it is not a one-lemma adapter. Exit: an audited ledger plus proved cut/sew
interfaces, without occurrence-specific machinery or nontriviality assumptions
silently replaced by size guesses.

The pinned reference audit identifies the following consumers.

| Result | Consumer and relevant hypotheses |
| --- | --- |
| `Birkhoff` at size at most five | `embed.v` uses the one-face side of a five-ring to recover a spoke ring. `contract.v` excludes nontrivial rings of size at most four and handles a five-ring through its one-face side. The ambient map is minimal and the cyclic `rlink` list is face-simple. |
| `double_dart` | This is injectivity of the neighbor face along a fixed face. It follows from the nontrivial two-ring exclusion and supplies simplicity of the spoke ring. Its premises compare face orbits of both darts and of their edge images. |
| `scycle_spoke_ring`, `next_spoke_ring`, `diskF_spoke_ring`, `size_spoke_ring` | `embed.v` identifies the image perimeter around a remaining single face. `contract.v` uses the spoke ring and its simple face indexing for sparse contraction. |
| `chordless_spoke_ring`, `min_arity` | Chordlessness supports face-neighbor bounds. Minimum arity supplies pentagonality for `embed.v`, `contract.v`, `redpart.v`, `discharge.v`, and `unavoidability.v`. |
| `fcard_adj_adj`, `fcard_adj_max` | The first is used in the proof of the second. `contract.v` applies the second to distinct face orbits. These count common-neighbor face classes. The separate incidence count in `embed.v` and the triad counts retain darts. |

The cut uses the exact regions of `snip.v`. Write `R` for the range of
the normalized ring. Each root is `N⁻¹(y)` for a boundary dart `y`. An
inverse-node or face step may leave an ambient dart only outside `R`.
Their reachable region is `diskN`. The pure edge interior is `diskN \ R`.
The strict face regions are the portions of `diskN` and its ambient
complement that avoid `mapFaceBand(M,r)`. Nontriviality at threshold `m`
requires the image under `mapFaceOrbit` of each strict region to have
natural cardinality greater than `m`.

1. Extend bounded disk paths by a single link. At a boundary dart the
   inverse-node value is a seed. Elsewhere it extends a disk path. The
   finite inverse-permutation law gives node closure and recovers `R`.
   Both C checkers accepted `map-disk-seed`, `map-disk-step`, and
   `map-disk-node-closed` on fresh, continuation, and reused states.
2. A boundary dart `z` leaves by `N⁻¹(z) = F(E(z))`, then follows `F`
   to the next ring dart. `map-disk-contour-segment` provides the simple
   face path and proves that the only ring dart on it is its end.
   `map-disk-contour-values` provides the step graph `K` on the ambient
   carrier. Follow each segment inside the `K` orbit of the seed.
   The cyclic permutation of `R` makes this orbit cover the whole ring.
   Take the simple `K` path ending at `z`. The closing step to `N⁻¹(z)`
   makes its range equal to the orbit by `orbit-list-cycle-range`.
   To avoid the conflicting face prefix, show that the complement of
   the destination face outside the selected segment is `K`-closed.
   On that face, the final ring dart switches away from the face step.
   The only ring departure that enters that face is the predecessor
   `z`, and it enters at the start of the selected segment.
3. For `x ∈ diskN \ R`, set `e = E(x)` and `u = F(e) = N⁻¹(x)`.
   If the face orbit of `e` avoids `R`, it lies in `diskN` by face-step
   closure from `u`. Otherwise let `y` be the unique boundary dart on that
   face and `z` its cyclic predecessor. Write `s = N⁻¹(z)` and let `S`
   be the range of the simple segment from `s` to `y`. The segment
   starts at a disk seed and all steps before its end depart off the ring,
   so `S ⊆ diskN`. If `e ∈ S` and `e ≠ y`, this proves the desired
   membership. In the other case `u ≠ s` by node injectivity and
   `x ∉ R`. If `u ∈ S`, the predecessor of `u` on the segment lies in
   `S` and differs from `y`. Face injectivity makes that predecessor
   equal `e`, so this case is impossible.

   The simple face path from `u` to `s` stays in the complement of
   `S` until its last point. A face step from outside `S` can only enter
   at `s`, by the same predecessor property. The contour intersects
   this face only inside `S`, so the path meets the contour only at
   `s`. On the original disk path, a departure from the contour must
   be an inverse-node step: face agrees with the contour step away
   from the boundary. Propagate the following property along the disk
   path: a dart is on the contour or has a simple clink path outside it
   from some `a` with `N(a)` on the contour. Advance that path to `u`
   and then along the face path until the last link into `s`. Join the
   exterior path to the contour with that link. The two words have
   disjoint ranges, `N⁻¹(z) = s` is at the junction, and `N(a)` is on
   the contour after the junction or at it. Apply `map-planar-jordan`
   to exclude the ordered Möbius path. This proves edge closure of
   `diskN \ R`. Both C checkers accepted the contact theorem, the
   exclusion of the return path, and `map-disk-edge-closed`.
4. Construct the disk on `diskN` with its original node and ring edge
   successor. Construct the remainder on `D \ (diskN \ R)` with its
   original edge and reversed ring node successor. Away from the ring
   use the original fields. Recover face from inverse node and edge.
   The injections are identity graphs on the two carriers and the seam
   lists are `r` and `reverse(r)`.
   Use disjoint permutation blocks. The disk edge is the union of the
   original edge restricted to `diskN \ R` and the cyclic successor on
   `R`. The remainder node is the union of the old node restricted to
   `D \ diskN` and the inverse of the cyclic successor on `R`. The
   unchanged field on each side is a restriction to a closed carrier.
   The map constructor takes two permutations on a finite carrier and
   proves the product relation with `F = N⁻¹ ∘ E⁻¹`.
5. At a disk seam dart, the inverse edge is the previous ring dart, so
   the face step enters the selected contour segment. Off the ring the
   old edge and node inverses give the old face step. The intersection of
   the disk carrier with an ambient face is closed under the disk face
   step. Orbit minimality gives `map-snip-disk-face-orbit`. Equality of
   two disk face classes at boundary positions implies equality of their
   ambient face classes and of the indices. The remainder's inverse ring
   successor gives the cyclic successor on the reversed list. These
   establish the exact boundary predicates in `map-snip-patch-valid`.
6. For any valid patch, the mapped disk boundary has distinct entries
   by injection and the face-simple cycle. Its range has cardinality
   `length(r)`. Split the ambient carrier into the disk image and its
   complement, and the remainder image into that complement and the
   mapped boundary. Disjoint-union cardinality gives
   `|D| + length(r) = |D_disk| + |D_remainder|` in `patch-dart-count`.
   Both C checkers accepted the canonical patch and exact count in fresh,
   continuation, and reuse runs.
7. Construct the converse sew. Tag all disk darts and the remainder darts
   off its boundary, identifying each boundary dart of the remainder with
   its reversed disk index. The ambient edge uses the remainder edge on
   its image and the disk edge away from the seam. The ambient node uses
   the disk node on its image and the remainder node away from the seam.
8. Derive Euler orbit counts and side geometry. A remainder face step
   from `x` with `E⁻¹(x)` on the ring returns at its ring successor after
   the ambient segment from `N⁻¹(E⁻¹(x))`. The segment's interior lies in
   the deleted region. Away from this branch the face step agrees with
   the ambient face. The general first-return theorem saturates a
   remainder orbit by its skipped segments and proves that saturation
   is ambient-face closed. Its intersection with the remainder is
   exactly the starting remainder orbit. On the disk side, a simple
   ambient face path to its unique ring dart follows unchanged steps
   up to that dart. Disk darts in the same ambient face either share
   this terminal ring dart or lie in a face disjoint from the ring,
   where the face steps agree throughout. Both cut face classes equal
   their intersection with the ambient face.
   Count the resulting projected face families by intersecting ambient
   classes with the carriers. The projection on classes meeting the
   carrier is injective since distinct ambient classes are disjoint.
   The image families cover the ambient faces and overlap exactly in the
   classes meeting the ring. Disjoint closed block counts for edge and
   node each add one seam orbit. The disk is connected because its
   defining paths start at inverse-node images of the one seam edge
   orbit and their links transport to the disk. The remainder component
   containing the seam covers its carrier in a connected ambient map:
   its complement would be an ambient-closed subset missing the seam.
   Apply Euler nonnegativity on both sides and the sum equality.
   `map-snip-planarity` is checked for nonempty simple rlink rings in
   valid connected planar maps.
9. In a plain ambient map, reverse the list and apply the edge permutation.
   This gives another simple rlink ring. For a proper ring, the symmetric
   difference of the two disk node regions contains a boundary dart and
   is ambient edge- and node-closed. Connectedness makes it the entire
   carrier. The opposite remainder has the original disk carrier plus
   the opposite seam. Send each extra dart to the original ring successor
   of its edge partner. Use the exact face-orbit laws to extend a disk
   coloring along this representative and to restrict in the other
   direction. After one right rotation of the opposite perimeter, the
   boundary color words agree. Both C checkers accepted the complement
   identity, the coloring transfers, and `map-snip-reverse-cotrace`
   on fresh, continuation, and reused states.
10. The right rotation preserves length, making the cotrace equality an
    equality of entire trace families. Off the seam the remainder node
    orbit stays in the closed block where ambient and remainder node agree.
    Cubicity of the minimal ambient map gives remainder quasicubicity.
    Apply M5.11a to the canonical remainder and to the rotated opposite
    remainder. Both C checkers accepted `map-snip-remainder-kempe-closed`
    and `map-snip-disk-kempe-closed`.
11. The sewn disk boundary is edge-closed and its word is injective by
    face simplicity. The sewn remainder boundary is node-closed and
    its word is injective by the perimeter hypothesis. Both C checkers
    accepted these boundary laws. The sew construction uses tags 0 and 1.
    Let `H` and `J` be the disk and remainder injection images, `S`
    the tagged disk seam, and `P,Q` the tagged disk and remainder
    interiors. Verify `J = Q ∪ S` and the disjoint presentations
    `H ∪ Q = P ∪ J`. Conjugate the disk edge restricted to its
    interior and the entire remainder edge to the second presentation.
    Conjugate the entire disk node and the remainder node restricted to
    its interior to the first. The M4 patch witness retains both original
    maps and boundary words. The indexed reversal law identifies their
    mapped words, and the tag partition gives the required image cover.
    Both C checkers accepted `map-sew-patch-valid` and `patch-plain`
    in all three verification modes.

12. Derive face transport for every valid M4 patch before counting sewn
    faces. For a disk seam dart `z`, consider its disk face class and
    the ambient face class through its image. The disk darts of that
    class whose images lie outside the ambient class avoid the seam by
    disk face simplicity. This set is disk-face-closed: the disk face
    steps commute off the seam, and the ambient face class is closed
    under the inverse face permutation. If the set contained the
    disk face successor of `z`, it would contain that dart's entire
    disk face orbit, including `z`. Thus the image of the seam face
    step stays in the same ambient class. Orbit closure now transports
    all disk face classes to ambient classes. For a disk face avoiding
    the seam its image is already ambient-face-closed, hence exactly
    the corresponding ambient class.
13. Let `C` be a remainder face class. Saturate its image by adjoining
    the images of the disk face classes through its matching seam
    darts. A remainder face step landing off the seam commutes.
    On the seam the mixed face law factors that step through the
    successor of the matching disk dart. The ambient class through
    that successor contains the seam dart by the preceding disk
    transport. The saturation is ambient-face-closed. In a disk
    branch a nonseam dart uses the disk face law, and a seam dart is
    the same as the chosen start by face simplicity, so it uses the
    remainder branch. The saturation meets the remainder image
    exactly in the original class image, again by face simplicity.
    This proves the exact remainder orbit correspondence. Shared
    classes are then counted by the distinct disk faces at the seam.
    For a nonempty seam with both sides connected, the ambient map
    is connected because edge and node paths on each side stay
    connected after the seam changes. The Euler identity for these
    connected sides gives planarity of the sewn map.

The checked patch laws are `patch-disk-face-orbit`,
`patch-remainder-face-orbit`, `patch-disk-face-interior`,
`patch-face-count`, `patch-edge-node-count`, and
`patch-connected-components`. With connected planar sides and a nonempty
seam, `patch-planar-from-sides` constructs the Euler equality.
`patch-bridgeless-sides` gives both side implications, and
`patch-bridgeless-from-sides` uses disk boundary chordlessness to rule out
an off-seam bridge between two seam faces. Their consecutive seam darts
would give a bridge on the remainder. `patch-precubic` transports whole
disk node classes and the remainder node classes off its perimeter.

### M5.4.2 — Small replacement maps and direct finite boundary proofs

The reference has finite checks `Birkhoff2/3/4/5`. Their bases contain respectively
1,1,2,6 small replacement maps, with witness iteration bounds 1,1,4,10. These
numbers describe the reference, not Micromath step estimates. Decode only these
small maps into ordinary semantic definitions; prove validity, boundary shape,
size and extension facts using current map/coloring laws.

The reference uses `Birkhoff_check`, `ctree`, `gtree` and closure search. Do not
port their interpreter. First state the exact lemma about two Kempe-closed
boundary families, allowable replacement traces and compatible seam traces
which its check establishes. Use bounded host search only to discover a proof
sequence; emit direct applications of semantic palette/flip/extension lemmas.
Keep every family-membership or exclusion premise explicit. Do not enumerate
all subsets of traceSpace or all arbitrary exterior colorings.

This exact finite lemma is a **contract gate**, not a theorem already derived
by this plan. Validate each basis-map interpretation and the orientation before
coding the generator. There are at most 3^5 raw nonzero words before the closure
constraint, so a bounded semantic check is appropriate. No 633-graph run or
fresh SAT integration is needed. Exit: checked boundary lemmas with measured
generated/exported costs, no extra global admissions.

The finite contract uses two Kempe-closed families of length `n` in their
disk orientations. Each family meets the traces compatible with each
replacement's oriented node perimeter. The conclusion is a pair of
members related by reversal in the disk-to-disk convention. Equivalently,
exclusion of every reversed pair forces one family to miss a required
replacement. The reverse-cut law supplies the orientation used by
`patch-colorability`.

The concrete bases use adjacent-label edge transpositions and the following
node cycles and perimeter lengths. The face field is the inverse node after
the inverse edge. Each listed perimeter starts at its first displayed dart and
follows the node field.

| Basis | Darts | Perimeters | Needed constraint on a compatible disk trace |
| --- | ---: | --- | --- |
| Edge | 2 | `[0,1]` | Nonempty intersection |
| Triangle | 6 | `[3,1,4]` | Nonempty intersection |
| Four ports | 4 | `[3,1,0,2]` and its last-dart rotation | Constant or one of the two adjacent pairings, one pairing per orientation |
| Five ports | 8 | All rotations of `[7,1,4,3,6]` | The majority color occupies a specified cyclic adjacent pair, one pair per orientation |
| Wheel | 20 | `[15,4,8,12,18]` | The two singleton colors occur at adjacent positions |

For replacement geometry, check each face table against
`F(E(x)) = N⁻¹(x)`. Use the same checked edge and node applications to
reach the carrier from dart zero. For each permutation, verify the
discovered cyclic words with the list-cycle orbit theorem. Count the exact
orbit family by adjoining each distinct orbit once. Distinct cycles have
a dart in one cycle that is absent from the other. The three orbit counts
and the single component give Euler planarity. Each edge pair belongs to
two distinct face orbits. The nonperimeter node cycles have length three.
This proves quasicubicity of the replacement relative to its perimeter
for the sew theorem.

The trace entry law reads the XOR of consecutive boundary colors.
On the four-port and short five-port replacements the required repeated
differences are the same unordered pair of face colors. In the wheel
write `e_i` for equality of the colors at outer positions `i` and
`i+2` modulo five. Four consecutive outer vertices and the hub cannot
use five different colors, so `e_i ∨ e_(i+1) ∨ e_(i+3)`. Consecutive
outer colors differ, so `e_i` and `e_(i+2)` cannot both hold. These
five clauses and five exclusions force two consecutive `e`'s. Four
alternating colors then give three equal consecutive differences.

Use palette orbits of traces when comparing the two families. Nonzero
cyclic differences sum to zero in the two-bit group. At length two the
trace is constant. At length three all three colors appear. At length four
there is the constant orbit and the three pair partitions. A switch in a
constant four-trace in a different nonzero direction has all four ports
active. The only two noncrossing matchings pair adjacent cyclic positions.
Flipping either matched pair produces one of the two required pairings.
Thus two families meeting both four-port replacements have a common
paletted orbit stable under reversal.

At length five the multiplicities are three, one and one. Represent the
palette orbit by the unordered pair of singleton positions. Take a
matching in the direction of one singleton. Its four active ports omit
that singleton. Selecting the pair containing the other singleton moves
it to one of its two neighbors in the punctured cyclic order. In the
support graph each used vertex therefore has degree at least two. At
degree two its two neighbors must be consecutive in the punctured order.
The five rotated replacements require a supported edge disjoint from
every cyclic adjacent pair. This forces at least four used vertices,
since among any three vertices there is a cyclic adjacent pair.
The wheel requires a supported cyclic adjacent edge.

Reflect the second support graph in the five-cycle. If the supports
are disjoint, each shared vertex has degree exactly two in each graph,
and their union contains all four incident edges there. They cannot
omit the same vertex. If they omit distinct vertices, the three shared
vertices would each have one neighbor of each graph within their
triangle. A triangle has no degree-one spanning subgraph. If only the
second graph omits a vertex, call it zero. The first graph has all four
edges out of zero and a matching on the other vertices. Consecutivity
of neighbors in the punctured orders forces this matching to be
`{1,2},{3,4}`. The second graph then has no edge disjoint from
`{1,2}`, contradicting the corresponding replacement. The case with
the first graph omitting a vertex is symmetric.

If both supports use all five vertices, each is a five-cycle. A support
with an adjacent edge can be rotated to contain `{0,1}`. The other
neighbors at zero and one must be two and four in some order. If both
are equal, the support has a triangle component. If zero connects to
two and one to four, the punctured order at two forces a connection
to four, leaving position three isolated. In the remaining case zero
connects to four and one to two. The punctured order at two forces the
connection to three, which then connects to four. The support is the
original cyclic pentagon. Both supports have an adjacent edge by the
wheel condition, so both would be the cyclic pentagon. This contradicts
their disjointness.

### M5.4.3 — Small-ring contradiction

The checked size calculation uses the exact strict exterior face count.
Write `n` for the rim length, `o` for the number of strict exterior face
classes, and `D` for the canonical remainder dart count. The remainder
has `n+o` face classes. Its plain edge count and its node partition into
one perimeter and ordinary cubic nodes give `6F=D+2n+6` by Euler.
Consequently `D+6=4n+6o`. If `m ∈ o`, the checked lower bound is
`4n+6m ≤ D`. The bounds for lengths two through five are respectively
8, 12, 16, and 26, using `m=0` for lengths two through four and `m=1`
for length five. These exceed the basis dart counts 2, 6, 4, and at most
20. The checked `patch-replacement-smaller` transfers a strict comparison
of remainder sizes to the ambient maps of two valid patches with the same
disk size and seam length. It uses both exact dart-count equations.

The replacement-colorability consumer takes a valid minimal map `M`,
a nonempty simple rlink ring `r`, and a chordless boundary on its
canonical cut disk. Its replacement input `(B,w)` has a valid connected
planar plain bridgeless map, a node perimeter `w` of the length of `r`,
quasicubicity off `w`, and strictly fewer darts than the cut remainder.
The canonical disk and `(B,w)` meet the sew boundary data. Connectedness
and planarity of the cut disk give sewn planarity. The disk's ambient
bridgelessness, disk chordlessness, its inherited interior plainness
and precubicity, and the replacement's geometry give sewn eligibility.
The shared disk and seam identify both terms in the size comparison.
Minimality then colors the actual sewn map. Its patch restriction gives
a pair of actual colorings with compatible forward traces.

Snip along a hypothetical nontrivial short ring. Sew in the small replacement
map and prove eligibility and strict decrease before invoking minimality.
The two sides' actual trace families are Kempe-closed by M5.11a and the proved
orientation laws. Apply M5.4.2 to obtain compatible traces, glue with M4.9,
and contradict noncolorability. Handle a chord by smaller-ring induction when
the reference requires it. Exit: the exact Birkhoff consequences for lengths
2–5, not a generic assertion that all short cycles are forbidden.

The checked chord witness lifts an adjacency on the actual disk to an
ambient interior edge between nonconsecutive boundary faces. Cut the
bounded boundary word into complementary arcs, and add one chord dart
to each arc. The new links use the witnessed endpoint faces, and face
injectivity follows from the original boundary indices. The two new
node regions partition the original region. Pointwise partition
membership starts at the chord and is closed under node and edge, so
connectedness gives it throughout the carrier. Each child's band lies
in the parent's band. A parent strict exterior dart serves both children,
and a parent strict interior dart serves one. This gives a nontrivial
three- or four-ring at threshold zero, exactly where the smaller
exclusions apply. The verified length-five theorem retains threshold
one for the parent.

### M5.4.4 — Derive only downstream geometry

Derive `double_dart` from the length-two case, build the spoke ring from a face
orbit, and derive simplicity/chordlessness and face arity ≥5 using the small-ring
theorem. Prove required common-neighbor bounds with their actual face-orbit
counts. A triad counts darts in a face, not just distinct adjacent labels.
Exit: every retained ledger entry has a checked getter and an identified
occurrence/contraction/presentation consumer. Update the ledger if the audit
uncovers more; do not call the phase complete with those consumers still open.

For double-dart injectivity, let x and y lie on one face and let their
edge mates lie on one face. Distinct x and y give the simple two-ring
`[x,Ey]`. At a cubic node the face of `Nx` differs from both edge
faces of x by the identities `FE=N⁻¹` and `N³=1` and by bridgelessness.
Thus `Nx` is a strict interior witness. `N(Ex)` is a strict exterior
witness because `Ex` lies outside the ring and the disk node region.
The length-two exclusion identifies x and y.

Choose a simple face-permutation path from a dart to a predecessor in
its orbit. Closing the path gives a cyclic list with that orbit as its
range. Its checked list graph is a bijection from its length to the
orbit, giving the arity. The spoke word maps `FE` over the reversal
of this face cycle. Its successor is `F(FE(y))`. Face simplicity
uses double-dart injectivity in the original face orbit, after
transporting the spoke-face classes through `FE=N⁻¹`.

Let `C` be the center face, `N` the node permutation and `S=FE=N⁻¹`.
The rim is `S(C)`, and its band consists exactly of the faces adjacent
to `C`: `S(a)=F(E(a))` is in the face of `E(a)` for each `a∈C`.
Use `C ∪ N(C) ∪ S(C)` for the disk node region. Cubicity makes it
node-closed and puts the disk seeds in `N(C)`. The face step preserves
`C`, and sends `N(C)` into `S(C)`. Indeed, for `y=N(a)` with
`a∈C`, take a face predecessor `p∈C` of `a`. Then
`E(p)=N(F(p))=y`, so `N(F(y))=E(y)=p`. Disk links stop on the rim.
The least-region property yields one inclusion. Node closure of the
disk gives the other from its rim. Bridgelessness keeps `C` out of
the band. Each dart in `N(C)` has its face successor on the rim,
so it is in the band along with `S(C)`. The strict interior is
therefore exactly `C`.

Given a chord from the face of `y₁` to that of `y₂` with edge witness
`z`, form `[N(y₂), E(z), E(N(y₁))]`. Its faces are the center,
the face of `y₂`, and the face of `y₁`. The strict interior witness
is `N(E(N(y₁)))`, whose spoke-ring successor is `y₁`. The strict
exterior witness is `S(y₁)`, which shares a face with the spoke-ring
successor of `y₁`. Neither witness lies in the chord triangle's band,
because simplicity would turn coincidence with the face of `y₂`
into cyclic adjacency. Node closure and the exact edge-region law
put these two witnesses on opposite sides. Apply the three-ring exclusion.

For face arity, handle a spoke ring of length at most four by cases.
A strict exterior dart and the center supply the two witnesses for
Birkhoff. A one-dart rim would give an rlink from a dart to itself,
contrary to distinct edge faces. With empty strict exterior, every
face is the center or meets the rim. Give the center its own color.
Give distinct colors to two or three rim faces, and alternate the
two other colors along a square. The ambient chordless law excludes
every edge between same-colored opposite faces of the square.

For adjacent faces, represent the second face by a spoke dart of the
first. Its two cyclic neighbors represent all common-neighbor classes.
They are distinct because the rim is simple and has no period two.
For distinct nonadjacent faces, two distinct common neighbors form a
four-cycle with them. A four-cycle with neither diagonal would give a
simple four-ring by choosing an edge witness on each side. For a rim
dart `a`, the node successors of `a` and `E(a)` witness strict faces
on opposite sides. The third face at each endpoint is adjacent to
both edge faces, so a coincidence with either other rim face would
give a diagonal. Birkhoff excludes the four-ring. It follows that
three common neighbors would form a triangle on a chordless spoke
rim, forcing its successor orbit to have only three darts. This
counts face classes. Source perimeter incidences still require their
own dart counts.

## M5.5b — Occurrence to an actual exterior

Input is the existing occurrence predicate: a source embeddable map/ring and a
preembedding h into a minimal ambient map. The source has radius-two witnesses;
h is **not assumed injective**. Source structural checks alone do not supply a
disk partition. This is why the following work remains after M4.

### M5.5b.1 — Kernel morphism and local injectivity

Follow `embed_functor`, `cface_inj_embed` and the relevant simple-path/radius
arguments in embed.v. Prove edge preservation when both darts are in the kernel,
and injectivity along a kernel face. Use M5.4's small-ring consequences at the
specific obstruction; do not enumerate potential collisions of concrete labels.
Exit: semantic local morphism laws for arbitrary occurrence witnesses.

For face injectivity, first use the band-complement law to prove the
kernel is face-closed. The given face equation transports the whole
source orbit onto its ambient face. Equal arities then imply
injectivity on that orbit. A collision could be removed from the
finite source without changing the image, contradicting its cardinality.
For edge preservation, use the central darts from the given
preembedding. The local triangle completion step transfers
`FE=N⁻¹` through any two central edges at a cubic kernel node, giving
centrality of the third edge. The remaining proof must show that the
central connections fill the kernel. In the reference this uses a
simple rlink cycle with one exceptional dart, oriented to enclose a
node region contained in the kernel, and descent on that region.

The central cover and walk bridge the occurrence fields to this cycle.
Each kernel face contains a central representative still in the kernel.
If the edge mate of the initial dart is in the kernel, the walk may start
at that dart and end on any specified kernel face. The walk has a
nonempty tail contained in the intersection of kernel and central darts.
The first rlink only needs the face of the new start's edge mate to agree
with the face for the original start.

For loop erasure, induct by appending a dart. Keep a path with the same
terminal dart, a subrange of the original tail, and distinct face classes
in its tail. Append a dart on a fresh face directly. If its face already
occurs at index i, retain only the prefix before i and append the new
dart. The incoming rlink persists under changing its second dart within
one face. This construction preserves nonemptiness when the input is
nonempty. For a loop, start at the exceptional dart and target its face,
then move the terminal link from the last central dart to the exceptional
dart and omit that last central dart from the cycle.

The central predicate is stable under the source edge involution. When
the first loop has the wrong orientation, reverse the edge mates of its
darts and bring the exceptional dart to the head. The source perimeter
is a single node orbit disjoint from the loop's face band. Node closure
places the whole perimeter on one side of the loop, and face saturation
away from the loop's band places the entire perimeter face band on that
side. Select the orientation whose disk node region avoids this band.

For the descent, the disk nesting contract uses the two node regions
(P) and (Q). If every dart on the child rim is in (P), and every
dart on the parent rim omitted by the child is outside (Q), then
(Qsubseteq P). Apply leastness of (Q) to (Pcap Q). Its seeds lie
in both regions by inverse-node closure. Each allowed child step starts
off the child rim. The exclusion for omitted darts puts its departure
off the parent rim too, so the step stays in both regions. To make
containment strict, retain the parent's exceptional head as a witness
in (Psetminus Q). The two descent cases must supply these rims and
the omission witnesses using the actual source rlink paths.

Write the rooted parent cycle as ([x]+p), and let (u=Nx), (v=N^2x),
and (t=Eu). The list (p+[t]) is face-simple. Its last dart (t)
belongs to the face of (x), because (F(Eu)=x). The rlink from the last
parent dart to (x) therefore gives an actual path from (x) through
(p+[t]). The cubic rule disposes of the case where (u) and (v)
are both central.

* If (u) is central and (v) is exceptional, start at (Ev) and use
  the prefix of (p+[t]) before its first hit on the face of (Ev).
  If there is no hit, use all of (p+[t]). The first link can change
  its start since (F(Ex)=v) and (E(Ev)=v). The first hit supplies
  the closing link. In the no-hit case (Et=u) lies on the face of
  (Ev), which supplies that link instead. The only new darts
  requiring a parent-region proof are (Ev) and, when included, (t).
  The former follows from (vin P) and (v) off the parent rim.
  Inclusion of the terminal (t) implies the no-hit case, so (u)
  was off the parent rim and the same edge-region law applies.
  The test can use the original tail (p). The face of (Ev) is the
  face of (u), and bridgelessness makes it distinct from the face
  of (t=Eu).
* If (u) is exceptional, start at (t). Take a simple central walk
  from the face of its edge mate to the face of (t). Stop at the
  first entry whose face occurs in (p+[t]). This hit exists because
  the terminal face is the face of (t). Replace that entry by the
  unique same-face entry of (p+[t]) and follow the remaining parent
  suffix through (t). The new cycle starts at (t), so omit this
  final occurrence of (t) from its tail. The new prefix stays in
  the parent disk because each face before the hit avoids the faces
  of (p+[t]), which are precisely the parent rim faces.

In both cases the edge mate of the child head is noncentral and
distinct from the head by plainness. It is off the child rim, so
membership in (Q) would force its mate into the child edge interior,
contradicting the head's rim membership. Node closure then puts (x)
outside (Q). The remaining omitted parent rim darts form one arc.
In the first case it follows the first hit and ends at (t), on the
face of (x). In the second case it runs from (x) up to the retained
suffix. Along an rlink on either arc, membership in (Q) agrees at
both endpoints whenever its departure is off the child rim and its
destination face avoids the child rim. Face simplicity of the original
word and the first-contact condition supply those exclusions. This
propagates the exclusion of (x) through the omitted arc and permits
the nesting law.

**Checked.** `embedding-occurs-first-child` and the second-successor
builders supply the actual smaller disks. `embedding-occurs-exception-descent`
selects the applicable child. `embedding-occurs-kernel-edge-preserving`
excludes rooted exceptional disks by strong induction on their natural
cardinality. Its induction row quantifies the occurrence and the rooted loop
together. Both C checkers accepted the induction and the final edge equation
in continuation, fresh finitary construction, and saved-result reuse.

### M5.5b.2 — Full kernel injectivity and boundary extension

Prove the fullness/noncollision steps (`embed_full`, `pre_embed_inj`), then
extend h over the off-ring disk as in `embed_cases`, `embedE`, `embedN`,
`embed_inj`. The source face arity/radius hypotheses matter. Do not infer global
injectivity from a local face theorem. Exit: an actual injective disk embedding
with its exact carrier, boundary and permutation laws.

Use the source perimeter in two forms. The given word has distinct face
classes and is one node cycle. If both darts of an edge occur in it,
the inverse node step at the edge mate is the face step at the first
dart. That face step lies on the perimeter, so face uniqueness makes
the face a singleton, contrary to the source arity bound. Applying the
edge involution to the word in place gives the rlink rim of the off-ring
disk. The face of each new entry equals the face of the corresponding
node predecessor, so this rim has the same face band. An internal edge
with both faces in this band would split the disk. The two chord arcs,
their node regions, and the existence of a strict face on each side are
the inputs to the kernel connectedness argument. With that chord ruled
out, count the two actual perimeter incidences of a boundary face and
use the arity interval three through six to bound its incidences into
the kernel between one and four.

For fullness, let (c) be the source radius witness and choose a shared
intermediate face for each of (c,x) and (c,y). Choose edge darts (a,b)
on the faces of (c,x) respectively, with their mates in the first
intermediate face, and (d,f) for (c,y) with mates in the second one.
This gives the actual five-entry tail ([b,Ea,d,Ef,y]) starting at (Ex).
Every tail dart is in the kernel by face closure. Erase repeated ambient
face classes along the tail, using the surjectivity of each kernel face
and its local injectivity when a replacement has to be lifted back into
the source. A false ambient edge then gives a simple ambient ring of at
most five entries whose source path fails to close. Birkhoff and reversal
leave the cases with no strict face, or a pentagon enclosing one face.
The zero-face case uses a shorter chord child. In the pentagon case the
ring is the spoke ring of the enclosed face. The source node images of
its five darts lie in one boundary face and all five have edge mates in
the kernel, contradicting the incidence bound four.

### M5.5b.3 — Construct disk and remainder

Define their finite carriers and graph functions directly, establish validity,
and supply the two injections and oriented rings. Prove every conjunct of M4's
patch relation; reuse generic cut/sew laws when they match this carrier choice.
The reference anchors are `embed_disk`, `embed_rem`, `map_embr_ring` and
`embed_patch`. Do not store an embedding construction transcript.
Exit: the semantic patch theorem with its record layout usable by M6.

### M5.5b.4 — Remainder geometry and seam alignment

Prove planar/plain remainder and unique node-cycle boundary with cubicity off
it (`planar_embr`, `plain_embr`, `cubic_embr`). Audit the reference's global
`C_reducible` section hypothesis: it is used later for sparse contraction and
contract-coloring; do not import it into these geometric statements unless a
specific dependency actually needs it. On inspection the patch construction
precedes those uses, but each translated proof must preserve that separation.

Record the exact exterior cotrace orientation. Reference `embed_cotrace` is
`ring_trace(rotr 1 embr_ring)`, whereas other patch laws use rotated reversal.
Prove the equality tying this to the decoded diagram boundary; do not identify
these rings by host names or silently reverse the trace. Exit: a proved family
definition and seam interface, independent of any assumption that it is nonempty.

`mapOccurrenceCotrace` is the actual remainder family on the right-rotated
perimeter. `mapOccurrenceDecodedExterior` is the family on the mirror
remainder and its mirror perimeter. `embedding-occurs-exterior-orientation`
identifies the latter with the image of the cotrace under reversal followed
by left rotation. `embedding-patch-disk-colors` identifies the source disk
trace with the right rotation of the source trace. Together these equations
give the exact rotated reversal required by `patchTraceCompatible`.

## M5.11b — Close the exterior consumer

### M5.11b.1 — Specialize closure

Apply M5.11a to the remainder and transported boundary. This should be a short
application of global facts, not another Kempe induction. Conclude the exact
`kempeClosed(length(sourceRing), exteriorFamily)` statement using the proved
length equality. The family may be empty until M6 supplies a trace from a
reduced-map coloring. Do not assume its nonemptiness to simplify this proof.
Exit: closure for the actual occurrence, fresh/continuation/reuse checked.

### M5.11b.2 — Goodness-to-gluing integration

Maintain one M6-facing conditional consumer throughout development:
given the occurrence in a minimal map, a trace t in the actual exterior family,
and the computed semantic goodness for the corresponding decoded diagram,
derive an extending trace u in the same family. Extract its interior and
exterior coloring witnesses, align the seam by the proved trace/palette law,
and apply patch gluing to contradict minimal noncolorability.

The diagram-to-source-map coloring adapter must be an actual theorem: M4's
decoded graph equations help, but do not by themselves identify graph vertex
colorings with map face colorings. Inspect the existing M2 extension-witness
interface and prove any missing pointwise transport once. Preserve hypotheses
about the initial t and goodness. They are M6's remaining obligations, not
new M5 admissions. Exit: this conditional integration theorem is checked and
its exact remaining premises are documented for M6.

`encoding-occurs-good-contradiction` takes the exact encoding premises,
an occurrence in a minimal ambient map, and a trace in
`mapOccurrenceDecodedExterior` with `diagramGoodAtTrace` for the decoded
diagram. `encoding-diagram-labeling` derives the source face labels,
edge images, and ordered ring from the structural and encoding equations.
The generic adapter `map-diagram-coloring-pullback` constructs the source
map coloring and proves equality of the decoded and source traces.

## Existing interfaces and reference navigation

Use [proof-search.py](../../tools/proof-search.py) to inspect statements, not
just names. Useful existing challenges include:

- `map-perimeter-selected-reduction`, `map-paired-coloring-restrict`,
  `map-paired-coloring-lift-fixed`, `map-paired-coloring-lift-external`,
  `map-paired-trace-fixed`, `map-paired-trace-external`;
- `color-incoming-trace-forward`, `ring-rotate-trace`, palette/trace laws;
- `matching-shift-transport`, `matching-shift-forward`,
  `matching-selection-transport`, `matching-restriction`,
  `matching-single-chord`, `matching-separated-union`,
  `matching-enclosed-union`, `matching-first-reconstruction`;
- `map-coloring-clamped-finite`, `map-xor-coloring`, map orbit/component facts,
  and the patch trace/gluing laws from M4.

Do not assume that these include adjacent-port smoothing or cyclic-cut matching
transport: those are explicit new obligations above. Keep generic matching
facts in the matching library and general finite-map restriction in its map
module; keep the new perimeter induction separate from native certificate code.

Reference revision is `c1d6b1cd5288bea4b067aac13cdde3c18dffe018`, hashes in
[data/reference.sha256](data/reference.sha256). Fetcher:
`python3 prover/four-color/data/fetch-reference.py`. M5 adds only four small
sources (about 92 KB combined): birkhoff.v, snip.v, revsnip.v, sew.v.
These are reference arguments, not imported kernel facts.

| Topic | Reference anchors |
|---|---|
| Cubicity | coloring.v: minimal_counter_example_is_cubic |
| Connectedness | patch.v: patch_gcomp, minimal_counter_example_is_connected |
| General closure | kempe.v: Kempe_map, local invh_col_s; compare trace conventions |
| Short rings | birkhoff.v: Birkhoff_valid, Birkhoff2/3/4/5, Birkhoff, double_dart, min_arity |
| Cutting/sewing | snip.v, sew.v, revsnip.v: snip_patch, sew_map_patch, nontrivial_ring, ring_disk_closed |
| Occurrence extraction | embed.v: embed_functor, pre_embed_inj, embed_inj, embed_patch, cubic_embr, embed_cotrace, embed_closure |

## Workflow and acceptance

Start from the latest checked M4 state; do not assume a retained path still
exists. Keep all artifacts within the 5 GB limit and managed proof-dev tree.

```sh
python3 tools/proof-dev.py latest four-color-finitary
python3 tools/proof-search.py minimum --kind theorem
python3 tools/proof-search.py --card map-perimeter-selected-reduction --kind theorem
python3 tools/proof-plan.py prover/four-color/mathematical-plan.json --focus M5.1 --source-only
```

After registering an actual challenge, use its name in place of NEW-CHALLENGE:

```sh
python3 tools/proof-dev.py four-color-finitary NEW-CHALLENGE \
  --state STATE.umd --fragment finitary --profile
python3 tools/proof-dev.py four-color-finitary NEW-CHALLENGE \
  --fragment finitary --mode verify --profile
```

Run the kernel-backed `check-solution` and the alternative **C** checker built
from `implementations/check.c` at milestones, using existing four-color test
harnesses. Do not run the educational Python checker. `proof-dev.py` itself
currently invokes check-solution only: do not report “both checkers” without
the additional C check. Extend the relevant targeted regression instead of
running the full catalog. Follow its existing file/stdin convention; do not
assume the independent executable has check-solution's CLI.

Record generated calls, exported steps, bytes, time, and named preparation
versus target costs. Shared global preparation and a theorem application are
different measurements. For new finite checks, also report number of instances
and reuse of templates. Compare identical inputs and starting theories. A plan
alone has no kernel-cost saving measurement.

Update Current.md and the DAG after a checked consumer; keep planned contracts,
implemented callbacks and independently checked proofs distinct. Save a short
interface note for incoming/forward orientation, active-rank maps, and the
exterior seam. Do not repeatedly rediscover these from expanded terms.

### Copyable Sol assignment

> Complete the next unfinished package in prover/four-color/M5-Sol.md, starting
> with M5.1.1. Read Current.md and the exact library statements first. Write the
> target, hypotheses and short mathematical argument before coding. Use semantic
> theorem composition and the existing M4 interfaces; no new admissions, trace
> interpreter, universes, or changes to kernel/implementations/axioms. For a
> contract gate, extract the exact missing statement rather than pretending it
> is routine assembly. Preserve native certificate shapes and measure preparation
> and application costs separately. Verify fresh/continuation/reuse and the two
> C checkers at milestones, not the Python checker. Update the continuation and
> DAG with the checked consumer and next obligation. Leave Mathematics.md to the
> user, preserve unrelated work, and keep the workspace below 5 GB.

### M5 completion gate

All of the following are required: least counterexample and native reduction;
connectedness/cubicity; the audited small-separator consumers; generic perimeter
Kempe closure; occurrence-to-patch/exterior geometry; actual exterior closure;
and the conditional goodness/gluing consumer with M6 premises explicit.
Neither a conditional closure assumption nor a closure theorem for an abstract
family alone completes M5. No full multi-gigabyte proof export is needed here.
