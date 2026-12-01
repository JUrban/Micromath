# Matching transport contracts (M3.7)

The consumer is M3.8: restricted matchings retain their original ordinal labels;
the factor recurrence needs initial segments. Use one relabeling construction,
then specialize it to the two interval shifts. No port enumeration is needed.

For set-sized functions, define `graphConjugate(f,m)` as the graph on `image(f)`
with value `f(m(inverse(f)(b)))`. Off-domain behavior is total but unspecified by
the evaluation theorem. This is a general function-library operation.

1. `injective(f) && x in domain(f)` implies
   `graphConjugate(f,m)(f(x)) = f(m(x))`. No validity premise on m is necessary.
   Its graph is always functional and its domain is always image(f).
2. Assume `noncrossingMatchingOn(domain(f),m)`, injective f, and, for all paired
   x,y in domain(f), `x in y = f(x) in f(y)`. Then
   `noncrossingMatchingOn(image(f),graphConjugate(f,m))`.
   Image witnesses pull arbitrary target ports back. The shared value equation
   transports the fixed-point-free involution; involution gives injectivity and
   surjectivity. Each prohibited crossing pulls back to a prohibited crossing.
   Neither finiteness nor ordinalness is needed for this generic statement.
3. Invariant selections transport through the same bijection. A convenient
   intermediate contract pulls an arbitrary target mask T back to
   `select(domain(f), b. f(b) in T)`. Membership outside the carrier is irrelevant.
4. Specialize order isomorphisms to open chord intervals, including empty ones:
   the inside shift is i -> i+1; the outside shift is i -> i+(j+1).
   Prove range/domain and order equivalence from existing natural arithmetic.
   M3.8 separately supplies the restricted matching and its invariant masks.

Items 1–3 and the uniform interval transport in item 4 now have checked proofs.
The exact chord-size/endpoint equations are consumers in M3.8, not claimed here.
The arithmetic shift theorem is unconditional: both count and offset use toNat.
All reports and current status are linked from the plan and continuation record.

Prepare pointwise evaluation once. General function recipes use raw graph
application; change that small view explicitly at the named boundary. Rewriting
matching predicates through a carrier equality uses `fol_object_congruence`,
not generic `logic_eq_argument`: their definitions contain quantified bodies.
Unfold only the small naturalShift wrapper when adapting the arithmetic theorem;
keep integer addition and recursive arithmetic folded.

For M3.8, take n to be the original carrier and j=m(0). Prefer additive
size witnesses: j=1+a and n=(j+1)+b, with a,b natural. The existing
natural-add-remainder theorem supplies them from the endpoint bounds. This
avoids importing signed subtraction/order normalization merely to measure an
interval. Identify [1,j) and [j+1,n) with the translated intervals of counts
a and b, then invoke matching-shift-transport. If a later native consumer
requires subtraction notation, prove that conversion once at that boundary.

## Checked decomposition and original-label reconstruction

`matching-first-decomposition` has the same premise as `matching-first-split`:
matching(n,m) and 0 in toNat(n). It returns one paired existential (a,b), with
both sizes natural, j=m(0)=1+a and toNat(n)=(j+1)+b. The two conclusions are
matching(a, conjugate(inverse(shift(a,1)), restrict(m,(0,j)))) and the analogous
outside matching with shift(b,j+1). No subtraction evaluation is used.

`matching-shift-forward` takes matching(a,m) to matchingOn([k,k+a),
conjugate(shift(a,k),m)), with a,k normalized by the shift definition.

`matching-first-reconstruction` takes j in toNat(n), 0 in j, and matchings
on the *original-label* intervals I=(0,j), O=toNat(n) minus successor(j).
Its result is matching(n, (chord(0,j) union mi) union mo), where
chord(a,b) is the graph {pair(a,b)} union {pair(b,a)}.

Reusable gluing contracts:

- Disjoint union: matchingOn(A,f), matchingOn(B,g), disjoint(A,B), and no
  cross-block crossing (both orientations, one paired quantifier) imply a
  matching on A union B with graph f union g.
- Separated union: replace the last two premises by all a in A,b in B: a in b.
- Enclosing chord: matchingOn(S,m), a in b, and all x in S: a in x and x in b
  imply a matching on {a,b} union S, with graph chord(a,b) union m.
- Single chord: a!=b suffices, without ordinal or finiteness hypotheses.

These are proved mathematical lemmas, not graph-specific generated checks.

## Remaining M3.8 gate

This gate is now closed (2026-11-27), with ordinary finitary proofs:

1. `matching-pair-reconstruction` composes the forward shifts with original-label reconstruction. For natural
   a,b put j=1+a, n=successor(j)+b. `natural-add-interval` supplies naturalness
   and prefix inclusion, hence 0 in j and j in n. `ordinal-positive-tail`
   identifies (0,j) with j minus one. Normalize toNat only using its identity
   theorem. The two shifted matchings then fit reconstruction exactly.
2. `matching-first-round-trip` recovers an original matching when the inputs
   are its restrictions. The conjugation round trip uses `fun_extensionality` and
   `fun_conjugate_value`, using injectivity and equal domains explicitly;
   a mere subset of the relabeling domain is insufficient because conjugate
   constructs a graph on the whole target carrier. Use disjoint restrictions
   and endpoint values to identify the reconstructed graph. This also fixes
   the pointwise interfaces needed by the weighted factor, without enumeration.
3. Next: the arbitrary-Boolean weight-factor/selection recurrence, M3.9.

Reports: `build/proof-dev/m3-decomposition-chain` plus the individual
`m3-matching-union3`, `m3-separated-union`, `m3-single-chord2`,
`m3-enclosed-union2`, `m3-graph-union4`, `m3-positive-tail`,
`m3-ordinal-separation`. Historical artifacts may be retired; compact reports
remain. The final integration report is `m3-reconstruction-complete2`, with
424,458 exported steps / 4,471,715 bytes across its two continued certificates.
All consumers pass fresh/continuation/reuse and both checkers. Equal-domain
conjugation in both directions, restriction union, full-domain restriction and
singleton restriction are reusable ordinary function-library results.

## Weighted first-chord consumer

The following M3.9 laws are checked in `m3-weighted-assembly-final`:

- `color-matching-product-cut`: for a,b natural, j=1+a,
  length(W)=succ(j)+b, and M(j)=0, split product(W,M) into chord(W,M,0),
  the a weights at indices 1+i, and the b weights at succ(j)+i.
  Splitting, removing the final neutral weight, and extracting the head use
  existing bounded-conjunction equations; there is no new product induction.
- `color-matching-product-subgraph`: a local permutation on n, translated
  by k into a functional supergraph G, has the same weights as G on that
  interval. The sliced word is `functionGraph(n, i. W[k+i])`, with W
  normalized. No word-length bound is needed for this total lookup identity.
- `color-matching-product-join`: for matchings u on a and v on b, take
  I=conjugate(shift(a,1),u), O=conjugate(shift(b,succ(1+a)),v), and
  G=({(0,1+a),(1+a,0)} union I) union O. If length(W)=succ(1+a)+b,
  product(W,G) equals its first-chord weight times the two sliced products.
  Functionality follows from `matching-pair-reconstruction`; the two pieces
  enter G by `set_union_inclusion` and the shared subgraph value law.
- `color-matching-product-decomposition`: for a nonempty matching on length(W),
  one paired existential supplies `(a,b,u,v)` satisfying the above size/matching
  conditions and the product equality for the original graph. This uses
  `matching-first-round-trip` and the join law, not a second graph induction.

The native factor equation is now proved and integrated (`m3-factor-complete`).
For W=cons(v,R), its direct semantic proof uses:

1. Translate the first mate 1+a into the offset a in R, prove a<length(R),
   and its even parity. Reuse first-split and natural successor/parity laws.
2. Identify the a-entry slice of W at offset 1 with the prefix of R; identify
   the b-entry slice at offset succ(1+a) with R's suffix after a. The length
   equation and reverse-index partition identify b. Reuse function extensionality,
   cons indexing and `color-matching-suffix-cons`; do not unfold recursion.
3. The first chord has the head/tail bit comparison and row distance a.
   The existing `reverse_first` argument in matching-choices.c proves the
   requisite reverse-index identity by cancellation; share it if needed.
4. Prove the two raw-join upper bounds, using weighted decomposition for one
   direction and join for the other. Keep the bounds as exact Boolean
   equalities, not implications between rounded weights. Native C then applies
   the resulting factor equation, with its existing application shape.

These are the checked `color-matching-first-offset`, `...cons-slices`,
`...first-weight`, `...cons-join`, `...factor-upper-bound`,
`...factor-weighted-bound`, `...factor-cons-bound`, and `...factor-cons`
theorems. The list identity is shared as `list-tail-prefix-graph`.
Two weighted upper-bound applications handle the independent smaller
matchings; no enumeration bijection or new induction is needed. The exact
native first-factor equation now comes from the ordinary theorem getter.
