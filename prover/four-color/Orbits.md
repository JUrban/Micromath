# Finite orbits and components (M4.2)

Implemented in [orbits.c](orbits.c), with statements in
[finitary-challenges.c](../../definitions/four-color/finitary-challenges.c).
All 38 statements use the finitary fragment, with no additional assumptions.
Retrieve them through `require_four_color_finitary_theorem` as usual; loaded
theorems are validated and reused. The generic permutation facts do not depend
on map geometry or the four-color computation.

## Contracts

Write `O(a) = finiteOrbit((D,p),a)`. Its existing definition selects the points
of `D` belonging to every `p`-closed subset of `D` containing `a`, and explicitly
requires `a ∈ D`. `closedUnder(A,p)` means `p(a) ∈ A` for every `a ∈ A`;
application here is graph application, not application of a kernel symbol.

| Theorems | Contract |
|---|---|
| `orbit-subset`, `orbit-self`, `orbit-outside` | `O(a) ⊆ D`; `a ∈ D ⇒ a ∈ O(a)`; `a ∉ D ⇒ O(a)=0` |
| `orbit-least` | `A ⊆ D ∧ a ∈ A ∧ closedUnder(A,p) ⇒ O(a) ⊆ A` |
| `orbit-transitive` | `b ∈ O(a) ⇒ O(b) ⊆ O(a)` |
| `orbit-closed` | `closedUnder(D,p) ⇒ closedUnder(O(a),p)` |
| `permutation-closed-carrier` | `permutationOn(D,p) ⇒ closedUnder(D,p)` |
| `permutation-closed-restriction` | If `D` is finite, `p` permutes `D`, and `A ⊆ D` is closed, then `image(restrict(p,A))=A` |
| `permutation-closed-complement` | Under the same hypotheses, `D \ A` is closed |
| `orbit-symmetric`, `orbit-equal` | For a permutation of finite `D`, `b ∈ O(a) ⇒ a ∈ O(b)` and `O(a)=O(b)` |
| `orbit-disjoint-or-equal` | For a permutation of finite `D`, any two orbits are disjoint or equal |
| `orbit-finite`, `orbit-cardinality` | Finite `D` implies finite `O(a)` and `card(O(a)) ⊆ card(D)` |

`orbitFamily(D,p) = image(D, b. O(b))` is the only new mathematical definition.
`orbit-family-union` proves its union is exactly `D`.
`orbit-family-members` proves its members are nonempty subsets of `D`.
`orbit-family-finite` and `orbit-family-cardinality` give finiteness and
`card(orbitFamily(D,p)) ⊆ card(D)` for finite `D`.
These family facts do not require a permutation. Together with the
disjoint-or-equal law, they give the partition interface when `p` is a finite
permutation. Cardinal inequalities use inclusion between cardinal ordinals.

Argument layouts:

- Orbit statements generally take `X=(D,p)`, `Y=a`; the least law takes
  `Y=(a,A)`, and transitive/symmetric/equal/disjoint laws take `Y=(a,b)`.
- Family union/finiteness/cardinality take `X=D`, `Y=p`; family membership
  takes `X=(D,p)`, `Y=A`.
- Permutation carrier closure takes `X=D`, `Y=p`; restriction/complement
  take `X=(D,p)`, `Y=A`.

For components, replace `O(a)` by `mapComponent(M,a)`, `D` by `mapDarts(M)`,
and closure by `mapClosed(M,A)` (closure under edge, node, and face).
The sixteen `component-*` statements provide the same interfaces.
They take `X=M`, with `Y` as above; the family operations are unary in `M`.
Their closure, symmetry, disjointness, finiteness and cardinal bounds need no
map-validity premise: public map selectors normalize invalid data to the
empty map. The self/least/reachability hypotheses remain explicit.

`map-empty-valid`, `map-normal-valid`, `map-permutations`, and
`map-closed-carrier` prove that normalization is valid and that its three
selectors permute and preserve the finite carrier. This does **not** discharge
validity of a proposed raw map by silently replacing it with the empty map.
M4.10 must still prove raw validity of its constructed output.

## Mathematical argument and proof shape

The elementary laws follow directly from selection and universal elimination.
Containment uses the existing selection-subset theorem. Closure applies each
closed-set hypothesis to the current point; components use the same argument
for the three map functions.

The only finiteness-dependent step is surjectivity of a closed restriction.
Its domain is `A`, it is injective, and its image lies in `A`, so the existing
`finite-injective-endomorphism` theorem makes its image equal to `A`.
Injectivity then shows that a point outside `A` cannot map into `A`.

For symmetry, suppose `b ∈ O(a)` but `a ∉ O(b)`. The closed set `D \ O(b)`
contains `a`; leastness puts `O(a)` inside it, contradicting `b ∈ O(b)`.
Mutual reachability gives equality by extensionality. A point in two orbits
therefore makes those orbits equal. Components reuse the complement result
for each of their three permutations. The family laws use image membership,
self-membership, and the existing finite-image/cardinality library.

There is no path enumeration, execution trace, or induction proving a checker
correct. These are reusable semantic lemmas; later witness proofs can compose
them directly. The module shares the least-closed-set proof code between
orbits and components while keeping their exact kernel statements distinct.

## Verification and cost

`build/proof-dev/m42-final/report.json` checks every statement in continuation,
fresh from finitary axioms, and saved-result reuse, with both checkers.
The continuation sequence starts from bare finitary axioms:

| Group | Generated calls | Exported steps | Certificate bytes | Own target calls |
|---|---:|---:|---:|---:|
| Elementary orbits and families | 535,411 | 377,276 | 3,793,331 | 35,454 |
| Finite permutation arguments | 154,482 | 105,022 | 1,354,671 | 49,028 |
| Map normalization/carrier | 25,218 | 17,807 | 227,111 | 5,228 |
| Components and families | 61,270 | 42,198 | 534,636 | 59,487 |
| Total | 776,381 | 542,303 | 5,909,749 | 149,197 |

The remaining generated calls are 626,952 in named prerequisites and 232
outside builders. Of those prerequisites, 2,861 calls build the new
`orbit-family-members` theorem on demand before its explicit turn in the chain.
Thus all new M4.2 builders together own **152,058 calls**; other named preparation
owns 624,091. This includes the existing cardinality and recursion library,
not repeated per-map work. Export columns sum the checked
continuation certificates, not isolated per-lemma dependency closures.
Generation totals 1.94 CPU seconds. Each saved-result reuse takes 6 generated
calls and 4 exported steps. Token usage is unmeasured.

The largest own costs are closed-complement (23,617 calls), component closure
(17,526), and closed-restriction (10,840). These are fixed library proofs,
not costs charged for each graph or orbit. Component cardinality wrappers
take about 200 generated calls once their prerequisites are available.
No native computational interface or admission inventory changed in M4.2.

Reproduce a fresh, continuation, and reuse check of the principal partition
consumer (its prerequisites are built on demand):

```sh
python3 tools/proof-dev.py four-color-finitary component-disjoint-or-equal \
  component-family-union component-family-cardinality --fragment finitary \
  --mode verify --profile
```

Fresh checks caught a unary normalization-order mismatch at the short
selection-subset adapter. An explicit kernel equality fixes the named/raw
boundary; no unfolding budget or trust boundary was relaxed. Managed reports
and exact mismatch diagnostics were useful. The local equation adapters remain
the main boilerplate; no additional proof automation was needed.
