# Rank, cumulative hierarchy and universe linearity

Build and independently check universe linearity:

```sh
make build-axioms definitions/build-rank-challenge prover/prove-ranks check-solution
./build-axioms --universes 0 build/universes.umd
./definitions/build-rank-challenge universe-linearity build/universes.umd build/linearity.umd
./prover/prove-ranks build/linearity.umd build/linearity.ump --save-state build/rank-theory.umd
./check-solution build/linearity.umd build/linearity.ump
```

`--list` lists the individual challenges. A saved theory can replace the axiom
input; prerequisites are loaded by identifier or proved on demand. The
standalone challenge builder only defines symbols. Rank and hierarchy require
only the **finitary** fragment; the `universe-*` statements additionally use
raw-universe closure axioms. The number of selected universes is irrelevant to
these results. Tests cover `0`, `1`, `w`, and `V`.

## Definitions

`rank` and `hierarchy` use the existing membership recursion. Their step
functions take the graph of values at members of the current argument:

```
rankStep(g)      = ⋃ {succ(p1(e)) | e ∈ g}
hierarchyStep(g) = ⋃ {powerset(p1(e)) | e ∈ g}
```

Their proved recursion formulas are therefore

```
rank(x)      = ⋃ {succ(rank(y)) | y ∈ x}
hierarchy(x) = ⋃ {powerset(hierarchy(y)) | y ∈ x}
```

Both functions are total. On ordinals, `hierarchy(α)` is the cumulative stage
V_α. `ordinalPart(a)` selects the ordinals belonging to `a`, and
`universeHeight(i) = ordinalPart(rawUniv(i))`.

## Proved results

The ordinal additions live with the existing set-theory theorems, rather than
forming another ordinal library:

- A union of ordinals is an ordinal, including the empty family.
- For ordinals, inclusion is membership or equality.
- For any transitive `b`, `succ(a) ⊆ b` iff `a ∈ b`.

The rank library proves:

- The ordinals contained in a transitive set form an ordinal.
- Rank's recursion formula, empty value and ordinal-valuedness.
- Membership strictly increases rank.
- For ordinal `α`, `rank(x) ⊆ α` iff every member of `x` has rank in `α`.
- The hierarchy recursion formula and empty value.
- For ordinal `α`, `x ∈ hierarchy(α)` iff `rank(x) ∈ α`.
- Every raw universe's height is an ordinal.
- Raw universes contain the ranks and hierarchy values of their members.
- `rawUniv(i) = hierarchy(universeHeight(i))`.
- Any two raw universes are equal or membership-comparable.

**No nonemptiness premise is needed.** The empty universe has height zero and
is V_0. Both closure inductions use implications with membership in the raw
universe as premise; there is no empty/nonempty split. Neither the base
nonemptiness axiom nor injectivity on base indices is used by these proofs.

The final comparison uses ordinal comparison on heights. Equal heights give
equal stages. If one height belongs to the other, it belongs to that other
universe, whose closure under hierarchy values supplies the required universe
membership.

## Reuse and cost

General set machinery added for these proofs includes composition of images,
`bigunion(image(A,F)) = iunion(A,F)`, empty bigunion, and unrestricted powerset
context propagation. The latter is derived by universally closing the
membership characterization and applying extensionality, just like the
existing unordered-pair/indexed-union context laws. The evaluator and lazy
matcher use it. No axioms or kernel changes were added.

`make check-ranks` prepares recursion and ordinal lemmas separately, then runs
a dependency-ordered chain of independently checked certificates. Each saved
result is reloaded and checked again. The report is
`build/ranks/check/costs.json`; per-milestone profiles are alongside it.

Selected incremental exported-step counts:

| Milestone | Steps |
|---|---:|
| Ordinal part of a transitive set | 2,347 |
| Rank recursion formula | 8,392 |
| Rank of empty | 1,424 |
| Rank is ordinal | 4,956 |
| Membership increases rank | 849 |
| Rank bound characterization | 2,050 |
| Hierarchy recursion formula | 2,275 |
| Hierarchy of empty | 34 |
| Hierarchy membership characterization | 8,238 |
| Universe height is ordinal | 387 |
| Universe closed under rank | 4,570 |
| Universe closed under hierarchy | 2,122 |
| Universe equals its hierarchy stage | 2,379 |
| Universe linearity | 2,147 |

These exclude the earlier recursion and ordinal preparation, but include
first-use general helper derivations. In particular, rank recursion includes
cached context laws and the image-composition theorem; rank of empty prepares
empty bigunion, reused by hierarchy of empty. The whole linearity certificate
built directly from axioms has **156,614 exported steps** (219,144 generated),
including its prerequisites. The pre-existing membership-recursion checkpoint
alone costs 98,582 exported steps in the test chain. Sequential certificate
sizes should not be added to obtain the size of a single dependency-pruned
certificate.

The indexed-universe development, including the finite, `w`, and `V` domain
guarantees, is described in [Universes.md](Universes.md). The additional
`universe-naturals` theorem proves that every nonempty raw universe contains
all natural numbers, using zero and successor closure followed by natural
induction.
`Mathematics.md` is maintained separately by the author.

`universe-rank-membership` is an additional reusable Boolean equality:
`in(X,rawUniv(Y)) = in(rank(X),rawUniv(Y))`. It follows from universe
characterization as a hierarchy stage, hierarchy membership, and the fact
that ranks are ordinals. The theorem holds even for an empty raw universe.
Its incremental export after the universe library is 721 steps.
