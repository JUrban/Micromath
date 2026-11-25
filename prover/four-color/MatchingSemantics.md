# Set-level matching semantics

This develops the missing bridge in [MatchingCovers.md](MatchingCovers.md)
without adding assumptions. The [closure consumer](Closure.md) is already
proved. The bridge itself is **not yet complete**: the results below establish
invariant interval restrictions, finite involution evenness, and the odd
first-chord split, not the full recursive Catalan interpretation.

## Checked interval and mask laws

Implementation: [matchings.c](matchings.c). Challenge X is `(n,m)`; the matching
carrier is N=toNat(n). Write m(i) for graphApply(m,i).

**`matching-selection-closure`**, with Y=S:

```
noncrossingMatching(n,m)
  && (all i in N. i in S => m(i) in S)
=> matchingSelection(m,S).
```

The permutation part supplies m(i) in N. Apply the forward implication at
m(i), then use m(m(i))=i for the reverse implication. S need not be a subset
of N: outside bits are irrelevant. This proof uses the range and involution
parts of matching; it does not enumerate ports or use noncrossing.

**`matching-chord-selection`**, with Y=a:

```
noncrossingMatching(n,m) && a in N
=> matchingSelection(m, select(m(a), i. a in i)).
```

The selected set is the open interval (a,m(a)), with the original ordinal port
indices. There is no extra a<m(a) assumption: a reversed or adjacent chord
has an empty open interval, and the same proof handles it.

For a<i<b=m(a), put j=m(i). All relevant ports are ordinals because they
belong to the natural carrier N. Ordinal comparison gives:

- If j=b, involution gives i=a, contradicting a<i.
- If b<j, chords (a,b) and (i,j) cross.
- If j=a, involution gives b=i, contradicting i<b.
- If j<a, chords (j,i) and (a,b) cross.

Thus a<j<b. The preceding closure theorem proves invariance of the whole
interval. The proof uses existing ordinal comparison, membership
irreflexivity, and function range lemmas. No natural arithmetic, port
renumbering, or finite case enumeration is repeated for each chord.

**`matching-selection-complement`**, with Y=S:

```
noncrossingMatching(n,m)
=> matchingSelection(m,S) = matchingSelection(m,N \ S).
```

For the forward direction, a point outside S has its mate outside S, since
membership in S is invariant. For the converse, a point in S cannot have its
mate in the complement: that would put the original point in the complement.
The closure theorem finishes both directions. Again there is no S subset N
hypothesis. This justifies the complement symmetry used by the finite cover
cache at the set-matching level; it does not by itself interpret that cache's
Boolean chord variables.

## Cost and checks

Report: `build/proof-dev/four-color-matching-final/report.json`.
These are global library proofs, shared across graph shapes and all port
counts, not per-coloring or per-mask computation.

| Theorem, fresh from finitary axioms | Generated calls | Exported steps | Bytes | CPU s |
|---|---:|---:|---:|---:|
| Selection from closure | 17,697 | 11,161 | 105,058 | 0.009 |
| Chord interior selection | 71,825 | 50,174 | 472,211 | 0.025 |
| Complement selection | 25,710 | 16,446 | 154,900 | 0.011 |

Fresh chord selection includes the first theorem and the ordinal/function
library: 62,575 generated calls belong to named prerequisites, 9,240 to the
target, and 10 outside builders. Fresh complement selection similarly includes
the closure theorem. Do not sum the fresh rows as one dependency-pruned proof.

The continuation sequence totals 84,621 generated calls, 58,063 exported
steps, and 545,545 bytes, across three separate certificates. Complement
selection after both earlier results costs 9,075 generated / 5,839 exported /
54,691 bytes. Saved-result reuse costs 6 generated / 4 exported / 32 bytes
per theorem. Timings include generation and export, not compilation.

```sh
python3 tools/proof-dev.py four-color-finitary \
  matching-selection-closure matching-chord-selection matching-selection-complement \
  --fragment finitary --mode verify --profile
make check-four-color-finitary
```

All three pass fresh, continuation and reuse. The complete fourteen-theorem
finitary suite passes both the kernel and separately implemented checker; chord
selection also passes with caches and recipes disabled. Axiom inventory is
unchanged. The experimental exporter was not changed or rerun; its remaining
admission count stays at **21,713**.

The folds and endpoint diagnostics helped distinguish two actual interface
issues: a function's named graphApply view versus its choice definition, and
ordinary argument substitution versus substitution under a binder. Application
congruence uses the existing `fol_object_congruence`; trying structural ite
propagation through graphApply's internal context composition is inappropriate.
The new modules are included in the family's `--debug` compilation scope.

## Exact remaining bridge obligations

1. **Closed restriction — checked.** [MatchingRestrictions.md](MatchingRestrictions.md)
   proves preservation of permutation, fixed-point-free involution and
   noncrossing on the actual restricted carrier, and applies it to a chord
   interior. The carrier-level predicate keeps original indices. The function
   library owns the reusable domain and involution-range lemmas.
2. **Evenness and first-port split — checked.** [MatchingEvenness.md](MatchingEvenness.md)
   proves finite involution evenness. [MatchingSplit.md](MatchingSplit.md) proves
   that the partner j of zero has odd natural parity and leaves matchings on
   (0,j) and N minus ordSucc(j). The carriers retain original labels.
   For recursive use, extend this to general consecutive subintervals or
   explicitly prove the required order-preserving translation. Neither restricted
   carrier is silently identified with a natural initial segment.
3. **Catalan semantics.** Using that split, interpret the positive recurrence
   over the chord predicates of an arbitrary matching. Prove that a matching
   supported by those predicates on the same carrier is the original matching.
   Interpret mask-restricted recurrence terms as invariant selections.
4. **Use the finite certificates.** Instantiate the already universally closed
   cover equation with these chord predicates and construct the finite mask
   set, obtaining `matchingCover(2k,setOfMasks)`. Share this preparation by
   port count/mask family, not graph or coloring.
5. Supply the separately tracked trace/flip/palette correspondences and apply
   `diagram-cover-good` to eliminate the generated sufficient-flips interfaces.

The still-open obligations above remain unavailable as ordinary theorem getters. No matching
coverage or configuration exclusion is supplied by an unchecked
host assertion. Hard exterior planar-map theory remains later in the plan.
