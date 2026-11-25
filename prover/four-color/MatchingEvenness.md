# Finite involutions and matching evenness

This closes the evenness obligation in [MatchingSemantics.md](MatchingSemantics.md).
Both theorems are ordinary proofs from finitary axioms; they add no assumptions.
The Catalan interpretation and the odd-offset interval calculation remain open.

## Argument and reusable contracts

Let f be a function with domain D, satisfying, for every x in D:

```
f(x) in D,  f(f(x)) = x,  f(x) != x.
```

Choose one endpoint of each unordered pair `{x,f(x)}` using the existing
nonempty-set witness. Define A to contain exactly those x in D that equal
that choice. Since `{f(x),f(f(x))} = {x,f(x)}`, the choice is the same at
both endpoints. Exactly one endpoint belongs to A. Thus f restricted to A
is a bijection from A to D minus A. This argument works for infinite D too;
only the subsequent parity argument requires finiteness.

The function library, [graphs.h](../sets/graphs.h), provides cached recipes:

- `fun_involution_condition(f)` constructs the three pointwise conditions under
  a single bounded universal quantifier.
- `fun_involution_half(f)` constructs A using select and the nonempty witness.
- `fun_involution_injective(f)` derives injectivity from functionality and the
  condition. Injectivity is not an added hypothesis of the final theorem.
- `fun_involution_half_flip(f,x)` proves that membership in A reverses at f(x),
  under the condition and x in D.
- `fun_involution_halves(f)` proves the restricted graph is injective, with
  domain A and image D minus A.

These are expression constructors and kernel-checked proof recipes, not opaque
mathematical objects. They follow the existing raw graph interface, so named
`graphApply` is converted at the boundary only. Their cache keys contain the
function arguments; there is no graph-shape or matching enumeration.

The cardinal challenge **`finite-involution-even`** states:

```
finite(domain(f)) && function(f)
  && (all x in domain(f). f(x) in domain(f)
                         && (f(f(x)) = x && f(x) != x))
=> setParity(domain(f)) = false.
```

The two halves are finite subsets of D and equipotent. Reuse
`set-parity-invariant` and `finite-parity-disjoint-union`; their equal parities
cancel by XOR. No new induction or cardinal enumeration is needed in this
proof. The empty domain needs no separate case. The implementation is in the
cardinal library's [parity module](../sets/parity.inc), with its statement in
[definitions/cardinals.c](../../definitions/cardinals.c).

The four-color challenge **`matching-even`** states, with X=D and Y=m:

```
finite(D) && noncrossingMatchingOn(D,m) => setParity(D) = false.
```

It supplies domain closure from the permutation part and supplies the two-cycle
law from the matching predicate, then applies the cardinal theorem. It does not
use noncrossing. Arbitrary finite carriers are intentional: the existing chord
restriction retains original port indices rather than renumbering its carrier.

## Measurements

Optimized build; times include loading, generation and export, not compilation.

| Input preparation | Generated calls | Exported steps | Certificate bytes | CPU s |
|---|---:|---:|---:|---:|
| General evenness, fresh finitary axioms | 563,136 | 393,863 | 3,911,541 | 0.253 |
| General evenness, existing parity/subset theory | 51,915 | 36,435 | 466,068 | 0.064 |
| Matching evenness, fresh finitary axioms | 567,753 | 396,705 | 3,938,332 | 0.259 |
| Matching evenness, general evenness loaded | 6,312 | 4,132 | 52,715 | 0.049 |
| Either already-saved result | 6 | 4 | 40 | — |

The prepared cardinal input contains `finite-parity-disjoint-union`,
`set-parity-invariant`, and `finite-subset`, including their dependencies. It
contains neither the new theorem nor its half-orientation recipes. These rows
are separate certificates; do not sum their fresh costs as a combined proof.

For the fresh general theorem, generated calls partition into 556,783 named
preparation, 6,343 target, and 10 outside. Its proof-body scope is 30,457 inclusive
calls, including the new function recipes and lazy set preparation. The new
recipes' own named costs are 4,933 for injectivity, 7,818 for the half flip, and
5,207 for assembling the bijection. Their inclusive costs overlap. Most of the
full fresh certificate is the already-existing cardinality/recursion/parity
library, not repeated processing of a matching.

For the fresh matching wrapper, named preparation is 563,333, the target is
4,410 and outside is 10. Loading a state changes which temporary helpers need
preparation, so the warm row is measured, not inferred by subtracting counters.

Reports:

- `build/proof-dev/finite-involution-even-prepared/report.json`
- `build/proof-dev/matching-even-prepared/report.json`

## Verification and workflow

Both challenges pass fresh construction, continuation, and saved-result reuse.
`make check-four-color-finitary` checks all eighteen finitary challenges using
both the kernel checker and the separately implemented C checker. It also
checks general evenness and the matching wrapper with caches/recipes disabled,
starting after the existing cardinal prerequisites. `build/tests/test-functions`
passes 171 shape/binder/scratch checks. The full `make check-cardinal-proofs`
suite also passes, including sequential theory extension and saved-result reuse.
The function tests include repeated uses of all three
new function recipes without retaining temporary results.

Cold recipe-disabled construction of the older cardinality chain exposes
unrelated alignment failures: `natural-cardinal` specialization can expose
`natural` under a fold, and `choice-enumeration-recursion` can expose
`membershipRecursion` differently from its statement. These are not fixed here;
the disabled-cache regression deliberately prepares those prerequisites first,
then proves the new results (it does not load those results). Default fresh
construction is independently checked without this preparation workaround.

The existing guarded congruence and fold APIs sufficed. Two interface details
mattered: use object congruence through set constructors, and explicitly align
the named/raw application and domain views. No new workflow framework was
needed. Generated artifacts stay in the managed retention tree; temporary
regression inputs are deleted. Token usage is unmeasured.

No experimental exporter was changed or rerun: **21,713 admissions remain**.
Follow-up: the [first-chord split](MatchingSplit.md) now uses evenness on the
interior to prove the odd partner and both restricted matchings. Recursive
interval handling and connection to the finite Catalan compiler remain open.
