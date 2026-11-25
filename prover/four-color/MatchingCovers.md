# Checked finite matching covers

2026-11-20. The generated computational part of stage 6 is implemented. All
covers used by cf219 now have ordinary kernel proofs, used as explicit premises
of the experimental sufficient-flips interfaces. No new assumptions were added.
The interface to the set-level `noncrossingMatching`/`matchingCover` predicates
remains a mathematical obligation; see the final section.

## What the finite certificate says

[Definitions](../../definitions/four-color/covers.cpp) use one Boolean expression
`e(i,j)` per possible chord. These are projections of triangular pair rows
inside X, with no opaque symbols and no extra axioms. The row layout supports
the [uniform sufficient-flips interpreter](SufficientFlips.md); earlier cost
measurements below used the previous balanced projection layout. For an even interval [a,b), define the positive
Boolean polynomial

```
N[a,a] = true
N[a,b] = OR over j=a+1,a+3,...,b-1 of
         (e(a,j) && N[a+1,j] && N[j+1,b])
```

This is the Catalan split: the first port pairs with j; the inside and outside
are independently matched. Empty factors are omitted. `N_m` is the same
recurrence, allowing only chords whose endpoints have equal membership bits
in mask m. Intervals retain their original port indices, so there is no repeated
mask reindexing or renaming of chord variables.

For a supplied mask family S, the compiler proves the **kernel equality**

```
N[0,2k] = OR over m in S of N_m[0,2k]
```

This holds for arbitrary Boolean chord values, not just one enumerated coloring.
In the ordinary two-valued interpretation, N says the available chords contain
a noncrossing perfect matching. Setting the available chords to any single
perfect matching shows why the identity certifies that every such matching
permits at least one selected mask.

The consumer receives the closed truth

```
true = all(b. N(b) -> OR_m N_m(b))
```

Universal closure matters: the coverage test must not accidentally depend on
the current boundary list passed to the sufficient-flips rule. The formulas
before closure use Boolean algebra alone; closure uses the existing quantifier
library. The implementation works from finitary axioms without universes.

## How it is checked and shared

[The prover](covers.cpp) expands the recurrence by proved Boolean distributivity.
A host enumerator proposes matching monomials, but cannot establish the
recurrence equation: the kernel checks that equation. Missing or incorrect
monomials cannot be supplied as facts. Each restricted recurrence is normalized
and its support compared with the mask's proposed matching subset.

Matching sums use a canonical balanced tree with one fixed leaf position per
matching. Union proofs share both whole trees and partial subtrees. A small
collection of Boolean interchange, unit and idempotence templates handles
merging; no SAT solver is involved. Factored-expression expansion, products,
canonical sums and union equations have separate caches. The matching universe
is shared by port count; masks, covers and their proofs are independent of
graph identity, direction and output palette.

Cover input families are sorted and deduplicated. Complementary masks give
identical chord restrictions, so they share one key; the definition factory
checks that their actual kernel formula nodes coincide. This changes neither
the order nor the content of the original good-flip premises. Kernel-node
sharing makes that representation change free; no unchecked symbol equality
is used.

Within a cover, the selected predicates are combined in sorted-prefix order.
A balanced combination was tested and rejected: it destroyed useful prefix
sharing between covers. The canonical matching sums themselves remain balanced.

Getters retain their returned theorems, and repeated requests cost zero calls.
The experiment releases temporary algebra caches after all rule instances have
been prepared, keeping the discharged rule facts for concrete replay. One
provider can serve many diagrams in the same prover state. Persistent generated
cover lookup across separately launched processes is not implemented.

## Actual integration, not unused auxiliary proofs

Let P be the existing conjunction of the count fact and predecessor goodness
facts, and C the closed coverage proposition above. The still-admitted semantic
interface now has the conditional form

```
Q = good && Q,       Q = C && P
```

The exporter proves `true = C`, simplifies Q to P, and derives the original raw
consumer equation `P = good && P`. It does this once per cached rule, before any
concrete boundary uses it. In particular, it does **not** assume `P = good && Q`,
which would incorrectly assert the coverage condition as a consequence of P.
A regression checks the shape of these conditional admissions.

The checked path no longer calls the host coverage enumerator. It still checks
input mask ranges/parity and palette permutations. `--admitted-covers` retains
the old host-validated interface for comparison. The legacy Boolean-only
experiment also retains its previous explicitly admitted route.

There are still **21,713** experimental assumptions: this stage certifies the
finite premise, rather than proving sufficient-flips itself. No unconditional
coverage fact or concrete boundary goodness is admitted.

## Cf219 measurements

Same witness, selected dependencies, layout `5,3,2,1,1,1,1` and SAT input.
Both the kernel checker and independent C checker pass.

| Measure | Previous native-scan control | Checked covers |
|---|---:|---:|
| Generated calls | 4,858,964 | **7,217,763** |
| Exported steps | 3,879,807 | **5,640,621** |
| Certificate bytes | 57,967,787 | **82,243,148** |
| Peak theorem slots | 1,145,621 | **1,493,752** |
| Generation/export seconds | 3.58 | **5.33** |
| Peak RSS, KiB | 891,264 | **1,078,232** |

The **21,516** rule instances use **6,468** distinct covers, down from 7,156
before complement sharing. There are 88,054 cached union subproblems; 90,230
of 178,284 union requests reuse a result. The compiler also shares 2,680
expanded expressions. These include partial sums, not just complete covers.

The new preparation partitions exactly:

| Work | Generated calls |
|---|---:|
| Explicit shared Boolean/closure templates | 7,862 |
| Finite recurrence expansion and cover unions | 2,017,262 |
| Closing the 6,468 cover identities under `all` | 135,849 |
| Discharging the 21,516 conditional rule instances | 150,616 |
| Repeated cover requests | 0 |
| **Total cover preparation** | **2,311,589** |

Other phases add 47,210 calls relative to the control, mainly changes in cache
reuse during seed and final replay preparation. No additional mathematical
premise is processed per concrete Kempe boundary. Those additional calls are
included in the complete measurement above, not hidden in the cover total.

Measured preparation variants:

* Sorted prefixes, before complement sharing: 2,488,094 calls.
* Balanced cover unions: 3,206,351 calls; rejected.
* Complement sharing: 2,376,134 calls.
* Also prepare the guard-discharge unit law once: **2,311,589 calls**.

The control's challenge and certificate hashes exactly match the previous
native-scan milestone. Reports: `build/four-color/covers-control-cf219/summary.json`
and `build/four-color/covers-final-cf219/summary.json`. Large generated dumps and
certificates are deleted after checking. Small optimization summaries are in
`build/four-color/covers-optimization.json`.

## Tests and reproduction

```
make check-four-color-covers
make check-four-color-observations check-four-color-compatibility \
     check-four-color-scans check-four-color-flip-schemas \
     check-four-color-flips check-four-color-finitary check-four-color-assembly

python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/scans-current/cf219.witness \
  --block-layout 5,3,2,1,1,1,1 \
  --output build/four-color/NEW-RUN
```

Use a fresh output directory; add `--admitted-covers` for the control.
The standalone test checks 2,6,14 ports, all Catalan universe sizes through
14, first-port covers, empty/full masks, multiple chosen-chord covers, mask
complements, reordered/duplicated inputs and zero-call reuse across scratch
resets. It independently enumerates **all** perfect matchings and filters
interleaving chords, comparing this with the interval-based definition builder.

The largest standalone test has 30 distinct covers and exports 258,637 steps /
2,535,300 bytes (453,185 generated calls, about 0.15 s). Its axiom inventory is
unchanged from the finitary input. Both checkers accept. Removing the mask
needed for `(0,3),(1,2)` is rejected by the proof provider, without the old host
coverage validation; both checkers reject the unfinished certificate.
Related regressions pass, including raw/pruned replay and corruption rejection.

## Remaining mathematical interface

This is a checked **finite Boolean representation** of the Catalan computation.
It is not yet the ordinary set-theory theorem
`matchingCover(2k, setOfMasks)`. The generic bridge must relate a set-function
noncrossing matching to the Catalan interval split, and identify the restricted
polynomial with `matchingSelection`. Its image contains the exact matching's
chords, so a perfect matching selected from it is that same matching.

The [`diagramGood` sufficient-flips argument](Closure.md) is now proved.
[Interval invariance and complement transport](MatchingSemantics.md) supply
part of the set-level bridge. [Closed restrictions](MatchingRestrictions.md)
and [finite involution evenness](MatchingEvenness.md) are proved too. The
[first-port split](MatchingSplit.md) supplies oddness and the two restrictions;
recursive interval handling and Catalan semantics remain open, along with
trace/palette correspondence. The conditional experimental
interface currently stands in for that mathematics, as authorized for harder
lemmas. No claim is made that global set-level Catalan decomposition has already
been proved. Stage 6's computational gate—all cf219 covers independently
checked—is passed; its generic semantic bridge is carried forward explicitly.

Workflow lessons: the standalone Boolean prover and parameterized templates
were sufficient; no new proof framework was needed. The larger regression
caught a clobbered right-hand distributivity view, and review of the conditional
consumer caught the importance of guarding **both** sides of its absorption
law. Independent checks, negative covers and phase accounting now guard these
interfaces. Sharing prefixes was more useful here than balancing every sum.
