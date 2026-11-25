# First-chord decomposition

The first-chord step is now checked from finitary axioms, without new
assumptions. It supplies oddness and the two restricted matchings. The full
Catalan semantic bridge remains open: recursive subintervals keep their original
labels and are not automatically initial segments.

## Consumer statement

With X=(n,m), let N=toNat(n), j=graphApply(m,0),
I=select(j,b. 0 in b), and O=N minus ordSucc(j).
The ordinary challenge **`matching-first-split`** proves:

```
noncrossingMatching(n,m) && 0 in N
=> (j in N && natParity(j)=true)
   && (noncrossingMatchingOn(I,graphRestrict(m,I))
       && noncrossingMatchingOn(O,graphRestrict(m,O))).
```

Thus the partner has an odd index, the interior is the interval (0,j), and
the exterior is the interval (j,N). Both restrictions retain original port
indices. The explicit nonempty-carrier hypothesis avoids referring to the
arbitrary value of an empty matching at zero. Adjacent endpoints, an empty
interior, and an empty exterior require no special branch.

The result is implemented in [matchings.c](matchings.c); its declaration is in
[the finitary challenge catalogue](../../definitions/four-color/finitary-challenges.c).

## Reused argument and new interfaces

1. **`ordinal-zero-partition`**, in the general set-theory library:
   for a nonzero ordinal j, `select(j,b. 0 in b) union {0} = j`.
   The existing `ordinal-zero-order` identifies positive members. Ordinal
   member closure and two subset proofs finish; no induction is introduced.
2. **`matching-edge-selection`**, X=(n,m), Y=a:
   `noncrossingMatching(n,m) && a in N` implies
   `matchingSelection(m,upair(a,m(a)))`. The involution sends the two endpoints
   to each other. This uses the earlier selection-from-forward-closure theorem.
3. **`matching-selection-union`**, X=m, Y=(S,T):
   `matchingSelection(m,S) && matchingSelection(m,T)` implies
   `matchingSelection(m,union2(S,T))`. No matching, finiteness, or subset
   hypothesis is needed. Combine the two membership equalities under OR.
4. Existing chord-interior selection and restriction give a matching on I.
   Its carrier is exactly I, since I is a subset of j and j a subset of N.
   Natural j is finite, so I is finite. The general matching-even theorem
   proves `setParity(I)=false`.
5. Existing finite insertion parity, with the fresh element zero, makes j odd.
   Natural-cardinality identity converts `setParity(j)` to `natParity(j)`.
   This avoids evaluating cardinal subtraction or proving general interval
   arithmetic merely for this first-port case.
6. Union the invariant interior with the invariant edge {0,j}. Step 1 and
   union associativity identify the result with ordSucc(j). Existing complement
   and restriction laws give the matching on O.

The two restrictions share one small application helper that removes the
carrier intersection using the proved subset bound and the lattice law. It
introduces no new assumptions. General ordinal reasoning stays in the set
library; the matching module contains only its consumers.

## Cost

Optimized builds. Fresh rows include every prerequisite, including recursion,
cardinality and arithmetic; they are not costs per graph or per matching.

| Fresh theorem | Generated calls | Exported steps | Bytes | CPU s |
|---|---:|---:|---:|---:|
| Ordinal zero partition | 51,304 | 36,026 | 338,564 | 0.021 |
| Invariant union | 9,697 | 6,428 | 59,782 | 0.005 |
| Edge selection | 21,881 | 13,873 | 130,506 | 0.013 |
| Full first-chord split | 643,521 | 438,354 | 4,365,572 | 0.294 |

For the full split, generated calls partition as **633,881 named preparation /
9,630 target / 10 outside**. Within that run, the new union theorem contributes
1,897 own calls, edge selection 2,952, and ordinal zero partition 1,731 (3,950
inclusive). Inclusive costs overlap and must not be summed.

Continuing from the previous matching-even state, then building union, edge,
and split in sequence:

| Increment | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|
| Invariant union | 6,281 | 4,004 | 49,658 |
| Edge selection | 9,277 | 5,863 | 75,668 |
| First-chord split | 65,712 | 45,212 | 585,107 |
| Sum of these separate certificates | 81,270 | 55,079 | 710,433 |

Each saved-result reuse takes 6 generated calls, 4 exported steps, and 40 bytes
(32 bytes for the small standalone union/edge dumps).
Reports: `build/proof-dev/matching-first-split-continuation/report.json` and
`build/proof-dev/ordinal-zero-partition/report.json`.

## Checks and next obligation

All four new results pass fresh/continuation/reuse checking.
`make check-four-color-finitary` passes all **21** statements with the kernel and
independent C checkers. The new union and edge statements also pass with caches
and recipes disabled. `python3 tests/test-set-theory.py` passes the full set
library's definition, printing, proof, recursion-budget, and continuation tests.
The generic ordinal partition is also included in the independent first-split
certificate. No kernel, axioms, implementations, or Mathematics changes.

The tools helped find the existing ordinal-zero-order result, preventing a
second comparison argument. Endpoint diagnostics located two bounded view
conversions: named `isTransitiveSet` to its subset formula, and a bare packed
projection to its explicit application. Existing alignment helpers handled
both; no broader unfolding or new framework was required. Workspace remains
about 2.2 GB, and temporary verification artifacts are cleaned normally. Token
usage is unmeasured.

Next: extend the decomposition to recursive consecutive subintervals, retaining
labels (or explicitly prove a translation to standard ports), then interpret
the Catalan recurrence and its mask restriction. The current theorem must not
be applied to I or O as though either were already a natural initial segment.
The computational exporter is unchanged: **21,713 admissions remain**.
