# Direct list recipes for local-bound certificates

These are experimental proof-generation optimizations, under fixed global
mathematical interfaces. They preserve the existing local-bound predicates,
source exclusions and scoped conclusions. No graph-specific assumption is added.
Kernel, ordinary axioms, and `implementations/` are unchanged.

## Why the previous cost was large

The older component profile attributed nearly everything to local-bound induction.
The optional native operation profile now splits that work, charging unnamed
expression transport to its nearest named consumer. On reference line 32:

| Work | Exclusive generated calls |
|---|---:|
| Indexed list lookup | 2,046,985 |
| Box compatibility/subset loop bodies | 1,265,535 |
| Kernel X/Y projections | 992,800 |
| Exclusion-index counting and its row | 498,279 |

Total generation was 7,863,873 calls. These four rows are disjoint; source
structure's 2,491,272 calls **overlap** them and must not be added. Inclusive
recursive fold costs overlap heavily and must not be summed.

The checker compared 35-coordinate degree boxes through indexed loops. Input
boxes were balanced concatenations, whereas aligned discharge-rule boxes were
linear cons lists. The mismatch prevented shared block/tail comparison, and each
loop row rebuilt lookup and parameter-transport facts. This was bookkeeping
inside the finite checker, not difficult graph mathematics.

## Representation and seven global equations

Native presentation recordings now represent interval vectors as linear lists,
matching the rule generator. Other tables remain balanced. The host constructor
recognizes pairs of numeral constructors only to choose a list representation;
this recognizes no mathematical fact and skips no certificate check. Shared
suffixes are interned by the existing term infrastructure.

Let S(A,B) mean the existing local box-subset predicate, D(A,B) local disjointness,
and K(n,A,x) the existing count of indices i<n for which
`toNat(A[i]) = toNat(x)`. Five comparison equations and two count equations are
fixed before reading any instance:

- S(A,A) = true.
- S(cons(a,A),cons(b,B)) = rangeSubset(a,b) && S(A,B).
- D(cons(a,A),cons(b,B)) = rangeDisjoint(a,b) || D(A,B).
- If length(A)=length(C), S(A++B,C++D) = S(A,C) && S(B,D).
- Under the same length condition, disjointness distributes as OR.
- K(n+1,cons(a,A),x) is K(n,A,x), incremented when toNat(a)=toNat(x).
- K(n,A++B,x) is K(n,A,x) when n<=length(A); otherwise it is
  K(length(A),A,x) + K(n-length(A),B,x).

The two conditional concatenation equations are represented by ite equalities:
when prefix lengths differ the original comparison remains on the RHS. Replay
checks lengths and uses these recipes only when they agree. Otherwise it uses
the original **compiled native** definition. This is not runtime unfolding or
fallback to the old generic evaluator. Empty operands retain the existing base
recurrences. Count recipes preserve duplicates, partial prefixes and default
lookup beyond the list; they do not assume exclusions are sets.

These are provable list/fold laws, but their formal proofs remain deferred in
this experimental phase. The scoped native inventory grows **189 → 196**, and
unscoped **180 → 187**. Legacy inventories stay 186 and 177. All seven equations
are present on both sides of the matched optimization comparisons.

Recipes compile once and return native application theorems; the usual exact
endpoint checks and theorem-lifetime cache apply. Identical subset operands close
immediately, shared suffix comparisons are reused, and exclusion counting walks
list constructors directly instead of repeatedly indexing them.

A broader count-traversal experiment for structural source counts was slower and
larger, so it was removed. The retained exclusion-index traversal saves another
140,644 calls / 2,060,197 bytes on the first eight terminals beyond box traversal
alone. Balanced box comparison without matching the producer's list layout saved
only about 0.4% on line 32; it was insufficient on its own.

## Matched measurements

Same serialized input and prover binary in each pair, eight terminals per raw
recording, both checkers passing. MB is decimal, uncompressed.

| Reference sample | Calls before → after | Bytes before → after |
|---|---:|---:|
| First eight | 20,829,366 → 12,882,297 | 319,178,859 → 196,719,429 |
| Offsets 40–47 | 16,109,404 → 11,179,404 | 247,177,854 → 172,299,341 |
| Offsets 1980–1987 | 33,587,334 → 15,819,266 | 508,864,646 → 233,608,265 |
| Total | **70,526,104 → 39,880,967** | **1,075,221,359 → 602,627,035** |

Exported steps total 70,526,122 → 39,880,985. Savings are **43.45% generated
calls / 43.95% bytes**. Generation/export CPU is 49.88 → 29.82 s; peak RSS
1,254,456 → 864,596 KiB; maximum theorem slots 7,825,489 → 5,635,220.
These are 24 sampled terminals, not a full-catalog cost or representative random
sample. Do not mechanically apply their saving to the old 57 GB extrapolation.

Reports: `build/four-color/box-count-comparison.json`,
`box-count-{baseline8,native8,middle-before,middle-after,tail-before,tail-after}`.
All large certificates/dumps are deleted after checks. Workspace stays about
2.3 GB. The baseline has the seven schemas but disables their fast use and
restores balanced interval vectors; the input hashes are identical, while the
kernel terms representing those lists deliberately differ.

## Diagnostics and verification

```
# Production behavior:
python3 prover/four-color/experiment/hubcap-survey.py \
  --limit 8 --output build/four-color/NEW-LIST-RECIPES
# Indexed baseline, same mathematical interfaces:
UM4CT_BALANCED_BOXES=1 UM4CT_INDEXED_BOXES=1 UM4CT_INDEXED_COUNTS=1 \
python3 prover/four-color/experiment/hubcap-survey.py \
  --limit 8 --output build/four-color/NEW-INDEXED
# Detailed operation profile:
UM4CT_PROFILE_DIRECT=1 python3 prover/four-color/experiment/presentation-replay.py \
  --fan-line 32 --output build/four-color/NEW-PROFILE
# Compare fast recipe results with the original indexed computations:
UM4CT_VERIFY_LIST_RECIPES=1 python3 tests/test-four-color-presentation-scope.py
```

`native-costs.tsv` contains misses, exclusive calls and overlapping inclusive
calls. Profiling alone was checked to preserve certificate and dump hashes.
`native_options` in the report records diagnostic/baseline switches.

Differential mode checks outermost fast comparison/count invocations against the
original native definition/recurrence. It is diagnostic work, never evidence
substituted for a kernel theorem. Both derivations still use actual kernel
operations. Checking every recursive suffix too caused a quadratic diagnostic
cost and hit the memory cap on real terminals; that redundant diagnostic work
was removed. Use small regressions for broad differential testing.

Native and legacy presentation/scope/typed-split suites pass, including corrupt
branches, wrong bounds, repeated components and invalid cases after a warmed
cache. Both linear and balanced layouts are tested in differential mode.
Normal production has no differential work. `verified_list_recipes` reports
its count when enabled. Fixed schema inventories are compared between cases.

## Remaining cost

On line 32, generation is now 5,782,123 calls / 87,719,800 bytes. Ordinary source
structure remains about 2.49M calls; indexed lookup still owns 1.67M calls
(overlapping source work). A next candidate is cheaper table-access recipes
shared by table shape, derived from the existing generic lookup equations.
It should not add a separate admission for each length, table or graph. Full
unavoidability coverage and the mathematical soundness proofs remain open.

The final diagnostic implementation passes the real line-53 trial with **2,210**
outer comparison/count checks against the old computation (4,818,843 generated
calls including diagnostics; 566,288 KiB peak RSS). This diagnostic cost is not
part of production measurements. Final diagnostic-only code changes preserve
line 32's production dump/proof hashes (`hubcap32-final-bytecheck`). The shared
quiz regression also passes 15 quizzes and rejects 17 mutations; no quiz-source
interface changed. Final logs: `box-count-differential-final.log`,
`box-count-quiz-regression.log`.
