# Abstract matching-cover closure

Stage 7's logical consumer is proved from finitary axioms, with no new
assumptions. The finite compiler's semantic interpretation is still missing;
this milestone does **not** remove the experimental sufficient-flips admissions.

Implementation: [kempe.c](kempe.c), using the ordinary theorem getter in
[theorems.c](theorems.c). Statements are in
[the finitary catalogue](../../definitions/four-color/finitary-challenges.c).
No graph, color, matching, or mask enumeration happens in these proofs.

## Contracts and argument

`kempe-cover-hit` uses X=(n,P), Y=(t,(d,S)). It proves:

```
kempeClosed(n,P) && t in P && d in nonzeroColors
  && matchingCover(natCard(traceActive(t,d)),S)
=> exists s in S. traceFlip(t,(d,s)) in P.
```

1. Closure at (t,d) supplies a matching m for which every permitted flip stays
   in P. This is a hypothesis about the defined family P, not an assertion that
   an arbitrary exterior is closed.
2. The cover at m supplies s in S with matchingSelection(m,s).
3. Eliminate the matching's flip law at s, then introduce the required witness.

`diagram-cover-good` uses X=D, Y=(u,(d,S)), t=toTrace(u), and
n=listLength(p1(D)). Its hypotheses are:

```
t in traceSpace(n)
d in nonzeroColors
matchingCover(natCard(traceActive(t,d)),S)
all s in S. diagramGoodAtTrace(D,traceFlip(t,(d,s)))
```

Its conclusion is `diagramGood(D,u)`.
For any Kempe-closed P containing t, the first lemma supplies a flipped trace
v in P. Its predecessor goodness supplies a directly extending member of P.
Universal introduction closes the source's goodness condition.

`diagramGoodAtTrace(D,t)` is the existing goodness formula on an **actual**
trace: t is valid at D's ring length, and every closed family containing t
contains a directly extending trace. It is an internal raw predicate,
analogous to `diagramExtensionAtTrace`. Public `diagramGood` retains its
existing definition and `toTrace` convention; a checked definitional equation
connects the two. In particular the proof does not substitute a normalized
flip for a raw member of P. Connecting public predecessor goodness to this
raw premise requires the still-pending flip validity/normalization interface.

`matchingCover` now passes its count directly to `noncrossingMatching`, which
already applies `toNat`. This removes redundant normalization at that interface;
it does not permit invalid matchings. `nonzeroColors` has a public C getter,
with the same existing definition and metadata key.

## Costs and verification

Report: `build/proof-dev/four-color-kempe-final/report.json` (managed retention).
All figures include the selected challenge definitions; fresh means finitary
axioms without a preloaded mathematical theory.

| Result | Generated | Exported | Bytes | CPU seconds |
|---|---:|---:|---:|---:|
| cover hit, fresh | 26,256 | 18,144 | 169,284 | 0.016 |
| source goodness, fresh including cover hit | 34,692 | 23,690 | 221,265 | 0.017 |
| source goodness, continuation after cover hit | 11,081 | 7,967 | 74,244 | 0.010 |

These are shared mathematical preparation costs, not a per-boundary replay
charge. Each saved named result reuses in 6 generated calls / 4 exported
steps / 32 bytes. Fresh source-goodness generation partitions into 31,822
named-prerequisite calls, 2,860 target calls, and 10 outside calls. The
prerequisite count includes cover hit and cached context/Boolean/quantifier
laws. Exclusive attribution depends on the preparation order; the continuation
target includes some unnamed lazy work already prepared in the fresh ordering.
Do not add the two fresh rows: the larger one includes the smaller theorem.

```sh
python3 tools/proof-dev.py four-color-finitary \
  kempe-cover-hit diagram-cover-good diagram-extension-good \
  --fragment finitary --mode verify --profile
make check-four-color-finitary check-four-color-covers
```

The finitary suite checks all eleven statements from fresh bases and saved
results, using both checkers, and tests the seed and sufficient-flips proofs
with recipes/caching disabled. Definition construction leaves the axiom
inventory unchanged. The finite cover suite still checks all port counts
through fourteen, rejects an uncovered matching, and passes both integrated
checkers. No new cf219 bulk replay was necessary: its experimental interfaces
and exporter are unchanged. Its remaining admission count is still **21,713**.

The ordinary folds and existential-witness APIs made the argument short.
One mismatch exposed an unfolded `nonzeroColors` constant under a binder;
preparing its proved constant law and folding it fixed the problem without
expanding its set definition. Cover-hit preparation excludes diagram operators
it does not use. No shared prover changes or larger normalization budgets
were needed.

## Remaining consumers

- Prove the set-function Catalan decomposition/restriction theorem, connecting
  the checked Boolean covers to `matchingCover`. The finite compiler has not
  supplied this theorem merely by checking Boolean recurrences.
- Prove trace normalization/flip and palette interfaces, and connect the
  computational scanner representation to these set-function predicates.
- Instantiate the closure theorem in the existing filter form and replace
  the 21,516 conditional sufficient-flips assumptions. Measure shared
  preparation and individual applications separately.

The map-theoretic proof that actual exteriors form Kempe-closed families remains
later work. It is not needed for the abstract implication proved here.
