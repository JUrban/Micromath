# First generated admissions removed: count scans

2026-11-20. This implements the count-recurrence portion of stages 1–2 in
[GeneratedAdmissions.md](GeneratedAdmissions.md). The remaining, harder
semantic interfaces stay explicitly admitted in the isolated experiment,
as requested. No standard axioms were changed.

## Definitions and proofs

[`definitions/four-color/scans.c`](../../definitions/four-color/scans.c)
compiles a finite acyclic graph of count predicates using definitions only.
States are indexed by direction, remaining length, remaining active-port count
and accumulated XOR. Indexed lookup is constant-time; shared expressions also
share their kernel nodes. Invalid counts use false. At length zero the accepting
state is the normalized empty-list test; all other states reject.

The words are ordinary finite lists. Packed labels 0,1,2 denote the small
ordinals 1,2,3, constructed by successor; packed label 3 denotes zero, an
invalid edge difference. A nonterminal state is a disjunction of guarded
successor predicates on the tail. Its label tests use `toList`, and include
nonemptiness. Malformed lists therefore have empty-list behavior. Partial
suffixes are **not** normalized through `toTrace`.

The general list library now defines `listTail` as the graph on
`bigunion(listLength(X))` with value `toList(X)[1+i]`. Its three new laws are
proved from finitary axioms:

```
listTail(listCons(X,Y)) = toList(Y)
listTail(0) = 0
listTail(toList(X)) = listTail(X)
```

[`prover/four-color/scans.c`](scans.c) prepares the small ordinal equality
table and empty/head/tail/label interfaces once. It then proves the exact
consumer equations:

```
value = state(0,0)
successorState = state(consColor,consColor)
```

A cons transition never unfolds a successor state's body. It uses its cached
normalization equation. Boolean skeletons, compositions with tail, and complete
states share proved applications by `(node,input mode)`. Rejected branches are
not recursively evaluated. Five prepared Boolean application templates avoid
repeated equality conversions. The cache owns/relinquishes theorem references;
intermediate derivations use scratch scopes. Its storage is bounded by the
input definition prefix, not the number of concrete boundary evaluations.

The ordinary library does **not yet prove** the equivalence between this
compiled acceptance predicate and the earlier `traceSpace`/active-port
description. That finite XOR/reconstruction argument remains a prerequisite
for removing the sufficient-flips semantic interface. No placeholder theorem
for it was added. Flip, compatibility, observer, cover and graph interfaces
remain experimental admissions.

## Measurements

Same cf219 witness, SAT/LRAT input, layout `5,3,2,1,1,1,1` and cache settings:

| | Admitted-count control | Proved counts |
|---|---:|---:|
| Remaining experimental admissions | 70,986 | **65,616** |
| Generated kernel calls | 4,040,354 | 4,430,564 |
| Exported steps | 3,419,294 | 3,644,090 |
| Certificate bytes | 51,526,285 | 54,607,720 |
| Peak theorem-slot extent | 1,025,669 | 1,088,600 |
| Generation/export wall seconds | 3.14 | 3.32 |
| Peak RSS, KiB | 692,264 | 744,464 |

The proved version adds **304,929 calls of shared library/interface preparation**
and **87,526 calls for generated count equations**, removing all 5,370 count
admissions. Concrete count replay remains **79,615 calls**, including the
unchanged 3,351-call block-recipe preparation. Do not add those 3,351 twice.
Other small differences come from the defined constructors/state sharing and
the larger imported foundation. The certificate increase includes proofs that
the old estimate omitted; it is not extra work at every count evaluation.

The first replacement used 162,518 schema-generation calls. Direct Boolean
templates reduce that to 87,526, saving 74,371 total generated calls and 19,891
exported steps in the integrated proof (including their preparation).

Reports, including both independent checks:

* `build/four-color/count-admitted-control-cf219/summary.json`
* `build/four-color/count-proved-cf219/summary.json` — initial replacement
* `build/four-color/count-proved-optimized-cf219/summary.json` — current

An exhaustive width-14 schema test covers **1,441 parameter states / 7,205
empty-and-cons equations**, including the rejecting sink and invalid label.
It takes 305,240 preparation calls, 105,416 law-generation calls, and 84,401
calls to wrap the laws into the test challenge. Total: 502,329 generated,
283,156 exported, about 0.16 seconds. Requesting every law a second time costs
**zero kernel calls**. This test is broader than cf219's requested states;
its test-wrapper cost is absent from the diagram replay.

## Validation and continuation

`make check-four-color-scans` checks widths 0,2,14 against independently
constructed transition endpoints, confirms no new axioms, and runs both
checkers. It also tests the integrated wheel with proved counts and the
historical `--admitted-counts` comparison. The latter is explicitly a comparison
backend; edge-mode production defaults to proved counts. Legacy vertex mode
still has admitted counters.

Additional checks: all 44 list challenges fresh/continuation/reuse;
`check-four-color-finitary`; `check-four-color-flips`; 194 FOL checks and 36
planned-equality checks with independent replay. The fresh list run exposed
an initialization-order problem from automatic unary preparation inside context
transport. Automatic preparation now handles constants only; unary preparation
remains explicit. The new tail proofs and existing list suite cover that
regression.

Reproduce cf219 using the witness command in
[DiagramCertificate.md](DiagramCertificate.md), then:

```
python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/scans-current/cf219.witness \
  --block-layout 5,3,2,1,1,1,1 \
  --output build/four-color/NEW-COUNT-RUN
```

Add `--admitted-counts` for the control. The runner removes large certificates
after checking. Next: define the partial-word flip transducer and prove its
empty/cons equations, reusing these list interfaces and Boolean templates;
keep the whole-trace semantic bridge explicit until proved.
