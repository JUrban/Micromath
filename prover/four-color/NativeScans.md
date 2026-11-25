# Proved native observation scans

2026-11-20. Stage 5 removes all **6,720** cf219 native-state assumptions
(1,344 empty, 3,744 valid-transition and 1,632 invalid-transition equations).
There are **no replacement assumptions**. This does not discharge the 24
semantic goodness-to-observation interfaces.

## Definition and proof interface

The [definition factory](../../definitions/four-color/observations.c) constructs
finite weighted list scans using the same selectors and normalized tails as the
count and compatibility compilers. A state has the form

```
N(X,Y) = match(X) && Y
```

At a terminal position, `match` either tests that the normalized list is empty
(the reconstructed color is zero), or is false. At a nonterminal position,
`match` is the current weight conjoined with the disjunction of the three valid
letter/next-state cases. In the diagram instance, the weight is
`bad && colorAtom[vertex][palette[currentColor]]` and the successor color is
`currentColor XOR edge`. Edge labels 1,2,3 are valid; zero is rejected.
The factory uses definitions only, with no opaque state symbols or assumptions.

The [proof compiler](observations.c) establishes these raw kernel equations:

```
Y/False = N(False,Y)
(weight && nextState) = N(consEdge(X,X),Y)  # valid transition
False = N(consEdge(X,X),Y)                  # invalid transition
N = N(toList,Y)                            # input normalization
```

The accumulator is arbitrary and never normalized as a list. Non-list inputs
have the empty-list behavior. The exact diagonal constructor and output filter
nodes are retained, so native block evaluation and LRAT prefix ordering require
no clause conversion or extra work per concrete transition.

Unary matching uses the existing Boolean DAG compiler. A state's unary law is
derived from its cached normalization equation and the unary law of `toList`;
this does not register new arity metadata for generated states. The binary
compiler then preserves Y and uses Boolean associativity to produce the exact
consumer shape. Weight constancy must be supported by actual kernel theorems;
a caller-supplied symbol is not taken as evidence of constancy.

Normalization preserves the Boolean skeleton, rather than reducing it. This
allows false/true weights and identically rejected suffixes while preserving
exact node identity. Empty/cons evaluation still simplifies Boolean branches.

Laws are requested lazily, shared by actual state node and input mode, and
returned as cache-owned handles that survive caller scratch resets. Shared
subexpressions reuse the scan cache. All scan definitions precede compiler
initialization. Identical weights/successors in different graph constructions
share nodes and laws within the same state. There is no persistent generated-law
registry across separate exporter processes yet.

## Full cf219 comparison

Same witness, block layout `5,3,2,1,1,1,1`, selected seeds and SAT input in both
runs. Earlier proved-count, compiled-flip and proved-compatibility paths enabled.
Both the kernel checker and independent C checker pass.

| Measure | Admitted native control | Proved native states |
|---|---:|---:|
| Remaining experimental assumptions | 28,433 | **21,713** |
| Generated calls | 4,832,310 | **4,858,964** |
| Exported steps | 3,862,326 | **3,879,807** |
| Certificate bytes | 57,729,060 | **57,967,787** |
| Peak theorem slots | 1,137,255 | **1,145,621** |
| Generation/export seconds | 3.56 | **3.55** |
| Proved-run peak RSS, KiB | — | **887,480** |

The migration adds **0.45% exported steps** and **0.41% certificate bytes**.
Native preparation is **22 shared calls + 26,297 state-derivation calls**;
repeated requests cost zero. Concrete native evaluation is 374,866 calls
(control: 374,887), and subsequent SAT filter input handling is 141,798
(control: 141,799). The 7,145 block-preparation calls are included in concrete
evaluation, not additional to it. Native derivation is accounted separately
from replay, even though it runs lazily inside replay. Both the overall phase
partition and the native evaluation subpartition are checked.

The admitted control's challenge and certificate hashes exactly match the
previous compatibility milestone. No SAT task or SAT representation changed.
The small timing difference is not claimed as a performance improvement.

Reports: `build/four-color/native-control-cf219/summary.json` and
`build/four-color/native-checked-cf219/summary.json`. Large dumps and certificates
were removed after verification; only reports and small logs remain.

## Verification

```
make check-four-color-observations
make check-four-color-compatibility check-four-color-scans \
     check-four-color-flip-schemas check-four-color-flips \
     check-four-color-finitary check-four-color-assembly

python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/scans-current/cf219.witness \
  --block-layout 5,3,2,1,1,1,1 \
  --output build/four-color/NEW-RUN
```

Add `--admitted-native` for the control. Output directories must be fresh.
See [CountScans.md](CountScans.md) for witness regeneration.

The standalone regression tests widths 0,2,14, all four reconstructed colors,
all four input letters, empty input and normalization, with false/true and
nontrivial proved constant weights. Equations retain arbitrary X and Y, rather
than checking only concrete accumulator values. Reconstructed states in a
second construction share their nodes; repeated laws reuse the same handles
with zero calls, including after caller scratch resets.

The largest test proves **2,160 equations**, with 305,279 shared preparation
calls, 91,040 schema calls and 20,466 equality-test wrapping calls. Including
conjunction assembly: 419,012 generated / 280,537 exported steps / 2,774,731
bytes, about 0.15 seconds. These exhaustive test wrappers and uncommon
false/true-weight cases are not the production replay cost. The challenge
contains exactly the finitary input axioms, and both checkers pass.
All related count/flip/compatibility/finitary/combined regressions pass, including
raw/pruned replay and corruption rejection.

## Remaining work and workflow

Next is **stage 6: checked matching-cover certificates**. Remaining assumptions
are 21,516 sufficient-flips instances, 171 extension interfaces, 24 semantic
observation interfaces, and two generic flip induction interfaces. Whole-trace
characterizations remain part of their semantic replacement, not consequences
of the local scan equations alone. The legacy mismatch backend is still an
explicitly admitted comparison path.

The existing list-scan compiler and cache-lifetime tests made this migration
small. The useful additional regression was exact phase accounting: it caught
lazy schema work being counted again in native block composition. Normalization
also needed to preserve unreduced Boolean skeletons for degenerate weights;
that is now tested directly. No new tooling framework was needed.
