# Presentation subtrees

Current default: [native component replay](NativeConsumers.md#native-component-assembly).
`--legacy` selects the historical evaluator used by the measurements below.
The checked semantic contracts are unchanged; current cost comparisons are in
[NativeConsumers.md](NativeConsumers.md).

Implemented: unlabelled complementary `Pcase` splits with both children closed,
consuming assembled hubcap theorems or checked reducibility matches. The complete
subtree containing the first three reference hubcaps passes both checkers.
This does not establish full `present7.v` coverage.

## Contract and argument

A certificate is a False-terminated tuple
`P=(hub,rootPart,nodes,hubcaps,matches)`. The last postorder node is the root.
Each node is `(box,kind,pivot,low,high)`:

- kind 0: pivot indexes an assembled hubcap. Its hub is the same, and this
  node's box is contained in that hubcap's decoded part.
- kind 1: pivot is `(cell,cut)`. Both children strictly precede the parent;
  the U2 kind-3 checker verifies exact complementary intersections with
  `degree[cell]<=cut` and `degree[cell]>cut`, including unchanged other cells.
- kind 2: pivot indexes a fully checked quiz match at this hub; node box is
  contained in the matched box. Its actual source exclusion remains a premise.

Every box has exactly five cells per sector. RootPart is valid with length hub,
and its decoded box equals the root node's box. Terminal indices and child
indices are checked; an unrecognized node kind cannot close a branch.

First prove each hubcap conclusion through the existing component pipeline;
check every match with the existing finite checker. Then evaluate the finite
node/root checks and the conjunction of those actual component facts. A fixed,
input-independent presentation-induction schema yields nonpositive actual map
charge on rootPart, assuming all actual source exclusions. This schema still
needs its mathematical proof. It introduces no per-node or per-subtree fact.

## Reference semantics and deliberate scope

`present.v`'s `succeed_by_split` tracks two parts p0 and p. A labelled split
records `successful p0l`, which can be stronger than success of its concrete
first child. `Similar` additionally transports by rotation/reflection. This
initial unlabelled checker does neither: it proves direct full coverage of the
supplied root part. Do not import labels as aliases or silently discard p0.
Fan splits also require the reference's typed-part refinement; splitting an
unconstrained inactive observation is not a substitute for that refinement.

The smaller reference trial is the complete `s[6]>5` subtree immediately below the
first hubcap's `s[4]>7` alternative. Its root has `s[4]=7`; the children are
the second and third Hubcap commands of present7.v. All twelve local numerical
premises must be generated and checked. The larger trial adds the first hubcap and the enclosing
`s[4]>7` split. It checks three hubcap leaves, two complementary splits and
seventeen local bounds (537 bound-DAG nodes, 68 matches, 21 distinct oriented
source objects). This proves the concrete enclosing part, not the potentially
stronger successful part recorded by an earlier reference label.

## Measurements and lifetime policy

The driver defaults to raw streaming and limits address space to 1.5 GiB,
individual files to 1 GiB and each subprocess to 30 seconds. It removes the
large dump/certificate immediately after both independent checks, retaining
small reports, hashes and profiles.

| Trial | Generated calls | Raw exported steps | Certificate bytes | Slots | Peak RSS (KiB) |
|---|---:|---:|---:|---:|---:|
| Two hubcaps, retain all evaluations | 34,204,969 | 34,204,975 | 510,653,745 | 6,285,264 | 855,148 |
| Two hubcaps, selective retention | 34,800,050 | 34,800,056 | 513,252,585 | 5,289,359 | 790,412 |
| Three hubcaps, selective retention | 52,502,382 | 52,502,388 | 798,120,014 | 8,312,707 | 1,134,000 |

Reports: `build/four-color/presentation-s6-v1`, `presentation-s6-v3`, and
`presentation-s4-v3`. Generation took 6.42 s for the two-hubcap selective trial;
the three-hubcap trial took 11.51 s while regression tests were also running,
so its timing is not a clean speed comparison. Both three-hubcap checks took
about 3.8 s each in that run. Untrimmed three-hubcap construction exceeded the
same address-space cap; no successful untrimmed certificate is claimed.

Between hubcaps, release temporary evaluation theorems. Retain actual derived
component facts, constructor lengths/indexing, small arithmetic, completed box
relations and shape/quiz/rule checks. No retained host-side result substitutes
for a kernel theorem. This released 2,665,158 cached equations in the larger
trial. The first coarse policy yielded 865,279,737 bytes; retaining selected
reusable calculations recovered 67 MB. `--keep-cache` reproduces the untrimmed
comparison. More aggressive pruning is not automatically a certificate saving.

Of the three-hubcap generated calls, local-bound checking/induction accounts
for 52,261,419; weighted aggregation 42,900; map transport 538; count-to-score
1,009; final score composition 93. Component alignment, presentation checks,
constant preparation, Boolean preparation and output make up the remainder.
`component_calls` is already included in `evaluation_calls`.

There are **177 fixed schemas**: 171 finite evaluation laws and six generic
mathematical implications. The presentation induction is the sixth implication;
all remain experimental admissions. No instance/leaf/split theorem is admitted.
Actual source exclusions remain hypotheses.

```
make -j2 check-four-color-presentation
python3 prover/four-color/experiment/presentation-replay.py \
  --three-hubcaps --output build/four-color/NEW-PRESENTATION
```

The regression checks both export modes, hubcap and direct-match leaves,
whole-input reuse and duplicate terminal reuse across cache trimming. Twenty
malformed or unproved inputs are rejected, including incomplete splits, cycles,
wrong root boxes, missing terminals and unproved local budgets. The neighboring
hubcap assembly, guarded/local bounds, quiz-match, parts, discharge, weighted
hubcap and structural/coloring assembly suites also pass.

The shared component recipe avoided duplicating hubcap proof construction.
The concrete friction was retaining millions of temporary equations across
terminals; the bounded replay exposed it, and explicit cache lifetimes resolved
it without increasing limits. Remaining semantic work is reference forced-part
labels and rotation/reflection reuse, followed by complete command import.

The [scoped extension](ScopedPresentations.md) now implements explicit base/label
invariants, rotation/mirror reuse and the first actual reference Similar branch.
The simpler checker above remains a useful regression and cost baseline.
