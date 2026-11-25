# Local charge-bound certificates (U4)

Work in progress. First consumer: a complete bound on the difference between
counts of target and source rules, for one or two positions of a fixed hub.
Use the U3 catalog/selection definitions and U2 degree boxes. Geometric score
transport is a fixed mathematical interface, not part of the finite search.

## Search invariant

A postorder DAG node contains a degree box P and a list E of excluded target
indices. Its meaning for observations D is

    fit(P,D) and, for each i in E, not fit(target[i],D).

Every node must establish the same bound

    count(targets fitting D) + negative <= count(sources fitting D) + positive.

Root P is the supplied part's decoded box and E is empty. Source/target tables
come from the fixed 71-entry rule multiset, selected by hub arity and aligned
with the supplied one-/two-position list. Repeated positions/rules count with
multiplicity. All degree vectors have length 5*hub. Positions are zero-based;
rule alignment is position-2 modulo hub, following `hubcap_rot`.

A node is one of:

- Arithmetic: compatible, non-excluded target rules upper-bound the target
  count; source rules forced by P lower-bound the source count. Check the
  corresponding natural-number inequality, retaining negative bounds exactly.
- Incompatible: an interval of P is empty, or P forces a rule in E.
- Split on target rule i: both child indices must be smaller than this node's
  index. The positive child has box P intersect target[i] and the same E;
  the negative child has P and E with i appended. Check both state transitions.

Induction on node index proves the root bound. The children partition on
whether target[i] fits; no claim that the generated search is complete is
needed. Input indices and both children must be checked. A host search result
or termination budget is not evidence.

The first version has no reducibility leaf. A search needing one must report
an open branch and cannot produce a successful bound certificate. Later U4
work must add explicit catalog occurrences with checked matching witnesses,
then connect their exclusion under the appropriate minimal-counterexample
hypothesis. It must not introduce an admitted `redp` Boolean.

The [quiz certificate interface](QuizCertificates.md) now checks the catalog
traversals and a concrete cf001 neighborhood match in the first site-2 <=5
open branch. [GuardedBounds.md](GuardedBounds.md) now integrates matched leaves
and complementary range splits in a separate conditional theorem. These checks
do not change the universal degree-vector theorem below.

## Implemented interface

The arithmetic/incompatibility search is now implemented and checked.
`definitions/four-color/local-bound.{c,h}` defines the tables, node checker,
semantic count formulas and universal conclusion. No new ordinary axiom is
introduced. `experiment/local-bound-input.py` proposes a postorder DAG;
`local-bound-certificate` verifies it with the common finite evaluator.

Input is a False-terminated tuple

```
C = (hub, typedPart, sites, positive, negative, nodes)
node = (box, excludedTargetIndices, kind, pivot, yesChild, noChild)
```

The root is the last node. The checker verifies the root box against the decoded
input part, its empty exclusion list, all node widths and exclusion indices,
one or two valid site indices, hub>=2, and input part validity/size. All scalar
and list reads use the existing totalizations. Children must precede their
parent; both state transitions are verified, not merely their numeric results.
Repeated positions and repeated rules contribute with multiplicity.

Both source and target tables are derived from the fixed U3 catalog. For a
site j the reference shift is `(j-2) mod hub`. Rules are moved into the original
part's coordinate system using the inverse permutation. Thus one common box
handles a paired-position bound; the search need not maintain two separately
rotated part states. Missing rule constraints are filled with the universal
interval. Only the first hub sectors are retained; source selection has exactly
that size. Dropping additional target constraints, should there be any, only
weakens the target restriction and increases its upper bound. It is not used
to justify an exact incoming-score equality.

The semantic conclusion is

```
for every degree vector D of length 5*hub:
    partFit(decodedPart,D) implies
    count(localTargets(C) fitting D) + toNat(negative)
      <= count(localSources(C) fitting D) + toNat(positive).
```

This is a natural inequality, so a negative signed bound is retained exactly
without truncated subtraction. The instance operation is also defined and can
be checked directly using `--sample`. The geometric relation between these
counts and `dscore2` remains a fixed mathematical interface; it is not assumed
as an instance-specific fact in this certificate.

Exactly **104 fixed schemas** are used: 103 shared evaluation/fold laws and
one generic implication from the defined DAG checker to the defined universal
conclusion. The proof of that last schema is the node-index induction above;
it remains admitted in this experiment. **No per-node, per-bound or per-part
fact is admitted.** Sample mode evaluates concrete conclusions using only the
103 evaluation laws, without DAG soundness.

## Checked examples and cost

The input part is the explicit degree constraint state at the first terminal
Hubcap in local `present7.v`: spokes 1,2,3 have degree 5; spokes 4,5 are >=8;
spoke 7 is >=7; hat 6 has degree 5. Other spokes/hats retain the default >=5
range; unused fans remain unconstrained. This is **not** a certificate of the
preceding presentation branches (U5).

| Sites (one-based) | Signed bound | DAG nodes | Scope |
|---|---:|---:|---|
| 4 | -2 | 1 | Actual first-hubcap numerical premise |
| 5 | 0 | 1 | Actual first-hubcap numerical premise |
| 7 | 21 | 7 | Branching test; not the much stronger requested hubcap bound |
| 4,5 | -2 | 1 | Paired-position test |

The standalone runs start from the same finitary base and fixed definitions.
The first single bound was used to compare two optimizations:

| First bound implementation | Generated | Exported | Bytes | Wall time |
|---|---:|---:|---:|---:|
| Initial concatenation tables | 5,588,959 | 3,811,495 | 40,606,731 | 2.26 s |
| Direct cons construction | 3,658,641 | 2,538,401 | 27,030,727 | 1.44 s |
| Plus short-circuit compatibility | 2,905,134 | 2,020,813 | 21,521,127 | 1.15 s |

Direct cons folds traverse row indices in reverse, preserving the final table
order. Compatibility is a conjunction of non-disjointness checks; it stops at
the first incompatible interval instead of counting all incompatible intervals.
The first bound's exported cost fell **47%**, generation **48%**, and peak RSS
from 601,420 to 318,304 KiB. These changes reduced executed work as well as the
export, without changing the mathematical count bound.

The complete four-case batch shares preparation and exports:

- **6,228,338 generated calls; 4,170,818 steps; 51,681,131 bytes**;
- **2.62 s**, peak RSS **763,052 KiB**, **1,116,952** used theorem slots;
- standard and independent checking about **0.17 s** each.

The initial combined run exhausted its 1.5 GiB address-space limit during
export. The bounded driver removed its artifacts; the optimized batch passes
under the same limit. Reports are `local-bound-first`, `local-bound-cons`,
`local-bound-shortcircuit`, and `local-bound-batch-v2` under `build/four-color/`.
These include catalog/alignment preparation; the entire standalone-run cost
must not be attributed to a single arithmetic leaf or multiplied by every
future local search. No full unavoidability cost forecast is made yet.

## Verification and next obligation

Regression tests check six DAGs (including repeated sites and both contradiction
forms), 15 non-vacuous pointwise samples, and one false semantic sample. Both
checkers accept valid exports. Seventeen corrupt DAGs are rejected, including
cycles, forward references, omitted/reused children, wrong state transitions,
false incompatibility, invalid exclusions, altered root data and an invented
reducibility leaf. Open search branches and node-budget exhaustion fail
explicitly rather than producing a certificate.

```
make -j2 check-four-color-local-bound
python3 prover/four-color/experiment/local-bound-replay.py \
  --output build/four-color/NEW-LOCAL-BOUNDS
```

The driver uses the same 30-second / 1.5-GiB / 1-GiB-per-file bounds as U1–U3,
and deletes temporary dumps and proofs. Workspace remains around 2.2 GB.
The parts, discharge, hubcap, structural, encoding and combined-assembly
regressions also pass after the shared evaluator's cons-fold addition.

**U4 remains incomplete.** Stronger reference bounds encounter branches that
need reducibility. Next, add an explicit catalog-occurrence matcher and connect
its exclusion under the minimal-counterexample hypothesis. Do not add a
`redp=true` leaf to the current statement: the current theorem quantifies all
degree vectors, whereas reducibility does not rule out those vectors in general.
Use a separate guarded map theorem, or an explicit list of exclusion premises
that are then discharged by checked occurrence certificates. Keep the existing
universal arithmetic theorem unchanged. A complete hubcap still needs every
one of its local premises, followed by U1 aggregation; U5/U6 remain afterward.

The shared evaluator made the first end-to-end bound straightforward to connect.
Profiling exposed the table layout and unnecessary full disjointness scans;
both fixes had measured benefits. The resource limit caught the initial batch's
memory growth before workspace exhaustion. The next friction is mathematical
and representational: checked reducible occurrences and their correct guard,
not another local numeric calculation.
