# Finite degree constraints for discharging

U2 computational layer: implemented and independently checked. The operations
are **definitions**, in `definitions/four-color/parts.{c,h}`; their concrete
computations are replayed by `experiment/parts-certificate.cpp` using the shared
finite evaluator. Hard global soundness proofs remain admitted in this isolated
experiment, as in U1. Nothing is added to the ordinary axioms.

## Representation and exact consumer contracts

An interval is `(lower,upperExclusive)`, with both fields normalized by `toNat`.
**Upper zero means infinity**. Thus reference `Pr99` is `(9,0)`, not `[9,9]`;
`Pr55` is `(5,6)`. The interval is empty when the upper endpoint is nonzero and
not greater than the lower endpoint. Empty intervals are allowed rather than
silently replacing an impossible branch with a satisfiable one.

A degree box is a list of intervals. A reference sector occupies five cells:
spoke, hat, fan1, fan2, fan3. Absent fans impose `(0,0)`, meaning no constraint.
Explicit fans fix the spoke degree to 6, 7 or 8, as the reference constructors
do. The importer rejects a mismatched fan count. Whole absent sectors likewise
impose no constraints; any minimum-degree-5 hypothesis belongs to the surrounding
minimal-counterexample argument, not the interval calculus.

`partFit(P,D)` conjoins membership of `toNat(listAt(D,i))` in P's i-th interval.
Both arguments use ordinary total list operations, so non-lists are empty and
missing observations are zero. The semantic theorem quantifies **all** D; it
is not a statement just about the particular graph used to generate a witness.

Certificate data is a False-terminated tuple

```
(kind, P, Q, R, index, cut)
```

represented by nested logical pairs. The following operations are checked:

| Kind | Finite check | Universally quantified conclusion |
|---|---|---|
| 0 | P is at least as long as Q; intervalwise containment | fit(P,D) implies fit(Q,D) |
| 1 | An in-range index witnesses disjoint intervals | not (fit(P,D) and fit(Q,D)) |
| 2 | R has the maximum length and each interval is the intersection | fit(R,D) = (fit(P,D) and fit(Q,D)) |
| 3 | Q and R agree with P off index; at index they intersect with `<=cut` / `>cut` | fit(Q,D) = (fit(P,D) and D[index]<=cut), and the complementary equation for R |
| 4 | Q is the left rotation of P by cut cells, cut<=length(P) | for length(D)=length(P), fit(Q,D) = fit(P, inverse-rotated D) |

Kind 3 proves the exact two child formulas, hence both exhaustiveness and
incompatibility. It does not merely show that each child is contained in its
parent. Degenerate splits, including an empty child, are valid. Kind 1 supplies
a local witness; it need not discover every semantic incompatibility. There is
no assertion that an unresolved comparison is genuinely straddling.

Rotation at the degree-vector layer works in cells; reference sector rotations
use multiples of five. `partShiftFit` evaluates the inverse permutation without
constructing an intermediate list. Zero/full-length rotations and empty boxes
are supported. Mirroring is **not** ordinary reversal and is deliberately not
implemented by this operation.

`partInstance(C,D)` is the unquantified consumer formula. `partConclusion(C)`
is its universal closure, allowing callers to instantiate it with their own
observations rather than unfold a new graph-specific comparison proof.

## Map-facing definitions

`definitions/four-color/part-map.{c,h}` defines the actual observation vector,
partial fit and exact fit. At anchor x the five degree observations are the
face-orbit cardinalities at

```
edge(x), edge(face^2(edge(x))), edge(face^3(edge(x))),
edge(face^4(edge(x))), edge(face^5(edge(x))).
```

This is `subpart_loc_move` / `fitp` in the local reference `part.v`, lines
892–933. Each next sector starts at `face(x)`. A natural recursion builds the
vector, carrying the current dart and the accumulated list. Maps use
`toFiniteMap`, observations use natural cardinality, and all definitions are
finitary.

`partMapFit(P,(map,(anchor,n)))` checks the box length is 5*toNat(n), then applies
`partFit` to these observations. `partMapExactFit` also checks hub arity=n.
These definitions are loaded in the experimental challenge build. Their
geometric prefix/rotation transport laws are **not yet proved**. Those are fixed
mathematical interfaces for later consumers, not input-specific facts hidden
in the current certificates. In particular, vector rotation alone does not
establish a `Similar` command about a reanchored or mirrored map.

## Assumptions, reuse and tests

Exactly **36 input-independent schemas** precede input loading:

- 23 shared natural/list evaluation laws;
- 12 recurrence equations for six conjunction folds;
- one generic `partCheck(C) => partConclusion(C)` soundness statement.

No per-interval, per-part, per-graph or per-branch fact is admitted. The concrete
checker checks every supplied intersection/split/rotation result. Its expressions
and evaluations share kernel nodes and retained results across cases; duplicate
whole cases reuse their proof. The exporter dependency-prunes the certificate,
and the generator releases its evaluation cache at the end.

`--sample` directly evaluates `partInstance` on supplied `(certificate,D)` pairs.
It uses the 35 evaluation laws, **without any checker-soundness assumption**.
This tests the semantic formula independently of the implication used by the
main mode. It is still experimental evaluation under those generic laws, not a
claim that these laws have already been proved from axioms.

Offline regressions cover all pairs of the reference's 15 interval types,
splits across and outside their bounds, empty intervals/boxes, unequal lengths,
repeated cases, nonuniform three-sector rotations, and symbolic infinity.
They check 545 valid algebra cases and 6,007 concrete semantic samples. Both
independent checkers accept the exports. Fourteen malformed finite witnesses and
five false semantic samples are rejected. Source parsing tests check fans and
range syntax; the checker does not trust the Python proposal code.

The map adapter is construction-checked in the finitary setup and reviewed
against the reference locations. No map-theory transport proof is claimed by
these ground semantic tests.

## Measurement

The measured batch contains **689 cases**: 541 algebra fixtures and four
operations on each of the **37 literal definitions** in `discharge.v`.
The reference's **38-entry multiset** duplicates drule1; this run is not a
certificate for that multiset, its symmetrization, or its score semantics.
Those remain U3.

| Generated kernel calls | Exported steps | Certificate bytes | Used slots |
|---:|---:|---:|---:|
| 2,467,703 | 1,417,794 | 14,866,774 | 408,519 |

Generation/export wall time: 0.958 s. Peak RSS: 226,796 KiB. Each checker:
about 0.051 s. These are proof-recording costs; definitions and fixed schemas
are in the starting snapshot. Report and exclusive operation profile:
`build/four-color/parts-reference-v1/summary.json` and `costs.tsv`.
Largest costs are ite (595k generated), list lookup (451k), and split rows
(264k). The generated/exported gap includes temporary unfolding/packing work;
no per-case exported cost is inferred from this shared batch. These are U2
costs, not a forecast for the complete unavoidability proof.

```
make -j2 check-four-color-parts
python3 prover/four-color/experiment/parts-replay.py \
  --output build/four-color/NEW-PARTS-RUN
```

The driver caps time at 30 s, address space at 1.5 GiB and individual files at
1 GiB, checks workspace headroom, and removes temporary dumps/proofs even on
failure. Reports remain small. Workspace remains about 2.2 GB.

The shared evaluator avoided another proof engine. Testing the semantic formulas
directly caught the risk of vacuous multi-sector tests, and three-sector examples
check rotation direction. The main remaining interface work is the reference's
nontrivial mirror/converse geometry and the exact discharge-rule multiset, not
more local interval arithmetic. Follow U3 in
[UnavoidabilityCertificates.md](UnavoidabilityCertificates.md).
