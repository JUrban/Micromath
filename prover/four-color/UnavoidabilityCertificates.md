# Unavoidability certificate generators

Status: **terminal hubcap aggregation, degree-box algebra and discharge-rule
compilation implemented and independently checked**.
The first hubcap's numerical count bounds are checked with explicit configuration
exclusions. Their [assembly](HubcapAssembly.md) now obtains nonpositive actual
map charge through fixed generic score-transport/aggregation schemas.
Presentation-tree coverage and global unavoidability remain unfinished.
Hard mathematical soundness lemmas remain
explicitly admitted in this experimental phase; no input-specific fact is
admitted.

## Interfaces and execution order

The reference separates three logically different checks:

1. `hubcap_cover`: the listed one-/two-position bounds imply nonpositive total
   charge. This is finite weighted arithmetic.
2. `hubcap_fit`: each listed bound follows from the degree constraints of the
   current part, the discharge rules, and exclusion of reducible subparts.
3. The presentation covers all relevant parts by degree splits, symmetry,
   reducible leaves and successful hubcaps. Additional arguments cover
   arbitrarily large hub degrees.

The first generator below closes **1 only**, with all local bounds retained as
premises. This is more specific than the old pilot's one LIA example: the
certificate now refers to defined finite hubcap data, checks its incidence
coverage and signed budget, and exports a theorem universally quantifying the
integer score vector. It also handles the reference's integral rounding case.

The remaining milestones, in consumer order, are:

- **U1 — terminal aggregation: checked.** `hubcapCheck(H)` implies
  `hubcapConclusion(H)`; no local fit assertion is inferred.
- **U2 — parts and degree intervals: computational layer checked.**
  [PartsCertificates.md](PartsCertificates.md) specifies the totalized intervals,
  finite degree boxes and map observation adapter. Certificates prove universal
  containment, incompatibility, intersection, complementary split and rotation
  formulas on observations. All 689 measured cases pass both checkers under 36
  fixed schemas; infinity remains symbolic. Map transport laws are still global
  mathematical obligations, not implied by the finite permutation check.
- **U3 — discharge-rule specialization: computational layer checked.**
  [DischargeCertificates.md](DischargeCertificates.md) records the 38-entry base,
  71-entry symmetrization, mirror/converse, source/target selection and reference
  classification. The 121-case reference batch and 224-case regressions pass
  both checkers under 67 fixed evaluation laws, without a computation-soundness
  admission. Geometric/counting soundness remains global mathematical work.
- **U4 — local bound search: all first-hubcap count premises checked.**
  [LocalBounds.md](LocalBounds.md) implements complete one-/two-position count
  bounds using arithmetic, incompatibility and two-child rule splits. Its
  original theorem remains universal over degree vectors; the guarded extension
  has a separate minimal-counterexample guard. A leaf must be an arithmetic bound,
  an incompatible branch, or a concrete configuration occurrence with a checked
  match. The latter consumes the checked catalog shape/encoding certificates;
  an unchecked `redp` Boolean is not evidence.
  [QuizCertificates.md](QuizCertificates.md) now supplies checked source quizzes
  and exact-arity matching. [GuardedBounds.md](GuardedBounds.md) integrates
  cf001 into the site-2 <=5 and sites-1+3 <=7 conditional map bounds and adds
  checked complementary range splits. Reflected source maps close sites-6+7 <=0
  with a 293-node DAG and 29 matches. All five numerical premises now pass both
  checkers. Actual configuration exclusions remain explicit hypotheses, including
  those of reflected maps; reflection is not an unchecked source identification.
  [HubcapAssembly.md](HubcapAssembly.md) connects all five bounds to actual
  signed map scores and U1 aggregation in one checked certificate. Count-to-score
  transport and final composition have fixed global schemas; their mathematical
  proofs remain deferred. No concrete bound or completed branch is admitted.
- **U5 — presentation coverage (partial).** The [subtree checker](PresentationCertificates.md)
  now checks the first three reference hubcaps and their two complementary
  splits, plus a direct-match terminal regression. All seventeen local bounds
  and their actual component facts are checked; no terminal is admitted.
  [Scoped reuse](ScopedPresentations.md) now checks forced-part labels and
  rotation/mirror transport, including the first `Similar to *L6_1[4]` using
  those three hubcaps. [Typed fan refinement](TypedRefinements.md) is now checked on a real subtree;
  **All 480 explicit Reducible and 1,989 Hubcap terminal witnesses are now
  checked**, with both checkers, under their retained source exclusions and
  root forcing hypotheses. See [complete costs](FullCatalogCosts.md). Complete
  presentation composition, all Similar dependencies and full import remain open.
  Interpret the remaining
  `Pcase`, `Similar` and terminal
  commands in `present7.v`. Prove that both children exhaust each split, check
  the premise transport for symmetry/reuse, and discharge every hubcap premise
  using U4. The root result is the arity-7 exclusion obligation, conditional on
  the fixed mathematical schemas and the relevant reducibility facts.
- **U6 — remaining degrees and global consumer.** Apply the same machinery to
  the remaining presentations. Use symbolic transfer bounds for the unbounded
  high-degree cases, then combine with the Euler charge/conservation theorem.
  The final occurrence predicate and catalog version must match reducibility.

This ordering completes generated checks before proving the difficult map,
Kempe, occurrence/contraction and discharging soundness mathematics. It does
not treat those theorems as already established. Nor does checking arity 7
alone imply unavoidability for all maps.

## U1: data and mathematical statement

[`hubcap.h`](../../definitions/four-color/hubcap.h) specifies

```
H = (hubSize, rows)
row = (sites, (weight, (positive, negative)))
```

`sites` is a list of one or two zero-based positions. Multiplicity is meaningful:
`[i,i]` denotes twice the score at position i. The bound is
`toNat(positive) - toNat(negative)`; it need not be a canonical signed encoding.
The checker validates weights 1 or 2, site-list lengths and all index bounds.
Hub size, magnitudes and weights use the existing `toNat` convention; score
entries use `toInt`. Invalid score lists are interpreted through the standard
total list lookup, including zero for missing entries.

Let `s_i = toInt(listAt(scores,i))` for each `i < toNat(hubSize)`. The defined
premises are the conjunction of `sum(s_i for i in sites) <= positive-negative`
over the rows. The defined charge is

```
60 - 10 * toNat(hubSize) + sum(s_i)
```

`hubcapConclusion(H)` universally quantifies `scores` and says that those
premises imply charge <= 0. Thus the actual certificate proves a bound on the
entire charge, not merely independent numeric checks with no semantic consumer.
The operation definitions are in `definitions/four-color/hubcap.c` and require
only finitary axioms.

The checker verifies that the weighted incidence count at **every** position
is exactly 2. It then checks, using natural arithmetic,

```
weightedPositiveSum + 120 <= 20*hubSize + weightedNegativeSum + 1.
```

Multiplying the premises by their positive weights and summing yields
`2*charge <= 1`. Since the charge is an integer, this implies `charge <= 0`.
The `+1` is intentional: reference `hubcap_cover` starts its accumulator at
`2*dboundK(n)-1`. Removing it would reject 160 valid terminal hubcaps in
`present7.v`. For example, seven cyclic pair bounds `s_i+s_(i+1) <= 3`
cover each position twice and give `2*sum(s_i) <= 21`, hence `sum(s_i) <= 10`.
This implication would fail for unrestricted real scores.

For the first reference hubcap, the bounds are

```
s2 <= 5, s4 <= -2, s5 <= 0, s1+s3 <= 7, s6+s7 <= 0
```

(using the reference's one-based notation). Every position appears once, so
weighting each bound by 2 covers it twice. Their unweighted sum is 10, which
cancels the degree-7 initial charge -10.

## U1: generator, assumptions and sharing

- `hubcap-input.py` extracts literal `Hubcap` commands, converts indices and
  proposes weights from occurrence counts. It rejects unparsed syntax. Its
  source interpretation and proposed weights are untrusted.
- `hubcap-certificate` uses the reusable ground evaluator from
  `structure-proof.cpp`. A small `GroundCheckFamily` interface supplies defined
  operations, finite-fold recipes, the checker and its conclusion. The
  structural and coloring-assembly modes remain unchanged.
- The evaluator derives every concrete condition by kernel equality, sharing
  ground terms/evaluations and repeated whole-case results within the input.
  The final challenge is a balanced conjunction of the conditional conclusions.
- Exactly **34 fixed global schemas** precede input loading: 23 common natural/
  list equations, 10 recurrence equations for the five hubcap scans, and one
  weighted-sum soundness implication. No structural or encoding soundness
  schema is imported into this mode. Ordinary proofs of these generic laws
  remain to be connected.

The `--all` run retains all 1,989 source commands, including their original row
order and duplicates. It does not discard cases using host-side permutation
claims. The source contains 1,318 different bound collections if row order is
ignored; that number is descriptive only. The default smaller sample selects
representatives to measure cost, and makes no whole-source coverage claim.

## Measurements and tests

All 1,989 terminal hubcaps in the local `present7.v` pass both the standard and
independent checkers:

| Generated calls | Exported steps | Certificate bytes | Used theorem slots |
|---:|---:|---:|---:|
| 16,942,690 | 7,848,715 | 83,853,554 | 2,317,106 |

Generation/export took about 5.62 s, peak RSS about 1.17 GiB. Each checker took
about 0.28 s. The report is `build/four-color/hubcap-present7/summary.json`,
including source/input/binary/proof hashes, resources and both checker results.
Large proof/dump artifacts are removed automatically.

Operation-level exclusive generation costs identify about 4.77M calls in ite
handling, 3.59M in weighted-incidence rows, and 1.55M in natural addition.
These costs are not exported costs. A substantial amount of generated work is
pruned; no per-hubcap exported cost is claimed because evaluations are shared.
The current bounded run is practical. A later optimization can specialize the
incidence-row templates if these costs matter relative to U4/U5; do not assume
that this terminal calculation is the main unavoidability cost.

Offline regressions check both checkers, unchanged schema inventories,
negative/noncanonical bounds, the odd doubled budget, repeated positions and
repeated cases. Nine corrupt witnesses are rejected: omitted/duplicated
coverage, invalid weights/indices/list sizes, and bounds permitting a positive
charge. Existing structural, encoding and structural/coloring assembly
regressions pass after the evaluator extension.

```
make -j2 check-four-color-hubcap
python3 prover/four-color/experiment/hubcap-replay.py --all \
  --output build/four-color/NEW-HUBCAP-RUN
```

The driver limits the exporter to 30 seconds, 1.5 GiB address space and 1 GiB
per output file; it checks workspace headroom and deletes its temporary files
on success or failure. No additional download is required for this milestone.

The reference comparison caught the integral off-by-one before implementation.
The reusable evaluator avoided a second proof engine; mutation tests exercise
its rejection path without trusting the extractor. The remaining friction is
mathematical interface design for parts, rotations and reducibility matches,
not terminal arithmetic or a missing compiler feature.
