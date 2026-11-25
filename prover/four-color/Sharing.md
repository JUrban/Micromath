# Sharing the computational mathematics

Status, 2026-11-19: **untrusted set-level prototype implemented and differentially
checked**. This is an investigation of the mathematical obligations and their
sharing, not kernel-operation optimization or a completed reducibility proof.
No new axioms were added. The public finite four-color challenge is unchanged.

## Replace state-by-state witnesses with set-level pruning

Use the reference's edge traces and chromograms (see the pinned local
`cfcolor.v`, `chromogram.v`, `kempe.v`, and `cfcontract.v`). A trace is a word
in the three nonzero elements of the four-element XOR group. Its XOR sum is
zero. Face-color translations disappear in this representation; the remaining
palette action permutes the three edge colors.

A chromogram is a balanced word of four symbols: skip, open a chord, close with
the same edge color, close with the other edge color. The open chords are a
stack. Balanced words encode noncrossing chords structurally. There is no need
to prove, separately for each partition matrix, transitivity, noncrossing, and
coverage by a large list of masks.

Let:

- `E` be the traces extending to the configuration interior;
- `C` be the traces extending to the chosen contraction;
- `U` be all valid boundary traces;
- `B` be an overapproximation of possible traces on a hypothetical bad exterior;
- `Matches(w)` be every trace compatible with chromogram `w`.

Start with `B = U \ E`. Define

```
Allowed(B) = { balanced w | Matches(w) is a subset of B }
Supported(B) = union { Matches(w) | w in Allowed(B) }
Next(B) = Supported(B)
          intersect swap12(Supported(B))
          intersect swap13(Supported(B))
```

The one reusable mathematical pruning lemma is:

> If a palette-invariant Kempe-closed set K is contained in B, then K is
> contained in Next(B).

Indeed, Kempe closure supplies a whole matching class inside K for every trace
of K. This class is allowed by B, so the trace lies in Supported(B). Palette
invariance supplies the other two inclusions. Three palette cases suffice
because each matching class, hence Supported(B), is invariant under swapping
edge colors 2 and 3.

Iterate only until `C intersect B = empty`. A complete fixed point is unnecessary.
This is the computational obstruction needed by the generic reducibility
argument; validity of the contraction, the graph-theoretic Kempe lemma, and the
rest of the four-color proof remain separate obligations.

For example, cf001 stops with one surviving boundary state, because that state
is absent from C. cf006 stops with 66 survivors; cf328 with 571. Computing their
full fixed points would give 0, 0, and 570, respectively. Those extra removals
are not needed by the consumer.

## Two recurrences replace the individual coverage proofs

Store trace sets as ternary trees and chromogram sets as quaternary trees.
Identical subtrees are hash-consed, and every operation is memoized by its exact
inputs. The implementation compares actual keys; hashes are not evidence of
identity.

`Allowed(B,s)` carries the bit stack of currently open chord colors:

- **skip:** recurse into B's color-1 child with the same stack;
- **open:** intersect the recursive results from the color-2 child with a 0
  pushed and the color-3 child with a 1 pushed;
- **same close / opposite close:** select the appropriate color child using
  the stack's top bit, then pop;
- at the end, accept only the true leaf and empty stack.

The intersection in the open case expresses **all compatible colorings**, not
one convenient coloring. Balanced-word validity is part of the result's domain;
invalid words are not admitted by vacuous universal quantification.

`Expand(W,s)` is the converse union-of-matches computation. Color 1 uses the
skip branch. Each of colors 2 and 3 combines the open branch and its compatible
close branch. Its terminal rule likewise checks the empty stack.

The mathematical proof is a fixed collection of recursive characterization
lemmas. Each computed subtree result can then be checked once and reused for
all contexts, boundary states, configurations and later rounds that reference
it. This is much stronger sharing than caching applications of a theorem to
one coloring.

## Other reductions tested

1. **Palette symmetry with the stack.** Swapping edge colors 2/3 and complementing
   every stack bit preserves Allowed, and transports Expand by the same color
   swap. Canonicalize these requests and reuse their results.
2. **Keep rotations as offsets.** The H/Y construction modifies only one or two
   neighboring trace positions. Perform those updates in a fixed physical
   variable order and adjust the distinguished offset for a rotation. Handle
   the wraparound pair explicitly. Normalize orientation only at the end of
   the construction, rather than rebuilding a rotated table after every R.
   The contraction's U/K/A operations use the same interface.
3. **Intersect all palette cases together.** A three-way intersection avoids
   materializing the intermediate binary intersection tree.
4. **Stop at the actual target.** Check contraction disjointness rather than
   demanding that every nonextendable state disappear or that B reach a fixed
   point.
5. **Use the generic descent lemma.** `Next(B) subset B` follows from the
   recurrences. It should be proved once, not recomputed as another table
   difference in every round. `--audit` retains that redundant runtime check
   for testing the implementation.

A dual recurrence building chromograms that meet the known-good set was also
implemented and compared. It increased distinct operations on the measured
batch, so it is retained only as `--blocked` for comparison, not the default.

## Measured obligations, not kernel steps

`bulk.c` counts distinct **nontrivial recursive operation instances**. Cache
hits and simple identities/empty cases are reported separately. Node creation
is also counted separately. These counts exclude the future cost of generic
library proofs and are not certificate-size measurements. In particular,
identity applications and data definitions will not necessarily be free in a
kernel certificate.

The shared batch cf001, cf002, cf006, cf328 gives:

| Variation | Distinct operation instances | Data nodes |
|---|---:|---:|
| Selected implementation | 107,542 | 55,230 |
| Without palette/stack symmetry | 127,108 | 59,897 |
| Materialize every rotation | 119,978 | 68,397 |
| Continue to a full fixed point | 108,980 | 55,697 |
| Binary intersection of palette cases | 111,975 | 56,805 |
| Dual known-good recurrence | 121,974 | 65,334 |
| Recheck descent each round | 117,313 | 55,230 |

These are complete computational obstructions for those four configurations,
including the initial and contraction tables, rather than first-elimination
samples. Fresh runs cost 1,768 instances for cf001, 4,555 for cf002, and 28,047
for cf006; the batch reuses earlier preparation. The batch takes about 0.02 CPU
seconds here, but runtime is not the intended proof-cost measure.

Larger examples remain substantial: cf110 (ring 14) takes 6,807,226 instances
and cf630 takes 5,015,445. Both reach an empty intersection with their contraction
tables. The survey completed all 23 chosen configurations. Initial and
contraction tables for **all 633** configurations were constructed in bounded
batches, costing 21,929,542 distinct instances summed over those batches; their
initial cardinalities agree with the earlier independent explicit-state census.

Extrapolating the complete-configuration samples by ring gives roughly
**0.68–1.39 billion nontrivial operation instances**, with a central scenario
of 1.04 billion, before credit for cross-configuration sharing. This is not a
statistical interval or an upper bound: the samples are first/middle/last
configurations, and large unseen configurations may differ. It is also not
comparable one-for-one with the earlier *kernel-step* extrapolation.

The prototype removes the billions of individual partition obligations and
reduces the mathematical library to a small compositional checker. It does
**not** yet justify claiming that the final certificate will be small. We must
measure the actually required shared computation graph and its certificate
before committing to the full run.

## Exact consumer contracts for the later proof implementation

Keep definitions and proofs separate, and use finitary axioms for this core.
The required reusable facts are:

1. Meaning, shape and membership laws for the two finite-tree constructors,
   including empty and terminal cases. Supply compositional union/intersection/
   difference/renaming laws, not individual membership expansions.
2. Correctness of H/Y/R coloring transformations and of the U/K/A contracted
   program transformations. Offset/local-update laws should be established
   once. Contract sparseness and the four-edge triad condition are **not**
   discharged by the present program converter.
3. Characterizations of Allowed and Expand, including stack, width, balance and
   palette symmetry. The terminal cases and nonempty matching-class condition
   must be explicit.
4. The palette-invariant Kempe-closed pruning lemma and descent, once for any B.
5. The generic assembly: initial table, contraction table, a sequence of pruning
   equalities, and final empty intersection imply the computational reducibility
   condition. This theorem must still depend on the graph-theoretic soundness
   hypotheses until those have their own library proofs.

A computation certificate should cite equations of the form
`operation(input trees, stack/index) = result tree`. Store one result per exact
operation key, and compose the iteration by the pruning lemma. It must not emit
one theorem per state, one theorem per partition, or a fresh Boolean coverage
proof for every mask family.

The next measurement should distinguish reachable operation results from
exploratory or unused computations, and measure sharing across configurations
without keeping unbounded theorem histories. Larger-scale output should be
streamed or checkpointed with explicit lifetimes. The current full-catalog
initial survey splits batches when it reaches its resource budget; those
boundaries deliberately give up some sharing. Do not interpret the sum as the
number of globally distinct operations.

## Sharing between configurations and a hard example

The memo and term tables persist across input lines in one `bulk` process.
This shares exact subtrees and exact operation/input/stack queries, including
queries from different configurations. It does not identify arbitrary isomorphic
graph patches or prove inclusion between different sets merely because their
shapes resemble one another. Batch boundaries reset this sharing.

Fresh-versus-shared measurements (same programs, options, and stopping rule):

| Configurations | Sum of separate runs | One shared run | Saving |
| --- | ---: | ---: | ---: |
| cf001, cf002, cf006, cf328 | 116,229 | 107,542 | 7.47% |
| cf023, cf385, cf632 (ring 13) | 4,550,944 | 4,453,638 | 2.14% |

These are distinct nontrivial operation instances, not kernel steps. The compact
raw report is `build/four-color/cross-sharing.json`. Generic operation theorems
would additionally be shared across every configuration, independently of these
exact-input cache hits.

[cf110 (SVG)](figures/cf110.svg), [PDF](figures/cf110.pdf), and
[graph data](figures/cf110.json) show a concrete expensive case. This is the
triangulated disk dual to the reference cubic map, with its 14-vertex boundary
included: 23 vertices and 52 edges. The red edge is the prescribed contraction.
The unspecified exterior attaches outside the blue boundary. The drawing is
not a counterexample to four-colorability.

There are 199,291 proper boundary colorings modulo palette permutation, of which
18,435 extend to the interior. Starting with the other 180,856, the current
computation takes 13 pruning rounds and stops with 1,476 survivors, none among
the 14,664 contraction-extendable colorings. It uses 6,807,226 distinct operations:

| Operation | New instances |
| --- | ---: |
| Binary intersection | 2,567,107 |
| Union | 1,637,815 |
| Allowed recurrence | 962,065 |
| Palette permutation | 882,187 |
| Expand recurrence | 403,897 |
| Three-way intersection | 350,720 |
| Other | 3,435 |

The expensive obligation is not finding one interior coloring. To discard a
boundary state, one must exclude every compatible noncrossing exterior Kempe
pattern for an appropriate color pair: each pattern must have some switching
choice already known to escape the bad set. Seven independent paired components
have 128 switching choices, and there are 429 noncrossing perfect matchings of
14 positions before compatibility restrictions. These illustrate the branching;
they are not factors to multiply by the measured operation count. The shared
recurrences avoid enumerating their Cartesian product explicitly. Surviving-set
changes across rounds still produce many distinct intersection inputs.

A host-level graph automorphism enumeration (preserving the boundary set, even
without preserving the red edge) found only the identity for cf110. Geometric
symmetry cannot simplify this case. Palette symmetry is already used; it is
separate from graph symmetry. The drawing's map, ring order, edges and contract
were compared with the C pilot constructor (using a temporary copy with ring
storage enlarged to 14). Its straight-line layout checks nonintersection,
distinct vertices and vertex/edge incidence. These are host checks, not proofs
of reducibility in Micromath.

### Full catalog symmetry census (2026-11-25)

`experiment/graph-symmetries.py` now enumerates full vertex permutations for all
633 graphs, preserving adjacency and the boundary set. It separately filters
by the unordered contraction-edge set. This is host analysis, not a kernel
certificate. Run:

```sh
python3 prover/four-color/experiment/graph-symmetries.py --verify \
  --output build/four-color/graph-symmetries.json
```

NetworkX 3.7 VF2 and VF2++ independently produced identical permutation sets
in 1.17 seconds for the whole catalog. Known wheel and interior-twin fixtures
test both nontrivial symmetry and multiple extensions of a boundary action.
Every catalog automorphism acts dihedrally on the boundary, and none fixes the
whole boundary pointwise except the identity. Counts below include identity:

| Automorphism group size | Graph, boundary preserved | Also contract preserved |
|---|---:|---:|
| 1 | 565 | 613 |
| 2 | 64 | 19 |
| 4 | 4 | 1 |

Among 175 boundary-size-12 graphs, 15 have nonidentity graph symmetries and four
have contract-preserving ones. Among 194 boundary-size-13 graphs, these counts
are five and two (cf104 and cf169). Among 137 boundary-size-14 graphs, they are
five and zero. The five are cf303, cf304, cf562, cf597, cf620, each with group
size two before marking the contract. cf110, cf219 and cf238 are asymmetric
even without the contract restriction. All 50 graphs with 24–26 total vertices
are asymmetric; there are no contract-preserving nonidentity symmetries among
any of the 152 graphs with at least 23 vertices.

Thus actual graph symmetry offers a narrow opportunity, not a broad reduction
for the costly large-boundary cases. A symmetry that moves the contraction can
still potentially share facts about filling the original graph; reusing the
whole contracted-diagram certificate would require transporting its contract.
These counts do not measure proof savings. Palette renaming is separate and is
already normalized. The report retains every full vertex permutation.

Useful next experiments inspired by SAT search are:

- Start from contraction states and extract a dependency DAG of just the
  eliminations needed to exclude them. Other states may still be necessary as
  intermediate witnesses; restricting the bad set to contraction states would
  be unsound.
- Learn failures for whole partial patterns or boundary prefixes, rather than
  merely caching fully specified operation inputs. Reuse across smaller bad
  sets can follow from monotonicity, but must carry a proved inclusion; different
  inputs cannot share a result unchecked.
- Choose witness/branch order to expose empty intersections early, and compare
  boundary origins/orientations to improve subtree sharing. Arbitrarily
  permuting boundary positions loses the simple noncrossing stack structure.
- Quotient by actual configuration automorphisms where present. Color symmetry
  and independent-component factorization already belong to the current model.

SAT can potentially select a small acyclic witness DAG or derive useful prefix
conflicts. Merely solving the graph's four-colorability does not discharge the
universal exterior obligation. It is premature to claim a SAT encoding is faster
without measuring both search and the certificate that Micromath must check.

## Reproduction and validation

```
make -j2 check-four-color-bulk
python3 prover/four-color/experiment/bulk-survey.py build/four-color/reference/configurations.v
```

The survey needs the already downloaded, pinned reference catalog; it downloads
nothing. `bulk-input.py` translates its contraction annotations. The C executable
accepts `name PROGRAM | CONTRACT_PROGRAM` lines and has an explicit resource
budget. Comparisons use `--plain`, `--rotate`, `--binary`, `--blocked`, `--finish`
and `--audit`; `--help` describes the interface.

`tests/test-four-color-bulk.py` compares complete trace sets against independent
exhaustive chromogram enumeration on small programs, tests every comparison
backend, and checks batch-order independence. On the four original pilot
examples it also compares the exact contraction sets and full surviving sets
against the independent graph/partition pilot. These tests include wraparound
and contracted-program behavior. They are host-level differential tests, not
Micromath kernel proofs.

Only small CSV/JSON reports remain under `build/four-color`; tests delete their
explicit trace dumps. Standard axioms, kernel, implementations/ and
Mathematics.md were not modified.

## SAT integration trial

The candidate-family SAT experiment is implemented; see [LazySAT.md](LazySAT.md).
Its clauses are dual-Horn, so the final propositional problem needs propagation,
not conflict search. The unresolved cost is their matching-coverage justification.

The subsequent [symbolic vertex-color SAT trials](SymbolicSAT.md) avoid boundary
state enumeration and show effective family projection and matching coverage.
Their full later-round / contraction integration remains open.
