# One complete diagram certificate: cf219

For the current admission audit and mathematical implementation order, use
[AdmissionPlan.md](AdmissionPlan.md). In particular, the direct native-filter
pipeline supersedes the prospective target-DAG stages below; the new plan
specifies one finite-set coclosure meaning of `Good` and separates computational
reducibility from the minimal-counterexample occurrence theorem.

The next consumer is **one diagram's reducibility certificate**, joining initial
extension witnesses, Kempe closure, palette normalization and SAT coverage.
It is not the full four-color theorem: occurrence/contraction soundness and
the unavoidability argument remain separate parts of [Plan.md](Plan.md).

Current status: a [combined experimental certificate](DiagramCertificate.md)
now passes both checkers. Concrete interior-edge checks and seed compatibility
are proved, Kempe targets are derived, and semantic exclusions feed LRAT in the
same recording. Generic extension, list, Kempe and observation interfaces remain
admitted. The implementation uses direct exclusion clauses; the packed DAG
bridge and removal of the lex restriction below remain future work. The rest of
this document records the mathematical contracts and earlier interface trials.

## Consumer statement and dependencies

Fix the diagram D, its ordered boundary, contraction data and admissible planar
exterior interpretation. Write `Good_D(s)` for the semantic repairability
predicate on an ordered boundary coloring s. It must support arbitrary admissible
exteriors, rather than just assert that s itself extends to D. Direct extension
implies goodness; the matching-cover theorem supplies its Kempe closure.

The intended interpretation is: every compatible properly colored exterior with
boundary s can be Kempe-recolored so that the resulting boundary extends through
D. The precise exterior/map hypotheses and permissible recolorings must be
written into the general soundness theorem, not checked away by the finite
certificate generator. Palette invariance and the selected matching-cover rule
must refer to this **same predicate**.

The computational consumer is

```
properContracted_D(c)  =>  Good_D(boundary(c)).
```

First establish this for lex-minimal colorings, then remove that restriction
using palette normalization and palette invariance. Fixed graph/exterior
hypotheses can remain in a common guard Γ during experimental assembly; do not
silently remove them when importing clauses into SAT.

The dependency graph is:

```
checked interior witness + compatibility masks -> seed-family goodness
seed-family goodness + palette transport       -> concrete seed goodness
seeds + checked flip/count/cover rules          -> all target words good
target-good facts + table/DAG bridge            -> targetDAG(s) => Good_D(s)
clamp + graph clauses + lex clauses + DAG defs  -> SAT clause certificates
SAT LRAT + targetDAG(s) => Good_D(s)             -> contracted coloring good
palette normalization                          -> remove lex restriction
```

Any missing semantic lemma must leave the consumer unavailable. An admitted
experiment should instead name that lemma among its explicit hypotheses.

## 1. Certify initial positions by their interior witnesses

For a proper interior assignment w, compute the allowed boundary mask

```
M_w[i] = the four colors minus colors of interior neighbors of boundary vertex i.
```

Prove the family statement once:

```
properBoundary(s) && compatible(s, M_w) => extends_D(s, w) => Good_D(s).
```

No boundary coordinate should be fixed unless required by this compatibility
test. The boundary's own edges remain a hypothesis; the masks alone do not
guarantee a proper boundary. A graph with boundary chords must check those too.

cf219 has 22 vertices: 14 boundary and 8 interior. Its 49 edges split into
13 interior, 22 crossing and 14 boundary edges. There are 768 proper labeled
interior assignments. Under all 24 palette permutations they give **32 mask
families**, each with an explicit representative interior assignment. The old
74-family count first anchored boundary vertex zero, which needlessly splits
some seed families for this purpose. The 32 unanchored families cover exactly
the same 15,180 canonical seed boundaries. Of the 11,794 target boundaries,
3,322 are seeds.

For one witness, the proof consists of:

1. Its eight values are colors, and its 13 interior edges are unequal.
2. Each boundary mask excludes every adjacent interior color.
3. Assemble the three edge partitions using a reusable coloring-extension lemma.
4. Apply direct-extension-implies-good, retaining the whole-family result.

Use shared color comparisons, adjacency-row mask computations, and balanced
conjunctions. The data census for these 32 representatives is:

| Repeated obligation | Without sharing | Distinct forms measured |
|---|---:|---:|
| Interior-edge/color checks, retaining edge identity | 416 | 59 |
| Internal nodes of balanced edge-check trees | 384 | 179 |
| Boundary-position/allowed-mask pairs | 448 | 43 |

These are **obligation counts, not kernel steps**. The finite unequal-color
table can share further across edges through a generic edge-check lemma.
Prove graph partition/adjacency facts once per diagram, not once per coloring.

Then obtain only the concrete seed facts actually needed by the Kempe DAG.
Use shared/block list predicates for mask membership and palette transport.
The 32 family proofs do not make these applications free. The current Kempe
export spends about 601k generated calls extracting conditional seeds from one
large seed hypothesis; that code should be replaced with a provider of proved
seed facts, rather than retained and followed by another implication discharge.

### Sending broad seed families to SAT

Let `p[i,c]` mean that boundary vertex i has color c. Under `NOT Good_D(s)` and
proper boundary, the family theorem supplies the clause

```
OR over i and colors c outside M_w[i] of p[i,c].
```

The positive signs are intentional: at least one coordinate must be incompatible
with the interior witness. Generate the palette images of the 32 families,
reusing their mathematical proofs. This is a sound optional SAT interface.
However, the cf219 test below shows it is currently more expensive than keeping
seed handling entirely in the theory prover.

## 2. Normalize colors and prove the lex clauses

Use actual clamped color data, and define the SAT atoms from it. The four one-hot
atoms at a vertex are **definitions**, with exhaustiveness and exclusivity
proved from the clamp. Keep the finite color encoding bridge to the graph
library explicit; a numeral's display name is not a proof of its interpretation.

For colors ordered 0,1,2,3, prepare the uniform first-occurrence lemma

```
lexMin(snoc(l,x)) && x = k => contains(l, k-1)      (k = 1,2,3).
```

For k=2 this is exactly the proposed `1 in image(l)` statement. A prefix scan
gives, at position i, the SAT clause

```
NOT p[i,k] OR p[0,k-1] OR ... OR p[i-1,k-1].
```

Prepare prefix membership recurrences once and share their proof structure.
Do not repeatedly unfold function image or recompute membership in each prefix.
The empty-prefix cases produce the initial exclusions, so there are no additional
ad hoc fixed-color assumptions. Prove prefix preservation of lex minimality.

The current global order is vertex 0, then the boundary in cyclic order, then
the remaining interior vertices. Vertex 0 is interior in cf219. Therefore the
first boundary color **need not be zero** even for a globally lex-minimal
coloring. Preserve the explicit palette transport between this order and the
canonical boundary words used by Kempe replay. In the existing SAT encoding,
11,794 canonical targets expand to 47,176 compatible labeled boundary words.

Finally, justify the lex restriction: every coloring has a lex-minimal palette
image, and both contracted properness and Good are invariant under that same
global permutation. The first-occurrence clauses alone do not prove this
without-loss-of-generality step. The finite regression exhaustively compares
these clauses with all 24 permutations on words of length at most five.

## 3. Translate the border certificate to semantic SAT inputs

Reuse the existing 747-node shared decision DAG for target membership. Its
auxiliary SAT variables should denote the corresponding Boolean expressions
over the **actual color atoms**, not fresh unconstrained predicates.
Prepare the node-clause templates once; instantiate them on each node.
The `target-coverage.py` truth-table/count audit is helpful but cannot discharge
the semantic connection in the kernel.

Two independently meaningful obligations are needed:

- The root denotes membership in the supplied target-word table, including
  palette images and the exact vertex/edge-trace orientation conversion.
- Every word in that table is Good, using the current Kempe output and palette
  invariance. Prefer a balanced table-wide theorem to repeatedly extracting and
  repacking a large conjunction.

Together they prove `targetDAG(s) => Good_D(s)`. Under `NOT Good_D(s)` this
supplies the negative root clause used by the existing SAT instance.

**The DAG bridge is a real cost to measure.** A shared suffix node may be reached
under different prefixes, whereas Good applies to the whole boundary. It is not
sound to attach one unqualified Good fact to that suffix node. Use a generic
table-membership/DAG correctness theorem with the prefix parameter explicit,
then an all-elements-good theorem. Equivalently use verified prefix-aware
recurrences. Do not infer that 747 DAG nodes mean only 747 goodness transports.
The equality between the DAG's accepted set and the supplied table requires
proof, not just a host cardinality comparison.

The fallback is exact word clauses. Each concrete Good fact directly yields
`NOT match(word,s)` under the bad-boundary hypothesis. That interface is simple,
but its measured cf219 SAT certificate is 4.87M steps versus 535k for the DAG.
Measure the DAG bridge against that difference before pursuing intricate sharing.

## 4. One proof stream and the existing LRAT interface

Use `sat/lrat.h`, as `smt/prove-lrat.c` already does for semantic atoms and proved
theory clauses. No new SAT proof engine is needed. Let

```
Δ = Γ && properContracted_D(c) && lexMin(c) && NOT Good_D(boundary(c)).
```

Pass Δ as the replay premise. For every non-global input clause q provide the
kernel absorption equation `Δ = Δ && q`. Truly global clauses may use their
proved truth directly. Specifically:

- Clamp one-hot facts and the correctly defined DAG equivalences are global.
- Edge/contraction and lex clauses follow from Δ.
- The negative root clause follows from Δ and the proved target-good theorem.
- A conditional seed/Kempe fact is never marked globally true by dropping Γ.

`sat_lrat_begin`, `sat_lrat_declare`, `sat_lrat_plan`, `sat_lrat_needed`,
`sat_lrat_add`, and `sat_lrat_replay` already support this arrangement. Planning
can avoid constructing unused clause proofs. Replay returns `false = Δ X Y`;
discharge the bad-boundary assumption, then remove lex as above.

Build all terms in one state and record all derivations in one `.ump`. The
existing standalone Boolean CNF proof and conditional Kempe proof cannot be
concatenated: they use different snapshots and symbol assignments. Share the
builders/interfaces and emit a new checked proof instead. The final challenge
must state the diagram result, not merely unsatisfiability of an unrelated CNF.

## 5. Which generic lemmas to prepare first

Separate the finite certificate infrastructure from the geometric soundness:

1. Color clamp, finite palette permutations, prefix membership and lex rules.
2. Fixed-graph coloring checks, compatibility masks and extension assembly.
3. Color-list/XOR-trace conversion, orientation and palette transport.
4. Actual list flip/count recurrences and the already-derived block recipes.
5. Table-wide goodness, DAG membership and SAT clause transport.
6. Noncrossing-matching coverage, its rotation/reflection/complement symmetries,
   and the general Kempe soundness theorem consuming a coverage certificate.

Items 1–5 let us assemble the computational certificate with a short, explicit
remaining Kempe-soundness hypothesis. That is a useful experimental milestone,
not an ordinary-theory proof. Item 6 discharges that hypothesis. Its canonical
coverage lemma must be separate from its color-dependent flip premises, so we
can exploit the 2,880 canonical matching-cover shapes already measured.

All finite data/list arguments should use finitary axioms. Do not import the
topological model or universes into local color computation. The eventual
occurrence/exterior theorem will supply the appropriate geometric interface.

## Bounded cf219 tests and the next implementation order

The new `experiment/assembly-survey.py` independently reconstructs all 32
interior witnesses, checks every edge/mask constraint, enumerates the represented
proper boundaries, and compares the seed set with the reference zero-step set.
It also produces and checks LRAT for three SAT interfaces, then replays each
Boolean certificate through both Micromath checkers.

| Boolean interface | DAG nodes | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|---:|
| Existing target DAG | 747 | 658,009 | **535,102** | **7,420,440** |
| 768 seed-family clauses + residual target DAG | 2,094 | 1,364,775 | 1,099,885 | 15,378,970 |
| DAG for seeds ∪ targets | 3,554 | 1,636,275 | 1,306,510 | 18,127,289 |

Removing the 3,322 directly extendable targets destroys useful sharing in the
target DAG. Accepting all the additional seeds also enlarges the DAG. Broader
semantic families do not automatically make this Boolean representation cheaper.
Keep the **existing target DAG** in the first integration, but keep the general
families for proving the initial positions. These alternatives change the
accepted good region, not the desired contracted-coloring implication.

The current Kempe certificate contributes a separately measured 2,388,880
exported steps / 35,654,163 bytes. Adding those numbers to the SAT row is only
a component subtotal: it excludes seed verification, lex/graph interpretation,
DAG/goodness transport and generic lemma preparation, and includes conditional
seed handling that the integration should replace. It is not an end-to-end cost.

Concrete milestones, each with its own independent check and cost report:

1. Prove all 32 seed-family statements from explicit interior witnesses and a
   generic extension interface. Export the actual required concrete seed facts.
2. Prove the lex/clamp and fixed-graph clause provider; check the empty-prefix and
   interior-first order cases. Connect it to the LRAT API under Δ.
3. Build and measure the table/DAG-to-Good bridge from the current Kempe facts.
   Audit palette/trace orientation, prefix parameters and shared node lifetimes.
4. Emit one cf219 challenge/proof with all computational stages in one recording.
   List any still-admitted semantic interfaces explicitly; test both checkers.
5. Replace the remaining admissions with library proofs, with preparation and
   per-diagram application costs reported separately.

Commands (fresh output directory; large temporary artifacts are deleted):

```
make -j2 build-axioms sat/build-challenge sat/prove-lrat check-solution \
  proof-slots build/four-color/bulk build/four-color/independent-check
make check-four-color-assembly
ulimit -v 1572864
ulimit -f 524288
timeout 180s python3 prover/four-color/experiment/assembly-survey.py \
  --kernel --output build/four-color/cf219-assembly-repeat
```

Measured report and concrete witness manifest:
`build/four-color/cf219-assembly/{summary.json,seed-witnesses.json}`.
No new axioms or kernel assumptions were introduced by this survey. The semantic
claims remain the explicit proof tasks above, not consequences of the host audit.
