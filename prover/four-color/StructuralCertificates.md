# Generated structural certificates

The structural experiment now produces a kernel certificate for a concrete
configuration's map, embeddable ring, valid contract and numbered dual graph.
It is **conditional on fixed global schemas**, not yet an ordinary-axiom
reducibility theorem. No per-configuration fact is admitted.

This closes the first structural-generator milestone. The subsequent
[encoding adapter](EncodingCertificates.md) now certifies the coloring code as
well; occurrence/contraction mathematics and unavoidability remain open.

## Construction strategy

The H/Y/R producer proposes concrete dart tables and small witnesses. Rather
than first proving every H/Y/R constructor invariant, the certificate checks
those output tables independently. The hypotheses needed by occurrence and
contraction concern the resulting map, not its construction history. This
avoids making H/Y/R provenance a prerequisite for structural certification.
The same verifier could accept data from another producer.

- [`structure.c`](../../definitions/four-color/structure.c) defines the checker,
  its arithmetic/list scans, map decoder, numbered graph and conclusion. It
  introduces definitions only, under finitary axioms.
- [`structure-input.py`](experiment/structure-input.py) proposes witnesses using
  the existing H/Y/R map producer. Its checks are untrusted preparation.
- [`structure-proof.cpp`](experiment/structure-proof.cpp) evaluates the defined
  checker using kernel equations, then applies one fixed soundness schema.
  `structure-certificate.cpp` is its standalone wrapper. Input data are read **after** all admitted schemas have been declared.
- [`structure-replay.py`](experiment/structure-replay.py) runs both independent
  checkers and removes large generated artifacts by default.

The input grammar has only natural literals, pairs and finite lists. There is
no input form for a theorem, truth assertion or additional assumption.

## Exact consumer statement

For certificate data D, let M be `structureMap(D)`, r its supplied dart ring,
c its selected contract darts, q its dart-to-numbered-vertex table, and G its
supplied numbered graph. `structureConclusion(D)` states the conjunction:

1. M is a valid finite map.
2. `mapEmbeddable(M,r)`.
3. `mapValidContract((M,r),c)`.
4. G's edge set is exactly the image of dart edges under q, with the supplied
   finite numbered vertex set.
5. Mapping r through q gives exactly the supplied ordered vertex ring.
6. Mapping c and its edge mates through q gives exactly the supplied unordered
   contracted graph edges.

Thus a changed graph edge, boundary order or contraction is a checked change
of input, not an unchecked agreement by graph name. The orbit/representative
checks additionally ensure that q enumerates precisely the faces; its full
bijection characterization can be exposed as a later consumer lemma.

The coloring exporter renames these numbered vertices to pairs of Boolean
projection paths. The optional `--with-encoding` phase now certifies that
correspondence for the actual code object, ordered ring and contracts; see
[EncodingCertificates.md](EncodingCertificates.md). The [combined recording](StructuralAssembly.md) now assembles it with the
coloring proof. Sharing host input alone is insufficient.

## Structural checks and witnesses

The record fields are specified by `SC_*` in
[`structure.h`](../../definitions/four-color/structure.h). Table entries and
indices are natural numbers. Maps and lists retain the library's totalizations;
bounds use membership in a natural ordinal, so an invalid table entry cannot
silently pass by being clamped to zero.

**Map and orbits.** Check bounds of E, N and F, `E(E(i))=i`, `E(i)!=i`, and
`N(F(E(i)))=i`. Together with finiteness these give the three permutations.
Each proposed node/face orbit is a nonempty cyclic list, contains i, has distinct
entries and follows the appropriate permutation. Its distinguished head must
be constant along that permutation. This last check is essential: local cycle
validity alone would allow incompatible rotations to falsify orbit counts.
No minimum-head convention is needed by the checker.

**Connectivity and planarity.** Each non-root dart has a parent equal to one of
its E/N/F successors, with strictly smaller natural rank; root zero has rank
zero. This witnesses connectedness. Count node heads, face heads and one dart
per edge pair and check the connected Euler equality. Also check bridgelessness
by excluding E(i) from i's face orbit.

**Ring.** Check the node-cycle order, carrier membership, face simplicity,
quasicubicity off the ring and face sizes 3..6. Simplicity counts **occurrences
in the ring list** in each face, not merely distinct darts in its image; repeating
a whole ring must fail.

**Radius two.** A supplied center lies outside the ring face band. For every
dart outside that band, the witness supplies an intermediate kernel face and
two concrete edge incidences exhibiting the required two adjacency hops. This
checks the reference's radius-two predicate directly.

**Contract.** Check 1..4 selected darts, the exact interleaved endpoint list,
off-ring placement and node-sparseness. Again, count endpoint-list occurrences,
so repeating an entire contract cannot pass. For four edges, a triad witness
supplies a kernel dart and a selected endpoint whose face is nonadjacent to it;
count at least three incidences with the endpoint face band and check the
nonadjacency throughout the triad face.

**Graph correspondence.** Representatives and labels identify the face orbits.
For every ordered pair of numbered vertices, compare the supplied adjacency
with adjacency witnessed by dart edges. Check neighbor bounds, exact ordered
ring labels, and both orientations of each contracted unordered edge.

## Fixed assumptions and proof mechanics

This separate experiment has **56 fixed global schemas**:

- 55 generic natural/list evaluation and finite-fold equations;
- one `structureCheck(D) => structureConclusion(D)` soundness theorem.

All operations have definitions. The small evaluation equations still need
ordinary proofs or replacement by existing library getters; the aggregate
soundness theorem needs finite-map/orbit/counting proofs. These are explicit
mathematical debt, not generated assumptions. The prior coloring experiment's
405 schemas are unchanged; no combined admission count is claimed before the
pipelines are integrated.

The generator proves every concrete check. It uses direct kernel equality,
shared ground evaluations and once-prepared Boolean rewrite laws. Projection
and Boolean machinery are proved by the ordinary prover. A final explicit kernel
step always emits the requested challenge fact, including when theorem reuse
would otherwise leave an intermediate operation last in the stream.

Tables use balanced list concatenations above four entries. Lookup descends via
length comparisons and natural subtraction; the semantic object remains an
ordinary list. `--linear-tables` retains the comparison path. The caches live for
one configuration; the runner starts a new process for the next one.

## Checked measurements

The final same-source comparison, including Boolean preparation and derived
constancy, is:

| Input | Generated calls | Exported steps | Proof bytes |
|---|---:|---:|---:|
| cf001 | 509,678 | 337,023 | 3,516,227 |
| cf004 (four-edge contract) | 722,986 | 484,327 | 5,070,409 |
| cf219, balanced tables | 1,913,139 | 1,287,166 | 14,912,775 |
| cf219, linear tables | 2,284,551 | 1,645,144 | 19,530,611 |

Balanced tables save about **22% of exported steps** and **24% of bytes** on
cf219, versus the same checker with linear tables. Cf219 uses about 385,000
kernel theorem slots, roughly 210 MiB peak child RSS, and under one second of
certificate generation/export on this machine. Timing varies between runs;
see the exact report rather than treating it as a bound.

Reports are `build/four-color/structure-final-{cf001,cf004,cf219,cf219-linear}/summary.json`.
They include the input, binary, proof and admission-inventory hashes, checker
results, phase costs, slots and process measurements. The proof/dump files are
removed after successful checks. This is additional once-per-shape work, not
part of the earlier 27 GB coloring forecast; no full-catalog structural size
estimate has been measured.

## Reproduction and regression coverage

```
make -j2 build/four-color/structure-certificate check-solution \
  build/four-color/independent-check
python3 prover/four-color/experiment/structure-replay.py cf001 \
  --fixture prover/four-color/data/cf001.config \
  --output build/four-color/NEW-STRUCTURE-RUN
python3 prover/four-color/experiment/structure-replay.py cf219 \
  --output build/four-color/NEW-CF219-RUN
make check-four-color-structural-certificates
```

The cf219 command uses the previously downloaded catalog. Offline regressions
use six small source fixtures. Each proof passes `check-solution` and the
separately implemented checker. All six runs have byte-identical admission
inventories. Fifteen mutations bypass host validation and are rejected by
kernel replay, including incorrect permutations/orbits, inconsistent heads,
connectivity, repeated complete rings/contracts, graph mismatch, false radius
and false triad witnesses. A corrupted proof is rejected by both checkers.
The ordinary 57-statement finitary test suite remains separate and passes.

The driver limits each subprocess to 30 seconds, 1.5 GiB address space and
256 MiB per output file. Use `--keep-artifacts` only for a specific inspection;
remove the retained files afterward. Do not run all 633 cases into permanent
proof directories.

The most useful tools here were operation-level cost attribution, the alternate
list representation, concrete counterexample mutations, and the independent
checker. The checker caught an exporter final-step issue; the semantic review
caught the distinction between counting list occurrences and set members.
