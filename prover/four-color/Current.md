# Four-color continuation

## Status (2026-12-01)

**M1–M7 are complete.** The whole degree-5 presentation, bounded reference
subtrees, source bounds, uniform degree exclusion and scoped fixtures passed
both C checkers with zero fixed M7 imports in the signed native profile.
The mathematical claims retain the configuration exclusions and the forcing
hypotheses appropriate to their scopes. See [the M7 verification record](M7-Current.md)
and [the R0–R17 contracts](M7-Sol.md).
The native mirror retains the edge and
carrier, conjugates the inverse node by the edge, and inverts the face.
Double reflection restores the constructed record of the original fields.
Components, Euler planarity, eligibility, clamped colorings and minimality
transport through reflection. Ring reversal preserves the node cycle,
uniqueness, face simplicity, arities, face band and kernel. Cyclic
rotation preserves the perimeter predicates and commutes with color trace.

Relabeling transports raw validity, permutation values, orbit and component
families, Euler planarity, colorability, eligibility and minimality. The
coloring proof uses a finite clamped replacement of an arbitrary coloring
object. The normalized-map wrapper retains the carrier bijection premise.
See [the relabeling contracts](M4-Sol.md#m43--relabeling).

Both dense and indexed `structure-soundness` and `encoding-soundness`, and the
reflection family's `checker-soundness`, use ordinary finitary proofs. The
reflection theorem transports the actual occurrence with the same witness.
The two native reflection fixtures use zero reflection admissions.

[EncodingSemantics.md](EncodingSemantics.md#completed-consumer-interface)
records the final argument: six disjoint oriented edge sets, exact cardinality,
neighbor exhaustion, and transport to decoded graph/ring/contract equations.
The semantic neighbor condition is derived independently for each native format.
Definitions live in `definitions/four-color/encoding.c`; proofs are in
`encoding-exhaustion.inc`, `encoding-final.inc`, and `encoding-soundness.inc`.

## Next consumer

The [M8 continuation](M8-Current.md) tracks the clean-base production exporter
and bounded release tests. The [M8 obligation DAG](m8-plan.json) links the
mathematics and integration gates. Both C checkers have accepted the finitary
positive-charge theorem, conditional assembly, live guarded source, and degree-5
exclusion. The [runbook](ServerRun.md) covers the full server replay, prepared
input reuse, and finitary checkpoint recovery.

**M5.1 is checked.** `map-counterexample-exists-minimal` gives a minimal
map from an eligible noncolorable input. The native final assembler uses
the proved `minimal-counterexample-reduction` while recording the proof.
Its conditional fixtures pass with one fewer assumption.

**M5.2 is checked.** `map-restriction-component-smaller` gives a strictly
smaller eligible map for a proper component. `map-colorable-components`
assembles the component colorings. `map-minimal-connected` gives a nonempty
carrier and connectedness from the original minimal-counterexample predicate.

**M5.3 is checked.** `map-suppress-two-eligible` and
`map-suppress-two-colorable` verify the two-WalkupE valence-two reduction.
`map-minimal-cubic` gives size three, the third-step identity, and the three
pairwise distinct darts at every carrier dart of a minimal counterexample.

**M5.5a is checked.** `map-trace-family-member` and
`map-incoming-trace-family-member` give coloring witnesses for the two
trace conventions. One left rotation takes the incoming family to the
forward family by `map-incoming-trace-family-forward`.

**M5.6.1 is checked.** `map-trace-family-palette` proves that relabeling
the witnessing coloring transports its trace by the affine palette action.

**M5.6.2 is checked.** `trace-matching-rotate` transports one matching
and every compatible mask. `map-incoming-trace-family-reroot-switch`
recovers the original switch witness after any natural number of turns.
[M5.6.2](M5-Sol.md#m562--rotation-covariance-and-active-port-transport)

**M5.7.1 is checked.** `map-perimeter-reduce-trace` extracts the shared
dart, index, tail and coloring witness. `map-perimeter-trace-shapes`
identifies the duplicate and merge branches, including nonzero entries
and distinctness in the merge branch.

**M5.8 is checked.** `trace-matching-duplicate` constructs the matching
before the mask. Its two leading bits agree when the repeated difference
is active. `map-perimeter-fixed-switch` lifts the selected smaller coloring
with the prescribed common difference.

**M5.9 and M5.10 are checked.** `trace-matching-merge` uses the uniform
selection lift from the smoothed matching. `map-perimeter-external-switch`
uses the distinct new differences to lift each selected smaller coloring.
`map-perimeter-switch-step` uses the saved rotation to transport both cases.

**M5.11a is checked.** `map-perimeter-kempe-closed` proves closure of the
public forward trace family for a valid planar plain quasicubic perimeter.
`map-perimeter-good-trace-hit` supplies an actual extension trace in that
family from semantic diagram goodness, a member, and equal lengths.

**M5.4.1 disk reachability is checked.** `map-disk-seed` inserts the
inverse-node images of boundary darts and `map-disk-step` extends a
witness by one admissible link. `map-disk-node-closed` proves that the
region contains the ring and is closed under both node directions.

**M5.4.1 face segments are checked.** `map-disk-contour-values` gives
the two branches of the contour step on the ambient carrier.
`map-disk-contour-segment` stays in one face, with only its terminal
dart on the ring. It uses `orbit-simple-path-in-orbit` and the proved
face uniqueness of a simple rlink ring.

**M5.4.1 closed contour is checked.** `map-disk-contour-ring-cover`
proves that every boundary dart is in the contour orbit. The cyclic
successor permutes the ring and has exactly one orbit.
`map-disk-contour-cycle` produces the full simple clink path from the
seed to its closing boundary dart.

**M5.4.1 contour departure is checked.** The contour meets a destination
face only within the selected segment. A disk node path outside the
contour has a simple exterior clink witness with a first dart whose
node image lies on the contour. A face disjoint from the boundary and
meeting the disk lies entirely in the edge interior.

**M5.4.1 edge closure is checked.** The exterior return supplies a
simple path that can be joined to the contour. Their disjoint ranges and
the position of the inverse-node dart give an ordered Möbius path.
`map-disk-edge-closed` applies `map-planar-jordan` to exclude this case.

**M5.4.1 canonical patch and dart count are checked.** The disk and
remainder use disjoint permutation blocks, with face constructed as
inverse node after inverse edge. Disk face steps stay within their
ambient face, giving a face-simple disk edge cycle. The remainder
node follows the reversed list. `map-snip-patch-valid` puts these maps
and their identity injections into M4's patch relation.
`patch-dart-count` counts ambient darts and the extra copy of the seam.

**M5.4.1 exact face orbits are checked.** When inverse edge lands on
the seam, the remainder face step skips the interior face segment and
lands at the next boundary dart. The general first-return proof recovers
exactly the retained part of an orbit. On the disk side, an ambient
face path reaches its unique seam dart before any boundary step changes.
Each side therefore has face orbit equal to the ambient face intersected
with its own carrier.

**M5.4.1 cut planarity is checked.** The two cut face families count
the ambient family plus the shared seam faces. Edge and node counts
each add one seam orbit. A nonempty ring gives one disk component, and
ambient connectedness gives one remainder component. The two Euler
inequalities and the equality of their sums give planarity on both sides.
Plainness of the remainder is also checked.

**M5.4.1 reverse cut and cotrace are checked.** A proper simple ring
has the complementary disk node region after reversal. The opposite
remainder extends the disk by the opposite seam. Its representative
takes each extra dart to the original boundary successor of its edge
partner. The exact face geometry transfers colorings in both directions.
After one right rotation of the opposite perimeter, the boundary
color words and forward traces agree.

**M5.4.1 trace-family closure is checked.** The cotrace equality gives
equality of the trace families. The remainder node orbit off the
seam is the unchanged ambient orbit, which gives quasicubicity for a
minimal counterexample. Both canonical cut families are Kempe-closed:
the remainder uses M5.11a directly and the disk uses the right-rotated
opposite remainder.

**M5.4.1 converse sew and patch plainness are checked.** The tagged
disk and remainder injections have exact carrier partitions.
The conjugated permutation blocks preserve the required edge and node
fields, and the mapped perimeter words are exact reversals.
`map-sew-patch-valid` constructs the M4 patch. `patch-plain` transfers
plainness from the remainder and from disk darts off the seam.

**M5.4.1 replacement-sew geometry is checked.** The exact remainder
face correspondence saturates each remainder face by the disk faces
attached at its seam darts. Off-seam disk faces transport unchanged.
The face count, edge and node counts, and the dart count give planarity
for connected planar sides with a nonempty seam. Bridgelessness transfers
to the sides. Its converse uses a chordless disk boundary.
`patch-precubic` combines disk precubicity and remainder quasicubicity.
The canonical disk inherits its node degrees and the ambient plain edge
law off the seam. `map-connected-from-singleton` converts the component
equation of either cut side to connectedness.

**M5.4.2 replacement fields and four-port matchings are checked.**
The five constructed maps have valid edge and node permutations on
their explicit carriers and all ten specified words are node perimeters.
`replacement-matching-four-ports` gives
the two possible noncrossing matchings on four active ports.

**M5.4.2 face tables and components are checked.** Each face list
equals the corresponding map's face graph and its dart count is exact.
Each map is plain and has a single component.
All five orbit counts, bridgelessness and Euler planarity are checked.
All ten oriented perimeters have cubic node orbits off their seam.

**M5.4.3 cut sizes are checked.** Reversal preserves the face band and
swaps strict exterior and interior faces. A nontrivial ring in an
eligible connected map is proper. The canonical remainder has `n+o`
faces and its dart count satisfies `D+6=4n+6o`, with `n` the ring length
and `o` the strict exterior face count. Membership of `m` in `o` implies
`4n+6m ≤ D` by `map-snip-remainder-lower-bound`.
`map-snip-reverse-nontrivial` preserves both thresholds under reversal.
`patch-replacement-smaller` transfers the strict remainder comparison to
the ambient maps of two valid patches with the same disk size and seam length.

**M5.4.3 smaller sewn colorability is checked.**
`map-snip-replacement-colorable` applies minimality to the actual sewn
map. The cut disk's boundary chordlessness and the replacement's
geometric properties are explicit premises.

**M5.4.2 replacement trace constraints are checked.** Concrete trace
entries come from the color-word difference law and actual clamped
map colorings. The four-port map forces two equal adjacent pairs
in each orientation. The five small replacements force one equal
adjacent pair each. The wheel forces three equal cyclically consecutive
entries by the proper coloring of an outer pentagon with a common
neighbor.

**M5.4.2 short trace shapes are checked.** The zero XOR and nonzero
support facts give the exact equality partitions for lengths two
through five.

**Birkhoff exclusions at lengths two and three are checked.**
The canonical cut disks are chordless because distinct members of a
two- or three-dart cycle are consecutive. The actual sewn replacements
give one trace on each cut disk. Palette closure gives a reversed pair
of actual members, and `map-snip-opposite-trace-glue` rotates the
opposite remainder trace into the patch convention and colors the ambient
map. The fresh exclusion proofs exercise both small replacement-basis
builders and both short chordlessness builders.

**M5.4.2 finite compatibility is checked for all four lengths.**
The four-port proof uses Kempe's actual matching for the constant
trace and the two concrete replacement trace constraints. The five-port
proof compares the singleton supports after reversing one family. The
local moves come from four-active switches. Five replacement clauses
give minimum support size and the wheel gives an adjacent edge.

**M5.4.3 is checked.** `map-snip-birkhoff-four` excludes a nontrivial
simple four-ring. `map-snip-birkhoff-five` excludes a simple five-ring
with at least two strict faces on each side. A chord gives two shorter
simple rings. Their actual node regions partition the parent region,
and their face bands lie in the parent band. At least one child has
a strict face on both sides, so the smaller Birkhoff exclusion applies.

**M5.4.4 double-dart injectivity is checked.** Equal face and edge-mate
face classes identify a dart in a minimal map. Otherwise the simple
two-ring `[x,Ey]` has strict witnesses `Nx` and `N(Ex)` on its two
sides, contradicting the length-two exclusion.

**M5.4.4 spoke geometry is checked.** The spoke word lists the inverse
node image of the center face, has the same length as that face, and
is a simple rlink ring. The strict interior is exactly the center face.
An ambient chord would make a simple three-ring with strict witnesses
on both sides, so every adjacency within the spoke ring is consecutive.

**The minimal face arity and common-neighbor bounds are checked.**
Short rims either have a strict exterior and contradict Birkhoff, or
give a coloring by covering the center and rim with independent
families of face classes. Adjacent faces have exactly two common
neighbor classes. For nonadjacent faces, any two distinct common
neighbor classes must be adjacent by the four-cycle chord theorem.
Three would make a triangle in a spoke ring of length at least five.

**Kernel face transport and the local cubic step are checked.** Each
source kernel face maps onto its ambient face. Preserved arity gives
injectivity on each source face. At a kernel node of degree three, if
all three darts are in the kernel and the next two satisfy the edge
equation, the third satisfies it as well.

**Central cover and walks are checked.** A dart whose edge mate is
in the kernel starts a path to any kernel face. The path has a
nonempty tail of kernel darts that satisfy the edge equation.

**Simple central loops are checked.** The actual central walk shortens
to a face-simple tail with the same endpoint and a smaller or equal
range. Its closing link gives a simple rlink ring with all tail darts
central and in the kernel.

**M5.5b.1 is checked.** The first- and second-successor splices give
strictly smaller exceptional disks. Strong induction on the disk
cardinality excludes rooted exceptional loops and proves the actual
edge equation on every source edge with both darts in the kernel.

**M5.5b.2 is checked.** The five-entry radius path,
source perimeter chordlessness, and actual incidence bounds are checked.
For a nonempty perimeter, the edge-image ring's strict face interior
is the kernel. Each boundary face has exactly two darts with mates in
the perimeter band and between one and four with mates in the kernel.
An ambient face dart lifts into the chosen original kernel face.
Source rlinks between kernel darts preserve their edge and face data
in the ambient map. The mapped kernel word is an actual ambient path
with live entries. At a repeated ambient face label, path pruning gives
a strictly shorter path with the same endpoint or a strictly shorter
defective hom ring. A defective hom ring has a proper ambient image.
Birkhoff and exact reversal orient a defective short ring so its strict
interior is empty or it is a pentagon enclosing exactly one face orbit.

For an empty interior, the rim entry in the third face of the terminal
image gives a closing link or a shorter defective ring with empty
interior. The enclosed face of the pentagon has the ambient rim as its
spoke ring. Its source spoke lifts either close the link or contradict
the source incidence bound of four. Short-path induction gives fullness
and then injectivity on the kernel. The four-branch extension is injective
off the original perimeter and preserves node steps there and edge
steps with both ends there.

**M5.5b.3 is checked.** The source disk uses the ordinary
cut at the ordered edge image of the perimeter, or the whole source map
for an empty perimeter. For the image of the disk and its mapped seam,
node closes the whole image and edge closes its strict interior. The
remainder then restricts ambient edge, inherits ambient node off the
seam, and uses the inverse cyclic successor on the seam.
`embedding-occurs-actual-patch` proves `patchValid` for that record,
using the actual extension graph and identity remainder injection.

**M5.5b.4 remainder geometry is checked.** A nonempty
seam lies in one remainder component. The complement of that component
is closed under ambient edge and node, so it is empty by minimal-map
connectedness. Apply the patch Euler counts and inequalities to the two
connected sides. An empty seam instead makes the entire nonempty disk
image closed, so it exhausts the ambient darts and the remainder is
empty. Away from the seam, the remainder node orbits agree with the
ambient ones. It is planar and plain, with its unique node perimeter,
cubicity off it, and the source boundary length.

**M5.11b.1 is checked.** The
reference cotrace is the forward family on the right-rotated remainder
perimeter. For the decoded diagram's forward orientation, use the mirror
remainder and its mirror perimeter. Both families are Kempe-closed at the
source perimeter length. At the level of words, source disk colors are the one-step
right rotation of source perimeter colors. The mirror remainder takes
the reverse of the right-rotated remainder color word. Their trace laws
give the explicit seam transformation and its inverse.

**M5.11b.2 is checked.** The exact image of the reference cotrace gives
the decoded exterior. A proper decoded graph coloring pulls back to a
source coloring with the same forward trace. The checked structural
and encoding equations produce this labeling for the native data.
`encoding-occurs-good-contradiction` uses an initial trace in the decoded
exterior, semantic goodness, and an occurrence in a minimal map to
construct compatible patch colorings and contradict minimality.

## Checked checkpoint and reproduction

M5 milestone checkpoint
`build/proof-dev/m511-encoding-verify/encoding-occurs-good-contradiction-theory.umd`.
Report `build/proof-dev/m511-encoding-verify/report.json`.
Use `proof-dev.py latest four-color-finitary` if retention moved the checkpoint.

```sh
python3 tools/proof-dev.py four-color-finitary \
  encoding-occurs-good-contradiction \
  --fragment finitary --mode verify --profile
```

Both C checkers accepted these theorems in continuation, fresh finitary
construction and saved-result reuse. See [the history](ContinuationHistory.md)
for measurements.

## M6 continuation

M6.1.1 records the exact native inputs and eight live default-path schema
shapes. Both C checkers accepted the `cf001` shared baseline and the dense
`cf004` baseline with reflection. Their reports are in
`build/four-color/m6-cf001-shared-baseline` and
`build/four-color/m6-cf004-reflected-dense-baseline2`.

The final occurrence builder uses checked `configuration-exclusion-witness`,
joint source/exterior coloring, code validity and palette normalization.
These interfaces are closed by the M6.6–M6.8 results below. See
[the contracts](M6-Sol.md#m612--write-the-complete-conditional-integration-argument).

**M6.2.1–2 are checked.** `mapContractEdge` gives raw validity, the
two-dart carrier and count equations, planarity, inherited edge values,
and restricted node and edge orbits. It preserves plainness and precubicity.
On survivors, `map-contract-edge-face-relation` gives the exact old
face relation enlarged by the union of the two incident old faces.

**M6.2.3 is checked under its endpoint-support premise.**
`map-contract-lift-coloring` preserves face invariance and the exact
monochromatic-edge iff. Its representative lies in the surviving part of
the joined old class. Both contracted darts receive zero if that class has
no surviving dart.

**M6.3.1 is checked.** The interleaved endpoint word preserves multiplicity.
Its range is edge-invariant under the original typed and plain hypotheses.
The sparse-word index law identifies bounded positions from their node orbits.
`mapContractRing` and `mapNoContractRing` use the proper-ring and selected-tail
semantics.

**M6.3.2 is checked.** `embedding-occurs-contract-basic` proves the ambient
typing, size, sparsity and off-empty-ring fields, the mapped endpoint-word
equation, and the source endpoint inclusion in the disk carrier.

**M6.3.3 is checked.** The empty-side chord construction and natural
induction prove nonempty interiors. The rerooted reverse keeps the head
exemption and transfers nonemptiness to the exterior.

**M6.4.1–3 are checked.** A tail-position injection supplies the length
bound and covers every selected edge in the tight case. The exceptional
ring's band is the band of an actual center's spoke ring. The incidence
injection through the triad spoke ring proves `map-valid-contract-no-ring`.

**M6.4.4 is checked.** `embedding-occurs-ambient-valid-contract` supplies
the complete ambient contract, including the image of the source triad's
actual kernel dart and its count and negative adjacency fields. Both C
checkers accepted [the triad and full validity](../../build/proof-dev/m6-verify-embedding-occurs-contract-triad/report.json)
in continuation, fresh finitary construction, and reuse.

**M6.5.1–2 are checked.** A contraction preserves eligibility and strictly
decreases the carrier. Filtering the tail preserves exact support on
surviving edges. A hypothetical residual ring lifts through an old cycle
or through a cycle with one removed dart inserted. The final reroot
retains the original exempt head. Both C checkers accepted [the invariant](../../build/proof-dev/m652-verify-map-contract-residual-no-ring/report.json)
in continuation, fresh finitary construction, and reuse.

**M6.5.3 is checked.** The contract-coloring induction fixes the root
carrier bound. Its empty case uses the root's smaller-map colorability
premise. The step uses the exact residual word and lifts its coloring.
Both C checkers accepted [the valid-contract specialization](../../build/proof-dev/m653-verify-valid-contract-coloring/report.json)
in continuation, fresh finitary construction, and reuse.

**M6.6.1 is checked.** `encoding-contract-graph-coloring` proves the exact
contraction condition on actual decoded edges. An equality on a decoded
edge can be read through any dart producing that edge. When the edge is
selected, its selected dart gives the converse. Both C checkers accepted
[the proof and its pointwise color readback](../../build/proof-dev/m661-verify-encoding-contract-graph-coloring/report.json)
in all three modes.

**M6.6.3 and M6.7.1 are checked.** Both C checkers accepted the
[boundary laws](../../build/proof-dev/m663-boundary-verify/report.json),
[source pullback](../../build/proof-dev/m671-source-verify/report.json), and
[proper exterior restriction](../../build/proof-dev/m671-verify-remainder-coloring/report.json)
in all three modes. A source perimeter dart reads through the old edge
mate of its node successor. The selected ambient endpoints miss the
remainder by the disk seam law and source edge invariance.

**M6.7.2 is checked.** The source pullback supplies patch color agreement
directly. The disk and mirror orientation laws identify its trace with the
actual exterior trace, and the pointwise encoding law transports it to the
decoded graph. Both C checkers accepted the
[joint witness](../../build/proof-dev/m672-joint-verify/report.json)
in all three modes.

**First-occurrence ranks and decoded code validity are checked.** The
[first-key laws](../../build/proof-dev/m662-key-verify/report.json),
[rank permutation](../../build/proof-dev/m662-rank-verify/report.json), and
[decoded code validity](../../build/proof-dev/m681-code-verify/report.json)
passed both C checkers in all three modes.

**M6.6.2 and M6.8 are checked.** The onto rank graph supplies each
predecessor color at an earlier position. The [normalization and candidate
theorems](../../build/proof-dev/m682-normalization-verify/report.json) carry
the contract-coloring condition and bad trace through the palette on the
union of the decoded vertices and the order's range. Both C checkers
accepted the [exact occurrence-to-candidate theorem](../../build/proof-dev/m682-occurrence-verify/report.json)
in continuation, fresh finitary construction, and saved-state reuse.

**M6.9.1 and M6.9.2 theorem providers are checked.** Both C checkers
accepted the [edge query and palette laws](../../build/proof-dev/m691-query-verify/report.json)
and the [sparse incidence adapter](../../build/proof-dev/m692-sparse-verify/report.json)
in all three modes. The adapters supply the original compiler endpoints
and preserve its Boolean clauses.

**M6.9 native exclusion is checked.** Both C checkers accepted
[sparse cf001](../../build/four-color/m6-cf001-release/summary.json),
[dense cf004 and its reflection](../../build/four-color/m6-cf004-reflected-dense-release/summary.json),
and a [shared cf001/cf004 batch](../../build/four-color/m6-paired-reuse/summary.json).
All three fixed-assumption inventories are empty. The second graph of the
shared batch reused the boundary and occurrence libraries. The upper bound
for the pruning exporter was 4096 MiB, and the two-graph raw stream also
passed with the 2304 MiB bound. The cached witness hashes matched the
comparison baselines.

The [checked continuation](../../build/proof-dev/m6-final-continuation/report.json)
holds the current occurrence theorem state. The
[conditional degree-5 integration](../../build/four-color/m6-conditional-degree5-results.json)
also passed both checkers with ten catalog exclusions and degrees 6–11
explicit in the result. See
[M6-Sol.md](M6-Sol.md#m69--providers-direct-compilation-and-regressions)
and [the cost ledger](ContinuationHistory.md#m68-occurrence-and-m69-compiler-providers).

```sh
python3 prover/four-color/experiment/diagram-batch.py \
  --configurations cf001 --exclude --shared-only --memory-mib 4096 \
  --input-cache build/four-color/m6-input-cache \
  --reuse-inputs build/four-color/m6-cf001-shared-baseline \
  --output build/four-color/NEW-RUN
```
