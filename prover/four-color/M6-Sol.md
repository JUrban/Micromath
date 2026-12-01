# M6: contraction, candidates, and configuration exclusion

M5 is complete. Read [Current.md](Current.md) for live progress and
[M5-Sol.md](M5-Sol.md) for the checked interfaces.
This guide supplements the stable M6 IDs in
[MathematicalStages.md](MathematicalStages.md). Its detailed dependency graph is
[m6-plan.json](m6-plan.json), separate from the actively maintained M5 graph.

Start with **M6.1.1**, a consumer and prerequisite audit. Keep unfinished
mathematical obligations explicit in each intermediate theorem statement.

## Result and proof architecture

For a checked source configuration, its valid contract, and the existing
computed coloring proof, prove that the configuration cannot occur in a
minimal eligible map. The native conclusion is `configurationExcluded(source)`.
This is still the combinatorial, finitary branch, not drawing transport or the
full 4CT assembly.

The reference contracts edges in the **ambient minimal map**, after transporting
the source contract through the disk embedding. It does not merely contract
the source configuration and assume its coloring extends into the ambient map.
One ambient contract coloring then gives both:

- a contracted coloring on the source/decoded diagram;
- a proper coloring on the exterior, since the contracted edges are internal.

Their boundary traces agree with the proved seam orientation. Exterior Kempe
closure and semantic goodness would extend a boundary coloring and color the
whole ambient map. Consequently the supplied trace is not good. A global
palette normalization turns the decoded coloring into the **existing semantic
candidate**. Existing candidate compilation plus the SAT/Kempe refutation
contradicts that candidate. No new pass over colorings or matching certificates
is needed.

The key native theorem to discharge is exactly:

```
encodingOccurrencePremises(data)
  => (!configurationExcluded(p0(data))
       => encodingColorCandidates(data, order))
```

Here `order` is arbitrary input data interpreted through list operations, not
an assumed enumeration without duplicates. The conclusion existentially
quantifies a coloring satisfying `diagramColorCandidate` for the actual code,
contract set and order. Keep the original guards, tuple layouts, and quantifiers.

## Read these exact definitions before implementing

| Interface | Source and important content |
|---|---|
| Valid contract | [contracts.c](../../definitions/four-color/contracts.c), [contracts.h](../../definitions/four-color/contracts.h): bounded endpoints, off-ring, node-orbit sparsity, 1–4 edges, kernel triad at length 4 |
| Map contract coloring | Same files: face invariance; equal colors across an edge **iff** its dart is in the selected endpoint set |
| Graph contract coloring and candidate | [color-constraints.c](../../definitions/four-color/color-constraints.c): equality iff selected on actual graph edges; palette-normality; valid trace; not-good |
| Exclusion | [exclusion.c](../../definitions/four-color/exclusion.c): universal pair (ambient map, occurrence witness) |
| Native occurrence theorem | [occurrence-input.c](../../definitions/four-color/occurrence-input.c): checked source plus structural and encoding conclusions; candidate exists for arbitrary order |
| Coloring queries/palette | [semantic-input.c](../../definitions/four-color/semantic-input.c): bounded adjacency/contract queries and exact prefix interval rules |
| Boundary-bit transport | [boundary-input.c](../../definitions/four-color/boundary-input.c): agreement of observations with rounded low/high bits; equality of the two bad-boundary predicates |
| Existing integration | [occurrence-input.cpp](occurrence-input.cpp), [candidate-input.cpp](candidate-input.cpp), [semantic-input.cpp](semantic-input.cpp), [boundary-input.cpp](boundary-input.cpp) |

`mapContractDarts(M,cc)` is the interleaved list
`[x0,e(x0),x1,e(x1),...]`, preserving multiplicities. `mapSparse` says its
index-to-node-orbit map is injective. It is not merely uniqueness of edge names
or disjointness of face orbits.

The triad counts **darts in one face** whose edge leads into the endpoint face
band; the count exceeds two, and that face is not adjacent to every endpoint
face. Do not replace this with a count of distinct neighbors. The designated
triad witness is in the source ring kernel, which matters during transport.

Map functions use normalized maps, list functions normalize lists, and colors
are clamped. Prove raw validity before using the fields of a constructed map.
No pair eta for arbitrary objects; no implicit injectivity of a preembedding.

## Semantic-composition audit

| Potential detour | Required approach |
|---|---|
| Build an interpreter for a contraction sequence | Prove a semantic one-edge contraction and coloring lift, then induct on the remaining finite contract list |
| Carry and validate all intermediate reduced maps | Keep only the current map, remaining contract, and mathematical invariant; export ordinary theorem applications |
| Define a global quotient of all darts, then recover surviving permutations | Use the two WalkupF operations and their surviving inclusion; derive the specific face-identification law |
| Repeat Birkhoff or triad reasoning at each contraction | Use it once to establish absence of contract rings; prove that invariant survives each step |
| Rewalk computational color/trace certificates to prove soundness | Supply the semantic candidate/occurrence theorem to the existing compiler; reuse its already checked semantic goodness facts |
| Assume an arbitrary coloring can be packed into overlapping bit paths | Prove boundary agreement on actual observations and use the existing checked packing construction; preserve its assumptions |
| Build a second exterior family or a new “compiled good” predicate | Use M5's actual family and the existing semantic goodness predicate |

Mathematical induction on the contract list is appropriate. A final recursively
defined “contract all” map is optional, not needed merely to prove existence of
a contract coloring. Add it only if a real consumer needs that map. No larger
computation/semantics separation is justified by the current audit.

There are two unrelated uses of “sparse”: **geometric node-orbit sparsity**
in this contraction argument, and **sparse structural/bit input representations**
in the compiler. Never discharge one with a theorem about the other.

## Prerequisite gate and order

M4 and M5 are checked. The concrete getters used by the integration are listed
in the ledger below.

| Needed from M5 | Used here |
|---|---|
| Minimality and cubicity of a minimal eligible map | Root size bound, sparse-ring and triad geometry |
| Birkhoff at ring lengths 2–5; pentagonal/spoke/common-neighbor facts | Exclude contract rings, especially the length-four contract case |
| Extended disk embedding, kernel injectivity/fullness, patch relation | Transport contract endpoints and triad into the ambient map |
| Actual exterior family, oriented seam, Kempe closure | One common source/exterior boundary trace |
| Conditional goodness-to-gluing consumer and graph/map coloring adapter | Prove that the trace from an ambient contract coloring is not good |

Work packages, in recommended order:

1. M6.1.1–2: exact consumers and integration contract.
2. M6.2.1–3: elementary contraction, face equations, conditional coloring lift.
3. M6.3.1–3 and M6.4.1–4: sparsity, contract-ring obstruction and triad transport.
4. M6.5.1–3: eligible smaller maps, invariant preservation, contract-coloring existence.
5. M6.6.1–3 and M6.7.1–2: graph/codec/palette laws and joint boundary witnesses.
6. M6.8.1–2: not-good and exact occurrence-to-candidate theorem.
7. M6.9.1–4: native providers, full small exclusions, cost and inventory gates.

These are **26 packages**, not an estimate of sessions or new theorems. The
hardest arguments are contract-ring preservation, the four-edge triad case,
and its transport across the extended embedding. A source inspection or a
conditional assembly does not complete those proofs.

## M6.1 — Pin the consumer before building helpers

### M6.1.1 — Inventory exact inputs, layouts and dependencies

Read the sources in the table. Record the packed layout for source map/ring,
contract list, extended embedding, decoded code, unordered contract-edge set,
and vertex order. Match this to M5's actual patch record/getters; do not create
a parallel patch record for convenience. Identify the exact M5 theorem supplying
each premise. Missing results remain explicit obligations.

Inspect provider dispatch, not just calls named `admit`: some calls already
return ordinary proved theorems. Record the live residual inventory for occurrence,
boundary agreement/transport, encoding-color queries, palette interval/prefix,
and any sparse-structure adapter in the selected mode. Old numeric inventory
assertions are not a reliable status report. Exit: a short contract ledger,
including a bounded baseline fixture and exact remaining native equations.

**Contract ledger.** Native data is `(DS,(names,(layout,(code,contracts))))`.
`SC_MAP(DS)`, `SC_RING(DS)` and `SC_CONTRACT(DS)` are the source map, its
ordered rim and its chosen dart list. `AD_CONTRACT_SET(contracts)` is the
unordered edge set of the native candidate. The order argument is arbitrary
and list readers interpret it through `toList`. The ambient/embedding
packing is `w=(a,h)`, and the occurrence packing is `((m,r),w)`.
`encodingOccurrencePremises` is exactly dense `SC_CHECK(DS)` together
with `SC_CONCLUSION(DS)` and `AD_CONCLUSION(data)`. In particular, code
validity is an obligation on those equations.

| Obligation | Checked prerequisite or exact contract |
|---|---|
| Valid source contract | `structure-map-contract` from `SC_CHECK`; recover selected endpoints using `mapContractDarts` and transport `mapSparse` on node orbits |
| Ambient extension | `embedding-occurs-extension-edge`, `embedding-occurs-extension-node`, `embedding-occurs-extension-injective` on the off-perimeter carrier; `embedding-occurs-kernel-full` and `embedding-occurs-lift-face-dart` on the kernel |
| Ambient patch and exterior | `embedding-occurs-patch-footprint`, `embedding-occurs-actual-patch`, `embedding-occurs-remainder-geometry`, `embedding-occurs-exterior-orientation` and `embedding-occurs-exterior-closed` on the actual `mapOccurrencePatch` |
| Source/decoded boundary | `embedding-patch-disk-colors`, `map-perimeter-exterior-seam` and `encoding-diagram-labeling`; the M6 transfer must connect both witnesses from the same ambient coloring |
| Negative goodness | `encoding-occurs-good-contradiction` consumes the same native data and an actual member of the decoded exterior. Under code validity and valid trace, expanding `diagramCodeGood` gives the precise goodness premise |

The live dispatcher provides checked dense structural soundness, dense
encoding soundness, and reflection checker soundness. The remaining schema
shapes on the default color-sparse exclusion path are:

| Provider | Native equation |
|---|---|
| Occurrence | `true = encodingOccurrenceTransport(X,Y)` |
| Boundary agreement | `true = boundaryColorCheck(0,X)` and `boundaryColorCheck(cons(p0(X),p1(X)),Y) = and(boundaryColorRow(p0(p0(X)),Y),boundaryColorCheck(p1(X),Y))` |
| Boundary transport | `true = boundaryColorTransport(X,Y)` |
| Encoding color queries | `true = encodingColorEdgeRule(X,Y)` |
| Palette queries | Operator equality `paletteInterval = paletteIntervalStep` and `true = paletteIntervalRule(X,Y)` |
| Sparse structure | `SS_CHECK(X) => SC_CHECK(p0(X))`; activated separately from geometric node-orbit sparsity |

The default shared `cf001` exclusion passed both C checkers with those eight
fixed assumptions. See
`build/four-color/m6-cf001-shared-baseline/{summary.json,prepared-inputs.json}`
and the two named inventory files in that directory. The exact matched inputs
are in `build/four-color/m6-input-cache`. Run the same command with
`--reuse-inputs build/four-color/m6-cf001-shared-baseline` and a fresh output
directory. The baseline generated 9,134,078 calls and exported 4,197,109
steps in 55,760,840 bytes. It took 5.078 s, with 1,161,675 final theorem
slots and 810,960 KiB peak RSS.

The dense `cf004` baseline adds the reflected exclusion. The proposed
structure contains four selected edges and the checked structural soundness
supplies the triad. Both C checkers accepted the baseline with seven fixed
schemas and zero reflection schemas in
`build/four-color/m6-cf004-reflected-dense-baseline2/summary.json`.

### M6.1.2 — Write the complete conditional integration argument

Starting from `!configurationExcluded`, extract a minimal ambient map and
occurrence witness. Lay out the chain: source valid contract → ambient valid
contract → ambient contract coloring → source/exterior witnesses → not-good
boundary → palette-normal candidate. Write the final builder against ordinary
getters; it must fail at an absent prerequisite, not return a placeholder fact.
Do not assume computed goodness in this direction: the result must supply a
candidate whose bad boundary is contradicted later by the existing computation.
Exit: exact missing-contract list and one integration consumer under development.

The final builder uses `configuration-exclusion-witness` on `DS`. Its
bounded existential supplies the original witness projections, from which
the builder constructs the ambient pair before applying an occurrence law.
The remaining proofs needed at this call site are:

- `encoding-occurrence-coloring-witness`, on `(data,w)`. From the native
  premises, minimality and the occurrence, obtain one decoded graph contract
  coloring whose trace belongs to both the actual decoded exterior and the
  code's trace space. This applies `structure-map-contract`, transports
  the contract and its size-four witness through the actual extended
  embedding, constructs an ambient contract coloring with the root
  minimality bound, and transports its source and exterior restrictions.
- `encoding-occurrence-code-valid`, on `data`. Prove
  `diagramCodeValid(code)` from the exact native premises.
- `encoding-occurrence-normalize-candidate`, on `(data,k),order`.
  From code validity, graph contract coloring, trace-space membership and
  `!diagramCodeGood(code,trace(k))`, obtain the native candidate
  existential at that exact order.

Between the first two interfaces and palette normalization, assume
`diagramCodeGood(code,trace(k))`. Apply its implication using code validity
and trace-space membership. The resulting decoded goodness together with
exterior membership contradicts `encoding-occurs-good-contradiction`.

## M6.2 — One semantic contraction

### M6.2.1 — Two WalkupF operations and the surviving carrier

For a valid eligible map M and x∈D, construct WalkupF at x followed by WalkupF
at the surviving original e(x). This differs from M4's N-then-E perimeter
reduction and M5's E-then-E valence-two suppression. Reuse elementary Walkup
getters, not an incorrect paired wrapper.

Prove the resulting map H is raw valid and the inclusion h has image
`D \ {x,e(x)}`. Prove that h preserves edge application and node/edge orbit
relations on survivors; its cardinal drops by two. Use actual surviving labels
if possible, rather than needless relabeling to a natural ordinal.
Exit: local map and inclusion equations. Bridgelessness of H is not claimed yet.

`map-contract-edge-valid`, `map-contract-edge-inherited` and
`map-contract-edge-orbits` are checked. The carrier and each survivor orbit
use two consecutive `deleteDartCarrier` applications, in the order
`x,edge_M(x)`. The inclusion is the identity on those darts.

### M6.2.2 — Exact face merging and geometric properties

The two original faces at x and e(x) are distinct by bridgelessness. For surviving
u,v, prove that they lie in the same H-face iff their images are in the same old
face, or both old faces belong to that pair. Derive this from M4's orbit split/
merge laws, including the case where a face has no surviving dart.

Planarity follows from WalkupF preservation; plainness from edge commutation;
precubicity from restricted node orbits. Package these separately from bridge
exclusion. Exit: exact face relation and these three geometric properties,
usable without unfolding Walkup in the recursive argument.

Use the two-cycle rotation to read the coupled face field as an edge
Walkup. The first step either removes a one-dart face or swaps the successors
of the surviving face predecessor of `x` and `edge_M(x)` after ordinary
skip. Bridgelessness means these two old faces are distinct. Under the swap,
their union is closed and contains both cut points. The orbit of either cut
point is closed under the old permutation as well, giving the exact union
by the orbit least-property in both directions. Away from the two faces the
swap preserves each orbit. The original mate survives the first step and
has a fixed edge there. Thus the second face Walkup is ordinary face skip,
which also covers an empty final merged face.

### M6.2.3 — Lift a residual contract coloring across one contraction

Let `cc'` be the old tail filtered to omit the removed edge orbit, viewed on H.
Given a contract coloring of (H,cc'), lift it to a contract coloring of
`(M,cons(x,tail))`. Each old face meeting survivors takes their color; prove
independence of the representative by the face equation. Use the reference's
empty-survivor-face argument to assign compatible default colors to remaining
faces. Do not presume every old face contains a survivor.

Choose representatives from the joined class of both incident old faces.
This gives both contracted darts the same set of choices, including an
empty set that receives color zero. Every surviving dart belongs to its own
class and can use the residual coloring at any of its class's survivors.
List membership enters this proof through the explicit equation between the
old endpoint set and the residual endpoint set on the surviving carrier.

Prove face invariance and the **iff** for equality across edges: exactly the
removed edge and the residual selected edges are monochromatic. All other
edges remain unequal. This is stronger than merely satisfying selected
equalities. Exit: a semantic conditional coloring-lift theorem, with every
geometric premise explicit and no current-map minimality assumption.

## M6.3 — Endpoint and obstruction infrastructure

### M6.3.1 — Endpoint-list laws and the contract-ring definition

Reuse the list library for endpoint cons/range laws, edge-invariance, and
injectivity of index-to-node-orbit. Derive the consequences of node sparsity
needed by the ring argument. Keep list multiplicities until injectivity actually
eliminates them; do not silently replace the contract list by a set.

Define the reference's mathematical obstruction:
`ContractRing(M,cc,p)` means p is a face-simple rlink cycle, is a **proper** ring,
and its tail's darts lie in the selected endpoint set. The head need not lie
there. Import the exact proper-ring convention from M5/revsnip, including
short rings. Define `NoContractRing` as its universally quantified negation.
Exit: one semantic obstruction predicate and elementary list interfaces, no
search-tree or ring-enumeration predicate.

The endpoint cons, list, range, edge invariance and both sparse-word
separation laws passed both C checkers in continuation, fresh finitary
construction and saved-result reuse. See [the history](ContinuationHistory.md#m631-endpoint-words-and-sparsity).

### M6.3.2 — Transport the source endpoint contract into the ambient map

Use M5's extended disk embedding h1, not the original partial h without proof.
Source off-ring endpoints lie in its injective carrier. Edge commutation gives
`map(h1,endpoints(cc)) = endpoints(map(h1,cc))`. Prove length preservation and
node-orbit sparsity using node preservation and injectivity on that carrier.
Use the empty ring for the ambient valid-contract interface. Off-ring alone
does not place every endpoint in the source **kernel**; retain this distinction.
Exit: all ambient valid-contract fields except the transported triad.

The checked `contract-endpoints-map` equation takes edge commutation only at
values of the original word. The checked
`embedding-occurs-contract-node-relation` uses the actual injection into
the ambient carrier and reflects membership in a node orbit for any two
off-perimeter darts. The basic contract consumer uses the source sparsity
and off-ring fields to show the entire endpoint range lies in that carrier.
Both C checkers accepted `embedding-occurs-contract-basic` and its mapped
sparse-word dependency in all three verification modes.

### M6.3.3 — Sparse contract rings have two nonempty sides

Follow `sparse_contract_ring` in contract.v using M5's disk/reverse-disk laws.
Show a proper contract ring cannot bound a side with no interior face when the
selected endpoint list is node-sparse. Apply the argument to the reversed,
rerooted ring for the opposite side. Cubicity and the true ring hypotheses
are essential; do not infer this from list uniqueness alone.
Exit: `ContractRing` implies `nontrivial_ring(0,p)` under the stated minimal-map
and sparsity hypotheses. This is a global geometric theorem, not a per-graph scan.

The chord step shares M5's cut construction. If `E(N²x)` lies outside
the disk edge interior, the second rim dart is `N²x`. The rim cannot also
contain `Nx`, since the two darts would be distinct selected endpoints
on one node. The other branch uses the chord through `N²x` directly.
Both produce a shorter supported tail and an empty strict child side.
Strong induction holds the contract fixed across the child application.
For the complementary side, reverse the rotation that moves the old
head to the end. The new head is its edge mate and the new tail is the
reversed edge image of the original tail.
`map-contract-ring-nontrivial` passed both C checkers in all three modes.

## M6.4 — Eliminate contract rings

### M6.4.1 — Ring-length bound and contracts of size at most three

As in `contract_ring_max`, inject the tail positions of a proper contract ring
into selected edges, using face simplicity/properness to exclude using both
orientations of one edge. Conclude `length(p) ≤ length(cc)+1`.
For at most three selected edges, combine the bound, M6.3.3 and M5's Birkhoff
theorem at length ≤4. Exit: NoContractRing for the short-contract branch.
No finite case search over concrete map darts is necessary.

At a bounded tail position holding `x`, choose a bounded selected position
whose value is either `x` or `E(x)`. Equal chosen indices give the same
selected value. Matching orientations give equal tail darts by involution,
and mixed orientations contradict properness via
`map-rlink-ring-edge-pair`. The tail itself is injective by the simple
ring's bounded index law. Keep the checked index witness and row formula
so the equality case at size four can use finite injective endomorphism
surjectivity without reconstructing the injection.

### M6.4.2 — The exceptional five-ring geometry

For four selected edges only a ring of length five remains. Birkhoff excludes
more than one interior face on both sides, not a nonempty side. Extract the
reference `triad_valid` argument: there is a face y0 with neighbors in the ring
band; pentagonality forces its adjacency band to coincide with that band; all
selected endpoints lie in the band (otherwise the ring-length bound improves).

Before coding, record the exact intermediate face-set inclusions, cardinalities
and their supporting M5 getters. Do not replace this with an assertion that a
triad prevents every degeneracy. Exit: the specific five-ring consequence
needed by the next dichotomy, with no trace of a geometric checking algorithm.

For the exceptional ring let `P` be the original ring and `Q` the orientation
whose strict interior has at most one face class. Use `P` for the inner
case and the mirror of `P` in the outer case. The reversal swaps the strict
regions and preserves the face band. Nonemptiness and
`map-disk-strict-face-small-count` yield an actual live dart `u` with
`StrictInside(Q) = Face(u)`. At length five the checked
`map-snip-pentagon-spoke-cycle` gives
`Rim(Q) = Rim(Spoke(M,u))`. Face band is the indexed union of the face
classes over this rim, so `Band(P) = Band(Spoke(M,u))` as sets. On each
live dart, `map-spoke-ring-band` reads membership as adjacency to `u`.

Separately the length-five decomposition gives `length(tail(P)) = 4`,
the same as `length(cc)`. The tail-position injection has both these
domains and is onto by `finite-injective-endomorphism`. Each selected
position therefore reads one of the two ends of a ring-tail dart's edge.
The tail dart meets the band by its own rim membership. Its mate meets
the band's next rim face by `map-rlink-ring-next-face`. This proves
`EndRange(M,cc) ⊆ Band(P)`. The band is a union of faces, which also
gives `Band(M,EndWord(M,cc)) ⊆ Band(P)`.

### M6.4.3 — Triad contradiction

Split once on whether the triad's face equals y0's face. If equal, band adjacency
contradicts failure to be adjacent to all endpoint faces. Otherwise the at-most-
two common-neighbor result bounds the triad incidences by two, contradicting
its >2 count. Prove the injection from counted darts to the relevant faces using
the simple spoke ring; do not interchange dart and face counts informally.
Exit: four-edge triad implies NoContractRing. Combine with M6.4.1 once to obtain
the root theorem from minimality and `mapValidContract`.

For a counted incidence dart `z` in the triad face `Face(x)`, its
neighbor class is `Face(Ez)`. This class belongs to the common-neighbor
family for `x,u`: the incidence itself proves adjacency to `x`, and band
containment gives adjacency to `u`. The spoke dart `N⁻¹z = F(Ez)`
lies on the spoke rim about `x` and has the same face as `Ez`.
Equality of two neighbor classes forces equality of these two spoke darts
by `map-rlink-ring-face-unique`, hence equality of the counted darts by
applying `N`. The resulting injection bounds the incidence cardinality
by `map-spoke-common-count-max` for two distinct faces.

### M6.4.4 — Transport the triad witness, not just its label

The source witness lies in the kernel. Prove its face is transported exactly,
and inject counted incidences into ambient counted incidences, using edge and
face transport. This gives the lower bound >2. For the negative adjacency
condition, forward preservation is insufficient. Follow `embed_valid_contract`:
if the image witness were adjacent to every image endpoint, use the ambient
`adj11_edge`/spoke relation, both orientations of each selected edge, and the
kernel face reflection law to infer the forbidden source adjacency to all.

Audit whether M5 already exposes that reflection law; prove it once if missing.
Do not demand an unneeded global adjacency isomorphism of the embedding.
Exit: source valid contract under an occurrence in a minimal map implies the
complete ambient valid contract, with the original triad count semantics.

Use the actual graph `H = mapOccurrenceDiskInjection(occ)` on the
off-perimeter carrier `B`. Source face membership of two darts in `B`
implies membership in the corresponding source-disk face by the exact
snip face intersection, then implies ambient face membership by the
checked disk-patch face inclusion. For a kernel root, the checked face
image theorem, agreement of the extension with the kernel map, and
injectivity of `H` reflect ambient face membership for any second dart
in `B`. The mate of a kernel dart is in `B`: a perimeter mate would put
the original dart in the edge-image seam and hence in the perimeter
face band.

Map each counted source incidence dart through `H`. Its edge commutes
because both darts are in `B`. The source endpoint-band witness maps
to a selected ambient endpoint using the checked endpoint-word map, and
the forward face membership law preserves this incidence. Apply finite
cardinality monotonicity to the injective image of the actual dart set.
For the negative field, assume every ambient endpoint is adjacent to
the image of the kernel root. Both mates of each selected edge then
meet the spoke band. The ambient edge-on-spoke law places one oriented
dart on the spoke rim, so the image of its node successor lies in the
root face. Reflect that node successor through the kernel face law.
Use the corresponding source incidence at `Ne` or `E(Fe)`.
In the second branch, the face of `E(Fe)` contains `N(Ee)` by the
source cubic node and cyclic field equations. This contradicts the
original triad's negative adjacency field.

Both C checkers accepted the transport, including
`embedding-occurs-ambient-valid-contract`, in [all three verification modes](../../build/proof-dev/m6-verify-embedding-occurs-contract-triad/report.json).

## M6.5 — Contract coloring from minimality

### M6.5.1 — No contract rings implies the one-step map is eligible

A bridge in H, together with M6.2.2's face-merge equation, yields a proper
two-dart contract ring in M whose tail is in the removed edge orbit. Derive
all simplicity/properness conditions before invoking NoContractRing. Then
combine no bridges with the other three geometric properties from M6.2.2 and
strict cardinal decrease. Exit: the exact eligible-and-smaller consumer.
Do not reapply Birkhoff or the triad inside this step.

If an edge in the contracted map is a bridge, both its darts survive and
its edge value is unchanged. The face merge equation puts its ends in
the two old incident faces of the contracted edge. The old bridgeless
condition excludes their being in the same old face. Let `y` be the end
of the selected edge whose face contains the bridge dart's mate. The
old rlink steps run from the bridge dart to `y` and back, and the two
faces are distinct. The bridge dart's mate survives, so it is neither
the dart itself by plainness nor the removed `y`. This makes the
two-entry ring proper. Its tail lies in the selected endpoint pair
from `contract-endpoints-range`. NoContractRing excludes it. The
two-successor count gives strict ordinal membership of the reduced size.

Both C checkers accepted [the eligibility theorem](../../build/proof-dev/m652-verify-map-contract-edge-eligible/report.json)
in continuation, fresh finitary construction, and reuse.

### M6.5.2 — Preserve NoContractRing for the residual contract

The residual list is the filtered tail on the surviving carrier; prove its
length is strictly less than the input nonempty list and its endpoint-image
equation. If H has a forbidden contract ring, lift it to M.

There are two cases in the reference: the inclusion already preserves its
rlink cycle, or a link passes through the merged faces. In the second case,
insert the appropriate removed dart and reroot/shorten as in contract_coloring.
Prove face simplicity, properness and tail containment in both cases. A naive
map of the ring through h is insufficient when that rlink fails.
Exit: a semantic obstruction-lifting implication and invariant preservation.
This is a major proof obligation, not automatic functoriality.

The residual word is the order-preserving filter of the original tail on
the reduced carrier. A bounded prefix induction establishes list typing,
the length bound and the exact range. At prefix `i`, the retained range
is the carrier selection of the image of the first `i` indices. A live
incoming dart appends, increases the retained length by one and adds its
singleton to the range. A deleted dart changes neither field. At full
length this supplies the filtered roots. For a surviving `u`, both
`u` and its original mate survive by the edge equation. Their membership
in the old tail roots is therefore equivalent to membership in the
filtered roots. Apply the endpoint-edge laws on both maps. On either
deleted dart the original cons endpoint pair supplies membership directly.

On the residual rim, at most one dart lies in the merged class. When it
exists, reroot there. Every path step between consecutive entries has a
destination other than the head, so its rlink already holds in the old
map. If the closing step crosses the merge, insert the removed dart whose
old face contains the old mate of the last dart. The head lies in the other
incident face, making both new links valid. No other rim dart meets the
joined class, so the inserted face is fresh. If the rim misses the merged
class, all links transfer. Reroot the resulting old ring at the original
head. Its mate is a survivor missing from the residual rim and cannot
be the inserted dart, so the old ring is proper. Every tail member either
is deleted or already belonged to the original residual tail. The exact
endpoint equation supplies its membership in the old contract.

Both C checkers accepted [the obstruction lift](../../build/proof-dev/m652-verify-map-contract-residual-no-ring/report.json)
in all three verification modes.

### M6.5.3 — Induct with the root minimality bound fixed

Do not assume intermediate maps are minimal counterexamples. Fix the root
bound B and the premise that **every eligible map of size <B is colorable**.
Use a theorem for eligible M, NoContractRing(M,cc), and:

```
if cc is empty: #D(M) < B
otherwise:     #D(M) <= B
```

It concludes existence of a contract coloring of (M,cc). Empty cc uses the
root premise directly. Nonempty cc uses M6.5.1–2 and induction on list length,
then M6.2.3's coloring lift. The root valid contract is nonempty, so the first
contraction ensures strict decrease before the empty base is reached.

The induction carries the semantic result, not a recursively validated history.
It need not construct or retain the whole chain of reduced maps. Specialize
to the ambient minimal map and M6.4's root obstruction theorem.
Exit: the actual `exists k. mapContractColoring((M,cc),k)` theorem for a valid
contract in a minimal map; empty intermediate remnants included.

Both C checkers accepted [the fixed-bound induction and specialization](../../build/proof-dev/m653-verify-valid-contract-coloring/report.json)
in all three verification modes.

## M6.6 — Decoded graph and representation lemmas

### M6.6.1 — Source map to decoded graph coloring

Use the structural face labels, encoding bijection and exact decoded graph and
contract equations from M4.12a. Transfer a source map contract coloring to
`graphContractColoring((decodedGraph,contractSet),colors)`. Prove both directions
of equality iff selected on **actual edges**, and range/boundedness facts before
using graphApply at an index. Do not unfold the compact graph into all vertex
pairs. Keep the ordinary proper-coloring adapter shared with M5's goodness/
gluing consumer if it already exists. Exit: semantic relabeling theorem.

Use the inverse of the certified names graph to recover a face index from
each decoded vertex. Read the source color at the structural representative
of that index. The representative lies in the same source face as every
dart with that label, so its clamped color is the dart's clamped color.
For the forward edge implication, take any source dart that produces the
actual decoded edge. Equal colors force one of its two darts to be a
selected root, so its name pair lies in the encoded contract image. For
the reverse implication use the selected root producing the given name
pair. The equality test depends only on the unordered edge, so the two
implications can use different source darts. The pointwise color equation
will identify the trace on the encoded ring.

Both C checkers accepted [the decoded graph coloring and pointwise readback](../../build/proof-dev/m661-verify-encoding-contract-graph-coloring/report.json)
in all three verification modes.

### M6.6.2 — Palette-normalize an arbitrary finite order

Prove a four-color permutation puts any clamped coloring into `paletteNormal`
for any toList-normalized order, including repeated vertices and absent colors.
One route chooses the lexicographically least relabeling among the 24 palettes
and proves the prefix condition by swapping an out-of-order adjacent color;
another orders first occurrences and appends unused colors. Search existing
palette results first; choose one proof, not both.

Prove preservation of graph contract coloring, trace validity and semantic
not-good under that palette. For not-good use goodness invariance and the inverse
palette, not a new geometric argument. Exit: one reusable normalization theorem
without assuming the order covers the graph or is injective. Its proof is global,
not a 24-way search repeated over every graph/coloring in the certificate.

Assign each present color its membership-minimal occurrence index. Assign
each absent color the ordinal obtained by advancing the order length by
that color. The resulting four keys are distinct. Rank each key by the
cardinality of the set of smaller keys. Proper inclusion gives strict
rank monotonicity, so the rank graph is an injective endomorphism of the
four colors and hence a permutation. The key for the color of rank
`j-1` precedes the first occurrence of a present color of rank `j`.
Relabel on the union of the decoded vertices and the normalized order's
range so that the same palette reaches every observation.

Both C checkers accepted the [first-key laws](../../build/proof-dev/m662-key-verify/report.json)
and the [injectivity, strict order, and permutation laws](../../build/proof-dev/m662-rank-verify/report.json)
in all three modes. Each rank counts the original colors below its key.
The proper-inclusion witness is the color belonging to the smaller key.

### M6.6.3 — Exact observational boundary equivalence

Prove `boundaryColorTransport` at its existing full statement: if boundary
observations agree with rounded low/high bits of the semantic colors, then
`diagramCodeBad(code,bits) = semanticBoundaryBad(code,colors)`.
Use color-bit reconstruction and equality of boundary words/traces once.
Prove the empty/cons boundary agreement equations from the quantified list-range
definition; this fold is already a semantic all-elements predicate.
Do not postulate realizability of arbitrary independent values in overlapping
bit descriptors. The existing packer supplies the required agreement evidence.
Exit: the three native boundary lemmas, exact endpoints retained.

Both C checkers accepted [empty, cons, and transport](../../build/proof-dev/m663-boundary-verify/report.json)
in continuation, fresh finitary construction, and saved-result reuse.
Transport identifies the full decoded word with the semantic color word by
bounded list extensionality and derives roundedness from agreement at those
same groups.

## M6.7 — A single boundary witness from ambient contract coloring

### M6.7.1 — Pull back to source and restrict to exterior

Apply M6.5.3 to the transported ambient contract. Pull its coloring through h1
to get the source contract coloring. Use edge preservation, off-ring injectivity
and the endpoint-image equality for the iff, and face preservation for invariance.
Restrict the **same** ambient coloring to M5's remainder; prove it is proper
there because none of its edges is selected. An arbitrary separately chosen
exterior coloring need not have the same trace.
Exit: the paired source/exterior witnesses with shared provenance.

Both C checkers accepted [source pullback](../../build/proof-dev/m671-source-verify/report.json)
and [proper exterior restriction](../../build/proof-dev/m671-verify-remainder-coloring/report.json)
in all three modes. A source dart on the perimeter reads the ambient color at
the image of its edge-after-node dart, which lies off the perimeter in its
original face. For its edge comparison the remainder seam supplies two
successive node darts with the required images, and the rotation identity
gives the ambient face connection. Off the perimeter the source reads the
direct image. Every selected ambient endpoint lies outside the remainder
carrier image by the exact endpoint map and source ring avoidance.

### M6.7.2 — Exact seam trace and decoded witness

Follow `embed_contract` in embed.v: its source trace uses the reversed source
ring; the exterior cotrace uses a one-step right rotation of the remainder ring.
Translate through M5's actual recorded orientation and the encoding ring
equation. Do not guess a reversal from labels or rederive incoming/forward trace
conversion. Prove trace-space membership since selected edges avoid the ring.
Combine M6.6.1 to obtain a decoded graph contract coloring with that same trace
in the actual exterior family. Exit: a joint witness theorem usable by M6.8.

Use the source pullback itself for the disk side of patch color agreement.
Every disk dart lies off the source perimeter, so its color reads the
same ambient value as the remainder dart at a shared image. The disk trace
is the right rotation of the source trace. Compatibility, the remainder
cotrace equation, and the mirror equation cancel the shifts and reversals.
The mirrored proper coloring gives both exterior membership and trace-space
membership. Apply the pointwise encoding color equation at each index of
the exact encoded ring to identify the source and decoded traces.

Both C checkers accepted [the joint witness](../../build/proof-dev/m672-joint-verify/report.json)
in continuation, fresh finitary construction, and saved-result reuse.

## M6.8 — The native candidate and exclusion

### M6.8.1 — This boundary cannot be semantically good

Assume goodness of the decoded trace from M6.7.2. Specialize it to M5's actual
Kempe-closed exterior family, obtain a trace admitting both interior extension
and exterior coloring, and apply M5's proved graph/map adapter and patch gluing.
Contradict ambient minimal noncolorability. This is a short semantic composition;
do not reopen the Kempe induction or the computational proof of goodness.
Exit: the trace validity and not-good facts for the same decoded coloring.

Both C checkers accepted [exact decoded code validity](../../build/proof-dev/m681-code-verify/report.json)
in all three modes. For simplicity, take the source dart producing a decoded
edge and reflect an equality of names through the names injection. For
ring injectivity, equal names give a shared structural face representative.
The simple source ring then has equal indices. The structural length bound
transports through the exact decoded ring equation.

### M6.8.2 — Exact occurrence-to-candidate theorem

Combine the witness with M6.6.2's palette normalization for the supplied order.
Introduce all five candidate fields: valid code, graph contract coloring,
palette normality, trace validity, and not-good. Eliminate the existential
ambient occurrence extracted from `!configurationExcluded` and close the native
statement printed above. It must hold for arbitrary order data Y.
Exit: the ordinary getter for `encodingOccurrenceTransport` with no extra
connectedness, encoding-validity or order-coverage hypothesis beyond its
existing `encodingOccurrencePremises`.

## M6.9 — Providers, direct compilation and regressions

### M6.9.1 — Encoding queries and palette clauses

Prove `encodingColorEdgeRule`, `paletteInterval = paletteIntervalStep`, and
`paletteIntervalRule` at their native shapes. The edge rule needs the checked
structural bounds as well as the encoding conclusion; an out-of-domain lookup
could otherwise alias a real name. Use proved graph/contract membership and
relabeled endpoints, not a scan of the full adjacency matrix. Palette interval
splitting is a mathematical existential split; instantiate it at queried indices.
Exit: current compiler applications unchanged, global providers proved once.

For the edge query, use the bounded neighbor occurrence to put the raw
unordered pair in the structural adjacency graph. Relabel its two endpoints
using the certified names graph. The encoded contract set is the image of the
bounded structural contract endpoint pairs under the same relabeling. A
contract-query witness provides either order of the pair. Conversely, names
injectivity on the certified endpoint bounds reflects equality of the
relabeled edge to one of those two orders. The positive match count is
equivalent to a nonempty fiber of list indices.

For interval splitting, if the lower endpoint belongs to the upper endpoint,
the first witness is that lower endpoint and all other witnesses lie in
the successor tail. If the lower endpoint does not belong to the upper,
ordinal comparison makes the original interval empty. For the prefix rule,
bounded structural reads agree with the normalized list reads, both at the
current index and at the earlier witness.

### M6.9.2 — Replace the remaining live adapters

Wire occurrence, boundary and query/palette getters into their respective
provider dispatch while recording, following the existing M5 minimality provider
pattern. A required missing getter must fail rather than fall back to admission.
Audit the sparse mode's extra structural-to-dense color interface: reuse existing
proofs if already dispatched; otherwise prove its exact list/incidence consequence
once. Do not confuse that task with M6.3's geometric sparsity.

The two sparse incidence directions replace the dense adjacency test. A
checked neighbor occurrence gives a dart with the two endpoint labels. Its
face-cycle head is the checked representative of the source label, so the
dart occurs among the indices counted by the dense adjacency query. Conversely,
a positive count gives a dart in the representative face. Face-step invariance
identifies its source label, and the sparse dart row gives its exact position
in the neighbor list. Reassemble the dense bounded conjunction using the
existing fold law.

Retain compatibility with cached theory lookup and exact theorem validation.
Preserve actual code/contracts/order and existing Boolean filter clauses.
Exit: the live M6 inventory entries are removed because proof providers supply
them, not because labels or audit assertions were suppressed.

### M6.9.3 — Native exclusion and bounded coverage

Use the existing chain in occurrence-input.cpp/candidate-input.cpp: a candidate
supplies the exact Boolean input, the checked SAT/Kempe result refutes it, and
the occurrence theorem yields configurationExcluded. Do not recompile all
color clauses into another intermediate representation.

Run one small complete exclusion first, then a fixture exercising a four-edge
triad, a different structural representation, and a reflected exclusion. Select
fixtures by inspected metadata; do not assume a remembered cf-number has four
contract edges. Exercise zero-free/zero-containing colors, repeated order entries,
reversed contract endpoint order, and the empty final reduction. Reject corrupted
contract labels, out-of-range names, missing triad witnesses and wrong boundary
orientation through the correct mathematical/native checks. Host rejection alone
does not prove a semantic theorem.
Exit: kernel and alternative C checker accept the selected original consumers.

### M6.9.4 — Cost and admission closure gate

Measure the same fixture/input/options before and after replacing providers.
Report named global preparation, per-configuration application, generated calls,
exported steps/bytes, time, peak slots/memory where relevant. A larger shared
mathematical library is expected; per-graph certificates must not acquire another
coloring traversal, a contraction trace, or repeated global lemma preparation.

Inspect the actual dependency closure, not the total number of declared unused
schemas. All used structural/encoding/occurrence/coloring/exclusion prerequisites
must now be ordinary proofs for a fully checked small exclusion. If a live fixed
admission remains in that closure, name it and keep the milestone open. M7/M8/M9
admissions elsewhere in the full prefix are separate obligations, not evidence
that this local exclusion is unproved or that the full 4CT is proved.
Exit: documented ordinary finitary exclusion, conditional-mode regressions,
and exact remaining global project obligations. No full 633-graph export here.

### Checked native results

The sparse cf001 exclusion and the dense cf004 exclusion with its reflection
passed both C checkers with empty fixed-assumption inventories. The cf004
structural input has four selected edges and a checked triad. A two-source
sparse batch reused the same semantic libraries and checked both endpoints.
The second graph spent 164 calls applying occurrence transport, 29 instantiating
the candidate witness and 174 closing the exclusion. Shared preparation costs,
before/after measurements, and report links are in
[ContinuationHistory.md](ContinuationHistory.md#m68-occurrence-and-m69-compiler-providers).

The edge fixtures include reversed endpoints and a rejected nonedge. The
candidate fixtures exercise both free arguments of the coloring input.
The concrete normalization certificate reads colors 0 and 3 on a repeated
vertex order, and specializes the checked reduction to an empty final contract.
Structural replay rejects corrupted contract labels and missing or inconsistent
triad data. Encoding replay rejects an out-of-range name lookup and the wrong
boundary orientation. The checks use the ordinary kernel and independent C
replay.

Both C checkers accepted the
[conditional degree-5 integration](../../build/four-color/m6-conditional-degree5-results.json).
It consumed nine live original exclusions and one reflected exclusion.
The resulting challenge retains degrees 6–11 explicitly, and the fixed
assumptions belong to the uniform bound, degree-5 presentation and final
assembly. The coloring proof for each configuration used zero fixed assumptions.

The remaining global work includes discharging soundness for source tests
and presentation cases, complete degree-5–11 coverage, the uniform
outside-degree charge bound, positive charge from Euler, and the geometry
bridge to the unchanged plane-graph statement. The full 633-configuration
catalog still needs a checked replay. The checked M6 exclusion facts are
inputs to those obligations. See [EndToEndPlan.md](EndToEndPlan.md).

## Reference anchors and implementation homes

Reference files already present in `build/four-color/reference/` are pinned in
[data/reference.sha256](data/reference.sha256), revision
`c1d6b1cd5288bea4b067aac13cdde3c18dffe018`. No new download is required.

| Argument | Anchor |
|---|---|
| Obstruction definition and sparse sides | contract.v: contract_ring, sparse_contract_ring |
| Size and triad | contract.v: contract_ring_max, contract3_valid, triad_valid |
| Two-F reduction, bridge obstruction, residual ring lift, color lift | contract.v: contract_coloring; inspect the local hF, geoG2, cc2 and k0 proofs |
| Transport to ambient | embed.v: embed_sparse, cface_ac_h1, orbitF_h1, embed_valid_contract |
| Joint trace and contradiction | embed.v: embed_contract, not_embed_reducible |

The reference's section assumptions are not automatically theorem dependencies:
`embed_valid_contract` uses the valid-contract fields of `C_reducible`, not its
computational reducibility result. Avoid circularly assuming reducibility to
construct the coloring whose bad trace the computation must refute.

Put new map contraction/small-ring facts in focused ordinary prover modules,
sharing M4/M5 map and embedding APIs. Keep decoded-color/query proofs separate
from geometry so they can be tested independently. Definitions and challenges
belong under definitions/four-color and must not import prover code. The current
`prover/four-color/contracts.c` supplies elementary contract facts; the completed
coloring-existence proof is in `contract-coloring-existence.inc`, included by
`contract-lift.c`. A registered contract-valid getter alone is not that theorem.

## Working and verification instructions

Use existing getters and search before adding helpers:

```sh
python3 tools/proof-search.py contract --family four-color-finitary --kind theorem
python3 tools/proof-search.py --card map-suppress-two-eligible --kind theorem
python3 tools/proof-plan.py prover/four-color/m6-plan.json --focus M6.1 --source-only
python3 tools/proof-dev.py latest four-color-finitary
```

Do not imitate valence-two suppression blindly: that search is for reusable
patterns, while contraction uses two F steps. Record M5 dependencies by actual
getter name when delivered; proposed names in a plan are not proof evidence.

For each registered NEW-CHALLENGE, use managed outputs and the finitary fragment:

```sh
python3 tools/proof-dev.py four-color-finitary NEW-CHALLENGE \
  --state STATE.umd --fragment finitary --profile
python3 tools/proof-dev.py four-color-finitary NEW-CHALLENGE \
  --fragment finitary --mode verify --profile
```

`proof-dev.py` currently runs check-solution; also run the alternative **C**
checker from implementations/check.c at milestones, using the existing fixture
conventions. Do not run the educational Python checker. Existing useful native
tests: test-four-color-semantic-input.py, test-four-color-structure-assembly.py,
test-four-color-encoding.py, and test-four-color-sharing.py. Inspect their current
scope/runtime before choosing a bounded subset; update inventory assertions
only after verifying the exact provider change.

Keep one integration proof and a short continuation record. Do not edit the
active M5 continuation or plan while Sol is using them; hand off pending M5
interfaces as a separate contract list. Once M6 becomes active, update Current.md
with the exact next consumer and report/state. Keep scratch scopes bounded,
prepare context laws once, and never unfold an entire map to repair a local
orientation or binder mismatch. Kernel, axioms, implementations and
Mathematics.md remain protected. Workspace limit remains 5 GB.

### Copyable Sol assignment

> Read Current.md and the next unfinished item in prover/four-color/M6-Sol.md.
> Start with M6.1.1 after checking M5's delivered interfaces. Complete the item's
> semantic consumer through ordinary finitary proofs, preserving its exact
> hypotheses and native theorem shape. Use two WalkupF operations for contraction;
> do not assume intermediate maps minimal or record an execution trace. Keep the
> root minimality bound and NoContractRing invariant explicit. No new admissions,
> no kernel/axiom/implementation/Mathematics.md edits, no repeated coloring search.
> Verify fresh/continuation/reuse and both C checkers at milestones, measure shared
> preparation separately from per-graph work, and update the continuation with
> the checked consumer and the exact next obligation. If a M5 contract is missing,
> identify it precisely and pursue independent interfaces without weakening the
> theorem. Stay below 5 GB and do not run the full catalog.
