# Color and witness interpretation (M2, complete)

M2 closes all **251** color/observation/extension interface admissions with
ordinary finitary proofs. The exporter now obtains every one through theorem
getters. Seed, Kempe and observation consumers use the same semantic goodness.
No graph-specific assumptions or new axioms were introduced.

## Consumer contracts and argument

`interpreter-laws.c` supplies named, exact equations through `lemma_require`.
The experimental extension compiler asks for them lazily after recording begins,
converts each to the existing native application shape once, and retains that
application while compiling the graph. Mathematical laws survive between graphs
through the lemma store. Concrete instantiation, partial-template sharing and
SAT filtering retain their existing shapes.

* Empty folds use natural recursion at zero. Empty compatibility and observation
  weights are empty function graphs. The four-state scan then selects the zero
  coordinate of its initial basis vector; no concrete trace is inspected.
* Singleton folds use recursion at one, the cons head equation, and the Boolean
  neutral element.
* Cons folds use bounded induction through the tail length. The invariant is
  `R(cons(a,l),succ(n)) = join(row(a),R(l,n))`. One application of Boolean
  associativity advances it. The recipe is shared by interior checking, the four
  neighbor colors, collision and seed evaluation. It preserves unrounded Boolean
  values and the existing `toList` behavior on malformed arguments.
* Bit-path cons uses the state invariant
  `R(cons(a,l),v,succ(n)) = R(l,select(a,v),n)`, where `select(a,v)` is `p1(v)`
  exactly when `a = true`, otherwise `p0(v)`. It requires no pair eta. The empty
  and two fixed-bit native equations are shared specializations. Tuple readers
  retain the original linear shared-projection algorithm.
* The legacy model-goodness definition is the union of seed evaluation and
  semantic goodness. Its equality to semantic goodness is now proved. The
  compiler uses the semantic predicate and derives that union as a computational
  equation from seed soundness; it no longer relies only on the definition.

`definitions/four-color/interpreters.c` exposes getters for the existing weighted
scan, collision row and seed row. Their definitions and metadata keys are
unchanged. Challenges live in `definitions/four-color/finitary-challenges.c`.

## Exact remaining ledger

Counts here refer to the default interface catalogue, not independent hard
mathematical results or graph-generated facts.

| Family | Removed by ordinary proofs | Still admitted |
|---|---:|---:|
| Bit paths | 3 | 0 |
| Interior check fold | 4 | 0 |
| Four neighbor folds | 12 | 0 |
| Collision fold | 2 | 0 |
| Semantic extension exclusion | 1 | 0 |
| Compatibility, four initial states | 8 | 0 |
| Seed fold and model definition | 5 | 0 |
| Observers, 24 palettes × four states | 192 | 0 |
| Semantic observation exclusion | 24 | 0 |
| **Total** | **251** | **0** |

The core prefix now has **152** admissions (403 after M1). The usual sparse
semantic prefix has **162** (413 after M1). The projected full inventory is
**360** instead of the old server's 613; that full inventory/certificate has not
been regenerated locally. Old proof journals cannot resume against a changed
prefix; prepared host inputs remain reusable.

## Final semantic exclusion (checked)

`palette-trace.c`, `observation-word.c` and `observation-exclusion.c` complete
the argument without a second meaning of goodness:

1. A nonzero support below a nonempty observer lies below its runtime guard
   and the assertion that the accepted trace has nonzero length. This proves
   that the original trace is a list; malformed inputs are not silently erased.
2. The supported observer witness supplies a color word W. Rounded boundary
   bits identify each actual boundary color with the palette image of W[i].
   The reusable four-color codec and row-value laws handle this pointwise.
3. Fixed palette inverse/affine laws transport cyclic XOR traces. Thus the
   inverse palette applied to the actual boundary trace is exactly the input
   trace. The witness's nonzero trace range proves trace-space membership.
4. Semantic goodness of that input trace transports backwards by the palette
   law, contradicting badness of the actual boundary coloring. Boolean support
   elimination gives the native equation `false = good && observer`.

The exporter adds its residual conjunction once per palette. It keeps the
original compiled application shape; no word reconstruction or semantic
conversion was added to any per-coloring loop. All 24 equations are cached
across graphs. Their proof uses direct list/function extensionality, not a new
scan induction per palette.

Fresh all-palette exclusion verification (`m2-exclusion-verified/report.json`):
**2,734,046 generated / 1,231,213 exported / 12,398,525 bytes**, including its
ordinary library prerequisites. Continuation uses 2,680,833 calls and the same
certificate; saved-result reuse exports four steps. These are global costs,
not costs per diagram or per palette application.

Same wheel/family input, optimized build, both checkers:

| Cost | Semantic interface, exclusions admitted | All M2 interfaces proved |
|---|---:|---:|
| Generated calls | 1,658,817 | 1,803,056 |
| Exported steps | 958,655 | 1,025,000 |
| Bytes | 9,688,715 | 10,363,838 |
| Seed closure calls | 1,187 | 1,187 |
| Repeated goodness applications | 93 | 93 |
| Kempe rule steps | 840 | 840 |
| SAT replay calls | 5,046 | 5,042 |

This last replacement adds **66,345 steps / 675,123 bytes**, because the fixture
uses only some palettes and shares preparation with seed soundness. Its total
generation was 1.07 CPU seconds, peak RSS 191,768 KiB. Comparing proved soundness
against admissions necessarily includes new mathematical preparation: this is
not a claim of zero total certificate growth. The recurring computation retains
its cost. Reports: `build/four-color/m2-semantic-direct4/summary.json` and
`build/four-color/m2-exclusion-wheel3/summary.json` (small summaries retained).

The full finitary suite passes **193** fresh/reused targets and both checkers,
plus its selected raw, binder and stream regressions. The extension fixtures
cover wheel, two-interior, uneven neighbors/rotated ring, pentagon, legacy-count
controls and zero-call reuse. New admission fingerprint:
`11967904247915615448`. Rebuild experimental prefixes.
Prefix reload and fresh generation produce byte-identical proofs; changed
prefixes are rejected. Shared batches also pass with raw, pruned and streamed
exports, single and mirrored sources, and malformed-manifest rejection. The
shared sparse prefix contains 162 fixed assumptions. Stale count assertions
in the runner were updated; mismatches now show expected and actual counts.

The sections below preserve earlier milestones and their measurements; their
intermediate counts are historical.

## Shared weighted recurrence (checked)

`trace-laws.c` derives the four compatibility and 96 observer constructor
instances from four shared basis recurrences. The proof is not a repeated
induction for each palette:

1. The general state-shift recipe also proves weighted-run cons.
2. The trace head evolves independently of the vector. Multiplying every
   vector entry by a Boolean scalar commutes with a step and with the run.
   Observable-state reconstruction is explicit; arbitrary pair eta is not used.
3. The three trace selectors are pairwise disjoint. Mask the first step by
   each selector and the complement of their union. Each selected state is a
   scaled basis vector; the complementary branch has zero vector.
4. Scan homogeneity moves each scalar outside the remaining scan. Recombine
   the masks to obtain the right recurrence. Full vector additivity is unnecessary.
5. Compatibility/observation weight rows are list maps. Their two constructor
   laws use `list-map-cons`; the four generic observer recurrences retain an
   arbitrary palette. A cached four-color equality table specializes the 96
   consumer equations.

Concatenation of the Boolean folds is also checked, using a shared prefix/suffix
bounded-induction recipe. This is library preparation once, not per graph.

The compiler recognizes these ordinary schemas before its admission fallback,
then validates their exact existing native endpoints. Graph specialization,
freezing, short circuits and SAT filtering keep their previous forms.

## Remaining proof order

1. **Decoded coloring witness.** Relate the interior-edge fold, neighbor folds
   and collision fold to proper coloring of the decoded graph. Combine the
   interior and boundary assignments, and identify its ring trace. The ordinary
   `diagram-extension-witness` and `diagram-extension-at-good` now supply the
   final two semantic steps, at the exact trace rather than `toTrace(trace)`.
   This step, including the compiled semantic exclusion, is now checked.
2. **Trace reconstruction and seed soundness.** Relate compatibility acceptance
   to the unique cyclic color walk starting at zero, with the required weights.
   Connect it to a proper coloring witness. Derive seed soundness once for the
   seed fold, not separately for concrete colorings.
3. **Palette exclusion.** Relate accepted observation traces to palette action
   on the actual boundary trace. Prove exclusion for semantic goodness without
   a seed premise. The old compiled-goodness equations can then be recovered
   using the shared seed-soundness equation below.

### Semantic goodness throughout: interface decision

M2 interface (semantic soundness proved and compiler connected):
seed checks, Kempe steps and
observation exclusion should all conclude/use the same semantic goodness.
The current `diagramModelGood((g,seeds),t)` is
`diagramSeedEvaluation(seeds,(g,(0,t))) || diagramCodeGood(g,t)`.
This was an economical experimental way to eliminate generated seed admissions.
The disjunction alone did not prove seed soundness. The ordinary
`diagram-seed-sound` and `diagram-model-semantic` now discharge that obligation
globally, without a compatibility conversion at every boundary.

Write `G(g,t) = diagramCodeGood(g,t)`. This is semantic goodness guarded by
diagram validity and trace-space membership. Inside that guard the seed proof
must establish the following chain, once for arbitrary data:

```
InteriorColoringCheck(g,a) && Compatible(g,a,t)
    => Extends(diagramDecode(g),t)
    => diagramGoodAtTrace(diagramDecode(g),t)
```

Interior checking alone cannot imply extension at an arbitrary trace: the
compatibility premise is essential. `diagram-extension-at-good` already proves
the second implication. Trace reconstruction, finite Boolean support and the
decoded coloring witness supply the first; these are still needed regardless
of whether the final compiler uses compiled or semantic goodness.
For the guarded G interface, reuse the trace-space membership in its guard
when introducing Extends; do not reprove that membership from the seed scan.
The standalone trace-space introduction remains useful for observation scans,
where the accepted trace must first be related to the actual boundary.

For raw Boolean checks, target the native absorption equation, not only a
theorem about checks whose value happens to equal true. With `S` the full seed
evaluation, prove globally:

```
S(seeds,g,t) = G(g,t) && S(seeds,g,t)
```

The common-support argument must justify this for non-rounded input masks too.
Boolean absorption then gives `diagramModelGood((g,seeds),t) = G(g,t)` as a
kernel equality. This optional compatibility theorem preserves old consumer
contracts; it must not become a conversion performed for every boundary.

The narrow compiler migration now implemented:

1. Keep the interior-check DAGs, boundary masks, seed tree, count/flip compilers
   and SAT filter forms. Give the generic model a semantic-goodness view; its
   existing `(graph,seeds)` parameter layout can remain, with seeds unused by
   that view. Do not silently reinterpret an existing named definition.
2. Derive the computational equation `G = S || G` from seed absorption,
   once in the generic interpretation theorem. Compile its seed arm with the
   existing checked interpreter; keep its semantic arm folded. Existing
   inclusion laws still descend the compiled seed tree, and each family
   obtains the same native inclusion shape. This is now a representation of
   G justified by soundness, rather than its definition.
3. Keep `seed_close` and its cached reduction by the checked interior coloring.
   Its current three-call close after preparation can stay unchanged. Kempe
   predecessors/conclusions use G directly; no seed-soundness application or
   compiled/semantic conversion belongs in the Kempe loop.
4. The 24 observer contracts use G too and now have ordinary proofs, loaded
   by the exporter. They retain the nonempty-boundary correction below.

Measured on the same wheel fixture, initial axioms and options:

| Cost | Old compiled predicate | Semantic predicate |
|---|---:|---:|
| Generated calls | 1,135,919 | 1,658,817 |
| Exported steps | 685,006 | 958,655 |
| Certificate bytes | 6,910,586 | 9,688,715 |
| Seed closure calls | 1,189 | 1,187 |
| Repeated goodness applications | 93 | 93 |
| Kempe rule steps | 840 | 840 |
| SAT replay calls | 4,977 | 5,046 |

The soundness getter prepares 1,041,108 calls once in the semantic run; the
native computational equation takes 7 additional calls. This library cost
overlaps subsequent preparation: the net increase is 522,898 generated calls,
not their sum. The full certificate gains 273,649 steps / 2,778,129 bytes as
soundness becomes an actual dependency. This is not a demonstrated reduction
of total certificate size, nor a per-graph cost estimate for the full campaign.
The repeated computational shapes are preserved. No coloring witness is
reconstructed in a seed or Kempe loop. Ordinary named theorem reuse supplies
the shared soundness proof across graphs; a full campaign was not rerun.

Both checkers accept the wheel, two-interior, uneven-neighbor/rotated-ring,
pentagon and legacy-count fixtures. Fresh/continuation/reuse checks of the
ordinary semantic equality also pass. Reports are in
`build/four-color/m2-semantic-{baseline,direct4}` and
`build/proof-dev/m2-semantic-view-verified`.
Integration exposed one preparation-order mismatch: list decomposition kept
`listHeadOr` while the scan used application at zero. The scan now proves the
small endpoint conversion explicitly before transitivity; fresh proof bytes
remain unchanged. This is a useful regression supplied by the experimental
consumer, beyond isolated ordinary-theorem checking.

Palette transport contract: for a valid source trace `t` at the diagram's ring
length and any permutation `p` of the four colors,
`goodAt(D,tracePalette(t,p)) -> goodAt(D,t)`. A Kempe-closed family containing
`t` contains the renamed trace, so its goodness supplies an extension in that
same family. This argument uses no inverse construction and no coloring case
split. The observer must still establish the actual trace relationship (in the
required orientation), not merely equality of lengths or a host-side palette
calculation.

### Trace-space and weight consumers

The reconstruction, row access and semantic seed absorption theorems are checked.
Observation consumers:

1. **Checked (`color-word-space`):**
   `isColorWord(W) -> W in colorWords(listLength(W))`. Use the list's function
   and domain facts, its range inclusion in `fourColors`, and the existing
   powerset/product encoding; do not construct the graph again.
2. **Checked (`color-trace-space`):**
   `isColorWord(W) && image(colorTrace(W)) subset nonzeroColors ->
   colorTrace(W) in traceSpace(listLength(W))`. Introduce W into the image in
   the definition of `traceSpace`, then use its select characterization.
3. **Checked:** compatibility and observation weight rows are lists of the
   group count, with explicit indexed values. `diagram-compatibility-scalar`
   connects the zero-initialized compiler scan to the scalar scan;
   `diagram-compatibility-witness` specializes the cyclic witness to those
   rows. The analogous `diagram-observation-scalar` and
   `diagram-observation-witness` are now checked for an arbitrary palette
   tuple, reusing the same scalar bridge and witness assembly. The runtime
   is `(palette,(bits,guard))`; the witness argument is
   `(runtime,(trace,support))`. Its raw coefficient equations use a common support;
   they do not assert that selected coefficients themselves equal true.
4. Identify observation colors with a palette action on the actual boundary,
   then apply backwards goodness. Seed soundness is checked independently.

These consumer arguments and their exporter integration are now checked; see
the final semantic exclusion above.

No extra list induction was needed for trace-space introduction. The reusable
`fun_product_bound` in the function library proves
`relation(g) && (domain(g) subset A && image(g) subset B) -> g subset A×B`.
Word membership uses this, list length/domain and range bounds. Trace membership
then introduces that word into the image defining the trace space.

Fresh costs (all three verification modes, both checkers):

| Consumer | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Color-word space membership | 36,884 | 25,519 | 237,955 |
| Trace-space introduction | 41,406 | 28,253 | 263,782 |
| Generic observation/scalar bridge | 18,357 | 10,000 | 93,615 |
| Generic observation word witness | 682,601 | 388,794 | 3,869,898 |
| Nonempty observer retains guard | 389,682 | 263,584 | 2,600,884 |

These include overlapping shared prerequisites. The fresh observation witness
owns only 3,211 calls outside named preparation; it reuses the cyclic scan
induction already needed for seeds. Reports: `m2-trace-space-verified`,
`m2-observation-verified`, `m2-observation-guard` under `build/proof-dev`.
After semantic seed soundness is loaded, the observer witness adds only
3,934 exported steps / 51,980 bytes (7,840 generated calls). The following
word-space, trace-space and guard consumers add respectively 6,759, 4,581 and
31,218 steps. This continuation is recorded in `m2-observation-consumers`.
The ordinary observer forgets unused pieces of its runtime record; the scalar
bridge proves this by unfolding the weight operation once, never by assuming
pair eta on arbitrary data. Fixed palette consumers can instantiate the generic
result without repeating any reconstruction induction.

### Empty observer contract correction

`diagram-observation-guard` now proves, uniformly over arbitrary palette data,
that the zero-initialized observation on `cons(head,tail)` equals its guard
conjoined with that observation. It reuses the first-row recurrence and a
three-atom Boolean absorption; no new induction or palette case split.
Its arguments are X=(head,tail), Y=(palette,(bits,(guard,trace))).

The formerly admitted global observation exclusion was false on empty groups.
`diagram-empty-observation` proves the counterexample from ordinary finitary
axioms: take `g=(0,(0,0))`, empty seeds, empty trace, and the identity palette.
The empty observer returns 1 independently of its guard, while `codeGood(g,0)`
is vacuously 1 because the code's ring is too short. Thus the expression that
was admitted equal to 0 is actually equal to 1. Fresh/continuation/reuse and
both checkers accept the regression (126,062 exported steps / 1,203,335 bytes).
This invalidates the **mathematical interpretation of the old experimental
prefix**, not the checkers' verification of a proof relative to its assumptions.
Do not resume that prefix for the corrected mathematical development.

The revised 24 schemas encode nonemptiness structurally: the model carrier has
`(head,tail)` in the boundary-list field, and the theorem reconstructs the
actual graph using `listCons(head,tail)`. The compiler destructures its existing
cons and supplies those two terms. Its kernel instantiation then reconstructs
the original graph exactly. The head may be any group and the tail any object;
list totalization handles the tail. This is still a fixed global interface,
not a graph-specific admission or a host-asserted nonemptiness fact.
The corrected generic schema now has an ordinary palette proof.

The compiler's domain already requires at least three ring vertices. On the
same wheel/family input, both corrected checkers pass:

| Metric | Old experimental schema | Nonempty constructor |
|---|---:|---:|
| Generated calls | 1,135,441 | 1,135,919 |
| Exported steps | 684,973 | 685,006 |
| Certificate bytes | 6,910,230 | 6,910,586 |
| Seed calls | 1,189 | 1,189 |
| Repeated observation compilation | 0 | 0 |

The extra 33 exported steps / 356 bytes are graph preparation, not per-coloring
work. Wheel, two-interior, rotated/uneven-neighbor, pentagon and legacy-count
fixtures pass both checkers. All use the same new global admission fingerprint
`6104685108452868162`; the count remains 176. Old snapshots/checkpoints carry
different contracts and must not be reused as corrected prefixes.

### Direct seed coloring consumer

The accepted word must not be encoded back into boundary bit data. Arbitrary
vertex bit descriptors can overlap; ring injectivity does not make those
Boolean observations independent. Use the word directly as a function.

`diagramWordColoring(code,(m,(inside,W)))` is the function graph on the decoded
vertices with value

```
toColor(ite(p0(v),
            graphApply(W, graphApply(inverse(codeRing(code)), v)),
            diagramSupportColor(p1(v),(m,inside))))
```

The outer clamp gives an unconditional four-color range. Checked interfaces:

- `diagram-word-coloring-function`: function, exact vertex domain and range
  inclusion in the four colors, without graph or word validity assumptions.
- `diagram-word-coloring-boundary`: if the code is valid and i belongs to the
  ring domain, its value at ring(i) is `toColor(W(i))`. No bit realization and
  no validity assumption on W is needed. The general `fun_inverse_value`
  theorem lives in `prover/sets/graphs.c` and is exercised by `test-functions`.
- The four row shape/value laws, the scalar bridge and compatibility witness
  all pass fresh, continuation and saved-result reuse checks.

The direct coloring's three edge families, exact trace and proper-coloring
assembly now check. `diagram-word-extension` proves extension at `colorTrace(W)`
and guarded semantic goodness from:

- valid decoded code;
- common support m for the decoded observations in `(inside,W)`;
- `m && interiorCheck(edges,inside) = m`;
- a weighted compatible word W under that support;
- `colorTrace(W)` in the trace space of length W.

The length and color validity follow from the weighted-word contract and cached
row shape. Interior properness reuses the existing bit-backed result, cross-edge
properness uses a single row and neighbor lookup plus a shared four-color
exclusion lemma, and ring properness uses cyclic trace properness. Boundary and
trace consumers share their implementations with the bit-backed proofs. A
new cached `four_color_word_value` removes the clamp at valid word entries.
`list_range_witness` is now a general list-library helper, rather than duplicating
its domain/index argument inside the supported-fold interpreter.

The remaining support elimination and seed-fold lift now check. Reconstruct W
under a nonzero Boolean part of `seedCheck && !G`; refine that part to decide
all needed finite observations after W is chosen. The global
`diagram-weighted-word-refine` preserves acceptance. The checked witness then
contradicts !G. The generic OR-fold support interpretation lifts the native
row equation to `SeedEvaluation = G && SeedEvaluation`; no new induction is
needed. Boolean absorption gives the compiled/semantic equality.

Seed milestone (`m2-seed-verified`, all three verification modes, both checkers):

| Checked target | Fresh generated | Exported | Bytes |
|---|---:|---:|---:|
| Weighted-word support refinement | 17,131 | 11,854 | 110,208 |
| Color trace is a list | 31,169 | 21,699 | 202,486 |
| Trace-space member is a list | 36,305 | 25,052 | 234,247 |
| Seed-row absorption | 1,497,195 | 842,849 | 8,472,783 |
| Seed-fold absorption | 1,513,352 | 848,818 | 8,533,105 |
| Compiled/semantic goodness equality | 1,516,346 | 848,978 | 8,534,752 |

These overlap and include the full witness/finite-support/scan preparation.
The seed-row helper owns 12,991 generated calls. The six-target continuation
exports 767,547 steps / 7,722,476 bytes; the final equality adds 430 exported
steps / 5,374 bytes to that chain. No concrete graph or boundary is traversed by
these global builders. All 180 finitary regression targets pass; the compiler
has not yet been migrated to use the semantic view directly.

New consumer measurements (`m2-semantic-seed-consumers`, finitary, all three
verification modes and both checkers):

| Checked target | Fresh generated | Exported | Bytes |
|---|---:|---:|---:|
| Interior value transport | 58,838 | 29,665 | 276,978 |
| Interior properness | 338,543 | 204,775 | 2,001,276 |
| Compatible neighbor exclusion | 314,224 | 198,285 | 1,933,656 |
| Cross-edge properness | 381,676 | 235,635 | 2,310,852 |
| Ring-edge properness | 131,570 | 85,151 | 799,884 |
| Trace preservation | 81,282 | 51,499 | 482,298 |
| Proper coloring | 462,620 | 278,774 | 2,749,663 |
| Extension and semantic goodness | 492,386 | 297,267 | 2,936,785 |

Fresh totals overlap; these are **global** library costs. The whole eight-target
continuation exports 325,847 steps / 3,536,727 bytes. Extension after the preceding
checked targets adds 24,603 generated / 16,332 exported / 208,093 bytes, including
its lazily prepared extension interfaces. Its fresh generation is 0.223 CPU
seconds. Saved-result reuse is six calls/four exported steps. Full finitary
regression: 173 fresh/reused targets and selected raw targets pass. The
compiler measurements for the completed narrow migration are recorded above.

Measurements (2026-11-26, finitary; all are global preparation):

| Checked target | Fresh generated | Exported | Bytes |
|---|---:|---:|---:|
| Compatibility row shape | 45,844 | 30,151 | 281,961 |
| Observation row shape | 44,428 | 30,787 | 287,640 |
| Compatibility row value | 38,143 | 25,140 | 234,830 |
| Observation row value | 40,905 | 28,324 | 264,863 |
| Compatibility scalar bridge | 18,045 | 9,698 | 90,503 |
| Compatibility witness | 683,160 | 387,708 | 3,858,299 |
| Direct coloring function | 45,135 | 28,587 | 266,567 |
| Direct coloring boundary value | 53,239 | 29,596 | 276,229 |

Fresh totals overlap. The compatibility witness includes the existing scan
induction and its prerequisite library; its target owns 3,256 calls.
The boundary-value helper owns 3,441 calls and the wrapper 381; fresh generation
takes 0.026 CPU seconds. Reuse takes six calls/four exported steps per target.
Reports: `m2-compatibility-verified`, `m2-word-coloring` and
`m2-word-boundary-verified` under `build/proof-dev` (retention may compact them).
The boundary theorem also passes with recipes/cache disabled after checked
coloring-function preparation (`m2-word-boundary-raw`: 140,438 generated,
45,083 exported, 416,599 bytes). All 165 finitary challenges pass the full
fresh/reuse suite through both checkers; all 174 graph-function/binder checks pass.

Workflow friction: fixed ordinal representations must match the interpreter's
chosen digit representation. `retry` deliberately preserves the input dump,
so a changed challenge definition requires a newly built challenge, not retry
against its former definition. Named/raw function wrappers also require explicit
conversion at inverse/domain/evaluation interfaces; bounded mismatch reports
localized these without expanding the decoded graph or raising proof budgets.

## Fixed palette tables

`palette.c` proves ordinary finitary laws for each of the 24 permutations of
the four colors. An eight-bit host parameter records four two-bit outputs;
it chooses a definition and theorem statement, not an assumed table equation.
`define_four_color_relabel` clamps its argument with `toColor`, then uses an
explicit four-entry conditional table. `define_four_color_palette` is its
function graph on `fourColors`. The private raw lookup is only an interface for
proving the four entries. Every entry is checked by equality and ite laws.

For a permutation p and its inverse q, the cached statements are:

```
x in fourColors => q(p(x)) = x
x in fourColors => p(x) in fourColors
x,y in fourColors => xor(p(x),p(y)) = xor(p(0),p(xor(x,y)))
permutationOn(fourColors, functionGraph(fourColors, b. p(b)))
```

Inverse and range use four cases; the affine difference law uses sixteen.
These are global palette lemmas, never regenerated per graph or boundary.
The permutation proof reuses inverse for injectivity and supplies q(z) as the
explicit preimage for range surjectivity; it does not import cardinality or
repeat the two-variable case split. Kernel-checked function-graph and subset
laws discharge its set-theoretic obligations.

The consumer is observation exclusion: an accepted word w satisfies
`actualBoundary = p(w)` pointwise. The existing backwards-goodness theorem
needs the **inverse** palette, so transport must give
`tracePalette(actualTrace,q) = colorTrace(w)`. The tables do not themselves
establish that word/trace equation; that connection and the observation
exclusions are still open. No admission was removed in this milestone.

All three challenges package all 24 tables and pass fresh, continuation, and
saved-result reuse through both checkers. Sequential continuation report:
`build/proof-dev/m2-palette-complete/report.json`.

| Challenge | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| color-palette-inverse | 131,622 | 57,625 | 543,137 |
| color-palette-affine, after inverses | 585,275 | 174,670 | 1,698,970 |
| color-palette-valid, after both | 168,894 | 102,507 | 1,334,324 |

The sequential chain adds 334,802 steps / 3,576,431 bytes. Fresh affine alone
exports 202,744 steps / 1,953,394 bytes; fresh permutation validity alone
147,956 / 1,421,941. Do not sum those fresh costs: they share preparation.
Reuse exports four steps for each packaged challenge. These figures are
library preparation, not changes in the repeated computational certificate.

Workflow findings: prepare the clamp before opening the relabel definition,
keep `toColor` folded during substitution, and explicitly lift free numeral
constants inside the predicate body used by object congruence. The bounded
alignment diagnostics located both mistakes without broad unfolding.

## Color algebra and palette transport

Checked ordinary finitary interfaces now include:

- `kempe-palette-hit`: a family closed under Kempe moves contains every palette
  rename of each of its traces, for an arbitrary permutation of the four colors.
- `diagram-palette-good`: the backwards-goodness contract above. It reuses the
  same closed family and its extension witness; no case split over palettes.
- `color-bit-reconstruction`: `colorFromBits(colorLow(X),colorHigh(X)) = toColor(X)`.
  The new decoder uses ite, so arbitrary Boolean inputs are rounded and its
  output is always one of the four ordinal colors.
- `color-xor-bits`: each bit of `colorXor(X,Y)` is the Boolean xor of the
  corresponding input bits.
- `color-xor-cancel`: `colorXor(X,colorXor(X,Y)) = toColor(Y)`. Two Boolean
  cancellations and the reconstruction theorem prove it; no boundary coloring
  enumeration is involved.

These do not remove a further admission yet. The scan simulation relates the
weighted vector to the evolving color and product of selected row weights.
The next witness construction uses structural list induction and the scalar
scan recurrence below, avoiding separate numeric prefix-index invariants.
Acceptance gives matching lengths, nonzero trace letters and return to zero.
The resulting color word provides the witness for compatibility;
observer weights identify its palette image with the actual boundary word.
The scalar-state simulation below is now proved. The cyclic color-word witness
and these two consumer identifications are not yet proved.
For the seed join, extract a nonzero row before taking finite Boolean support;
do not enumerate seeds or jointly decide the bits of all seeds.

### Deterministic scan simulation

The checked simulation is between the current four-coordinate
weighted run and a deterministic state `(remainingTrace,(color,coefficient))`.
Start at `(trace,(0,1))`. A row step consumes a nonzero trace letter `e`, changes
the color to `colorXor(color,e)`, and multiplies the coefficient by the row's
entry at the **old** color. An invalid/absent letter makes the coefficient zero.
Embed this state as `(remainingTrace, coefficient * basis(color))`. The proof
shows that the embedding commutes with one weighted step, then lifts that
equation through natural recursion once. This avoids four separate recurrence inductions and
does not assume that raw row weights are rounded. The deterministic state
definitions are implemented in `definitions/four-color/interpreters.c`.
The three challenges below pass fresh, continuation and saved-result reuse
through both checkers in the finitary fragment.

Exact producer/consumer interfaces, as unconditional kernel equations:

```
weightedStep(row, embed(state)) = embed(deterministicStep(row, state))
weightedRun(rows, embed(state)) = embed(deterministicRun(rows, state))
weightedScan(rows, embed(state)) = deterministicAccept(deterministicRun(rows, state))
```

The first equation uses the fixed four-color algebra and Boolean coordinate
identities. The second uses bounded natural recursion. The third applies the
output projections and gives the exact acceptance expression:
`empty(remainingTrace) && (coefficient && eq(toColor(color),0))`.
It is consumed by cyclic trace reconstruction, then seed soundness and
observer identification. Neither equation requires independent raw bit paths,
rounded row weights, or pair eta for arbitrary objects.

Relevant source interfaces:

- `prover/four-color/color-bits.c`: reconstruction, XOR bit laws, cancellation.
- `prover/four-color/trace-laws.c`: selectors and weighted basis recurrence.
- `prover/four-color/interpreter-laws.c`: `weighted_trace_build` illustrates
  bounded recursion induction; `four_color_recursion_at_zero` handles its base.
- `prover/four-color/kempe.c`: backwards palette transport, for the final consumer.

`prover/four-color/trace-simulation.c` proves the single-step equation; the
run fusion and acceptance bridge are in `interpreter-laws.c`. The four fixed
color tables are cached in `color-bits.c`. The successor-based scan digits are
connected to named `two` through the existing arithmetic numeral lemma, now
also exposed as `arithmetic_successor_one`; no duplicate numeral theory.

Measured in `build/proof-dev/four-color-m2-simulation-final/report.json`:

| Sequential challenge | Generated | Exported | Bytes | Generation seconds |
|---|---:|---:|---:|---:|
| One-step simulation | 191,678 | 73,724 | 697,016 | 0.114 |
| Run simulation | 211,660 | 149,955 | 1,938,886 | 0.165 |
| Acceptance bridge | 160 | 116 | 1,584 | 0.034 |

These are once-per-library costs. The run builder owns **5,955** generated
calls; most of its inclusive cost prepares existing recursion and induction
theorems. The step builder owns **158,452** calls (12 fixed valid-color cases
and one invalid-letter case). The acceptance builder owns **140** calls.
Fresh acceptance, including the full dependency chain, exports **220,175 steps /
2,156,230 bytes**, from **401,367 calls**. Each saved-result reuse is 6 calls /
4 steps. Raw target builds with caches and recipes disabled also passed.

Regression gate: `tests/test-four-color-finitary.py` passes 144 fresh/reused
challenges and selected raw targets, including all three new simulation laws,
through both checkers. The four extension compiler fixtures still pass with
unchanged costs and admission fingerprint `15859233401473895486`.

Workflow trial: focused contracts and theorem cards identified the recursion
interface; retained-input retries avoided rebuilding prerequisite chains during
diagnosis. Concrete friction was the old `succ(1)`/named `two` boundary and the
generic `run(X,Y)` alias. The former now uses a shared arithmetic theorem; the
latter unfolds only the run/length boundary at final assembly. Raw checks caught
missing constant preparation in the new fixed digit tables. No broad unfolding
budget increase or additional assumption was needed.

Next consumer: [the scalar witness contract](#scalar-witness-consumer).

### Scalar witness consumer

**Checked for list-valued rows.** Let `S(R,(T,c))` be
`diagramColorScan`, which starts the deterministic scan with coefficient one.
For a common Boolean support `m`, `diagram-scan-witness` proves that

```
isList(R) && m != 0 && (m && S(R,(T,c))) = m
```

gives a color word `W` of length `length(R)`, with initial color `toColor(c)`,
open trace `toList(T)` ending at color zero, and
`m && weight(R[i],W[i]) = m` at every row index. The initial color of an empty
word is its terminal color. `weight` selects the coordinate at the normalized
color. Raw weights need not be rounded; only the letter/color tests are.
The theorem also retains `image(toList(T)) ⊆ nonzeroColors`. The explicit
list premise is supplied by the function-graph construction of compatibility
and observation rows; no conclusion for arbitrary non-list rows is claimed.
`diagramWeightedWord(R,(W,m))` packages color validity, equal lengths and the
pointwise coefficient conditions. Its empty/cons rules are checked. All free
scan parameters share one paired quantifier in the induction.

Consumer-directed implementation order:

1. **Available:** `list-structural-induction` in `prover/lists/induction.inc`
   reduces a predicate on `toList(L)` to empty and cons, with paired head/tail
   quantification. `diagram-color-scan-empty` and `diagram-color-scan-cons`
   are checked. The cons equation factors out the valid-head test and current
   selected weight, leaving a tail scan at the XOR-updated color. It reuses
   scan homogeneity and deterministic-step simulation, without a new induction.
2. **Checked:** `colorPathTrace(L,z)` is the open trace with explicit terminal
   color. Shape, empty, cons, and cyclic agreement have ordinary proofs in
   `path-trace.c`. In particular,
   `pathTrace(cons(a,L),z) = cons(colorXor(a,listHeadOr(L,z)),pathTrace(L,z))`.
   The general list helper `listHeadOr(L,z)` returns the head or the default;
   its empty/cons laws live in the list library. For a valid color word W,
   `pathTrace(W,listHeadOr(W,0)) = colorTrace(W)` (including the empty case).
   Arbitrary input lists use `toList`, not `toColorWord`: color validity is a
   separate fact. `color-word-empty`, `color-word-cons`, and `color-member`
   provide constructor validity without expanding function graphs in consumers.
3. **Checked:** instantiate structural list induction with the witness contract. A nonzero
   support below a rounded letter test forces that test to hold, using
   `boolean_support_rounded`. The tail witness is prepended with the current
   color; XOR cancellation identifies its first difference. Reuse
   `list-nonempty-decomposition` to reconstruct the trace. At the empty case,
   acceptance gives `toList(T)=0`, **not necessarily raw `T=0`**.
4. **Checked:** `diagram-scan-cyclic-witness` specializes the initial color to
   zero and obtains `colorTrace(W)=toList(T)`, retaining the weighted-word and
   nonzero-range facts. **Next:** feed its
   pointwise weights to supported-coloring/extension. First package membership
   in `colorWords(length(W))` and then `traceSpace(length(W))` from the valid
   word and nonzero cyclic trace; this is still an unproved consumer interface.
   For observations, identify
   the palette action in the orientation required by `diagram-palette-good`.
   Extract a nonzero seed row before finite support; do not enumerate seeds.

No graph enumeration or per-graph induction belongs in these proofs. The scalar
helpers are global library lemmas. Current verification:
`build/proof-dev/m2-scan-shared2/report.json` (fresh, continuation, reuse, both
checkers). Fresh general witness: **662,678 generated / 376,636 exported /
3,745,733 bytes**; its named induction builder owns **19,201 calls**.
Fresh cyclic witness: **674,101 generated / 384,117 exported / 3,821,386 bytes**.
Continuation from the general witness costs 13,404 calls / 9,281 exported /
119,093 bytes. These totals overlap; they are not additive library costs.
`m2-scan-raw/report.json` checks the new induction with recipes/caches disabled
after explicitly checked weighted-word, scan-cons, path-cons and list-induction
preparation: 521,399 calls / 97,892 exported / 1,268,626 bytes. This does not
claim cold raw construction of all older arithmetic prerequisites.
The generic `list_cons_image` theorem now serves both color-word construction
and trace-range construction. Sharing it reduces the general witness's fresh
certificate by 154 steps / 1,559 bytes relative to `m2-scan-final`.

Earlier path verification:
`build/proof-dev/m2-path-final/report.json` checks all seven new path/word
results in fresh, continuation and reuse modes through both checkers. Fresh
path cons: 339,118 generated calls / 232,042 exported steps / 2,273,891 bytes;
17,753 calls belong to the path-cons builder. These are one-time library costs,
not repeated per graph or word. The path cons proof uses list extensionality,
index zero/successor cases, and a cached ordinal-successor equality law.

Earlier scalar verification:
`build/proof-dev/four-color-m2-scalar-final/report.json` (finitary; fresh,
continuation, reuse; both checkers). Fresh cons costs 519,068 generated calls /
296,852 exported steps / 2,935,710 bytes; its own builder accounts for 420 calls,
with the rest mostly shared preparation. Structural induction's fresh check
costs 331,204 calls / 227,686 steps / 2,230,289 bytes; its own builder is 6,952
calls. These two totals overlap and must not be summed as library cost.

The 157-challenge finitary suite passes fresh/reuse and selected raw targets
through both checkers. For raw scalar cons, `diagram-scan-cons` and
`diagram-scan-scale` are proved and checked normally first; the new wrapper
and deterministic simulation then run with recipes/caches disabled. Cold raw
preparation of those older scan laws exposes an integer-addition normalization
failure; this test does not claim that path fixed.

Inspect the exact current source and retained evidence without locating reports:

```sh
python3 tools/proof-dev.py inspect lists list-structural-induction
python3 tools/proof-dev.py inspect four-color-finitary diagram-color-scan-cons
```

### Algebra verification

Verification of the five algebra/transport interfaces:
`build/proof-dev/four-color-m2-algebra-final/report.json` (finitary, fresh,
continuation and saved-result reuse). Sequential continuation costs:

| Interface | Generated | Exported | Bytes | Prover seconds |
|---|---:|---:|---:|---:|
| Palette family closure | 19,255 | 13,223 | 123,382 | 0.032 |
| Backwards palette goodness | 10,659 | 7,750 | 72,202 | 0.033 |
| Reconstruct color from bits | 49,539 | 21,990 | 210,840 | 0.033 |
| XOR acts on bits | 7,421 | 3,482 | 32,805 | 0.017 |
| XOR cancellation | 1,278 | 886 | 8,508 | 0.018 |

These are global preparation certificates, not per-diagram cost. Fresh XOR
cancellation with all its prerequisites is 59,923 generated / 25,492 exported /
243,940 bytes. Both palette laws and the color algebra also pass cache-disabled
tests. The full finitary suite passes 141 fresh/reused challenges through both
checkers, including the selected raw paths. Preparation now explicitly proves
the four-color carrier constant before specialization, and closing appended
operator groups correctly releases each temporary syntax scope in reverse order.

The Boolean-to-ordinal bridge `diagram-decoded-codecs` is proved:
`roundBool(diagramColor_c(paths,bits)) = eq(diagramCodeColor(paths,bits),c)`.
It does **not** assert that the raw mask is rounded. Arbitrary interior bit
inputs are not promised to be propositions, whereas `diagramCodeBad` explicitly
requires rounded boundary bits. Thus a proof from a raw Boolean check to a
semantic coloring cannot simply erase `roundBool`. The remaining raw exclusion
contract needs a finite Boolean support/assignment argument (or an equivalent
proved algebraic bridge); treating every Boolean mask as a proposition would
be unsound. No stronger rounding hypothesis has been added to the interface.

## Finite Boolean support bridge (checked)

The support argument is now implemented, without assignment enumeration.
`booleanSupport(S,m)` says that m is nonzero and, for every b in S,
`m && b` is either zero or m. `finite-boolean-support` proves that every
nonzero initial mask has such a smaller support for a finite set S. Its
finite-set induction refines m to `ite(eq(m && b,0),m,m && b)` when adding b.
The theorem uses finitary axioms only.

Interpret b on that support as `beta(m,b) = eq(m && b,m)`. The checked laws
preserve conjunction, preserve complement when b is decided, and preserve
rounded inputs. Vanishing of a join is equivalent to vanishing of both
summands, without a decision hypothesis. `boolean-support.c` keeps these
generic facts separate from diagram code.

The diagram consumer now has these checked interfaces:

- `diagram-support-exists`: a nonzero mask has a smaller support deciding all
  bits read at the actual vertices of the decoded graph. `diagramSupportValues`
  is the union of two images of its finite vertex set. This also proves
  finiteness for arbitrary, possibly malformed, code data.
- `diagram-support-vertex`: membership of a decoded vertex retrieves both bit
  decisions from that single support theorem.
- `diagram-interior-support`: truth of the interior meet fold on the support
  is equivalent to the bounded universal edge test.
- `diagram-vanishing-folds`: the analogous universal vanishing equation for
  each of the four neighbor joins and for the collision join.
- `diagram-support-codecs`: the four raw color masks, interpreted on a deciding
  support, are exactly the equalities to the ordinal colors of
  `diagramSupportColor(paths,(support,bits))`.
- `diagram-support-edge`: a supported edge test gives distinct decoded colors.
- `diagram-support-boundary`: supported decoding preserves the original color
  when the two boundary bits are rounded.

Descriptors need not be independent: a path can overlap or be a prefix of
another. The witness will be a graph function assigning supported colors to
vertices, **not** a supposedly reconstructed tuple of independent input bits.

The decoded-coloring obligation is now checked: the supported function on
`diagramCodeVertices` has four-color range, is proper on the interior,
cross-boundary and cycle edges, and has the exact original ring trace.
`diagram-extension-exclusion` applies the extension witness and goodness laws.
For the Boolean failure mask, finite support yields such a coloring unless
the mask is zero; this proves the original unrounded implication. The compiler
uses this global theorem once, preserving its concrete application interface.
Cyclic trace reconstruction, seed soundness and palette transport remain.

Latest verification: `build/proof-dev/four-color-m2-workflow-verified/report.json`.
Continuation: 866,309 generated / 544,165 exported / 5,442,040 bytes;
fresh: 875,352 / 544,165 / 5,442,040; saved-result reuse: 6 / 4 / 40.
Measured prover wall times were 0.465 s, 0.416 s and 0.065 s respectively.
These include the existing mathematical prerequisites. The cache-disabled
target also checks after a separately checked cardinal/list preparation chain:
2,105,039 generated / 515,302 exported / 6,702,669 bytes
(`four-color-m2-raw-syntax3/report.json`). This is a robustness test, not a
like-for-like performance comparison with the ordinary path.
The four extension-compiler fixtures (wheel, two-interior, uneven-empty and
pentagon) pass both checkers, exact endpoints, and zero-call repeated use.

## Support verification and cost (2026-11-26)

Report: `build/proof-dev/four-color-m2-support-checked/report.json`.
All six groups below were checked in continuation from finitary axioms;
separate verify runs checked fresh construction and saved-result reuse.

| Group, in continuation order | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Support existence for decoded graph observations | 556,053 | 390,102 | 3,871,491 |
| Retrieve decisions at a vertex | 7,182 | 4,650 | 58,039 |
| Five vanishing fold equations | 71,830 | 41,332 | 539,333 |
| Interior meet interpretation | 9,865 | 6,838 | 88,249 |
| Supported edge inequality | 39,493 | 17,326 | 230,339 |
| Preserve boundary color | 6,160 | 3,581 | 44,891 |
| **Total** | **690,583** | **463,829** | **4,832,342** |

Summed prover wall time: 0.797 s. These are one-time library proofs, not
per-diagram or per-coloring applications. The first row includes substantial
pre-existing cardinal/finite-set induction preparation. Named exclusive
counts include 18,491 for finite-support existence, 692 for decoded vertex
finiteness, and 463 for its graph-observation support specialization; they
are not the row's inclusive costs or per-lemma exported costs.

All 123 finitary challenges pass fresh/reused replay through both checkers.
Selected raw (`--no-cache --no-recipes`) checks cover the new interfaces too.
For the three cardinal-dependent tests, only older cardinal/list prerequisites
are prepared before disabling recipes; the new support results are absent.
Cold recipe-disabled cardinal preparation still has a pre-existing named/raw
`natural` mismatch, which is not claimed fixed. A new raw fold mismatch was
fixed with a scoped natural-recursion boundary conversion. Color-codec
specialization now refolds its exact named output explicitly when raw
substitution expands it. No broad normalization or stronger assumptions were
introduced. Shared compiler replay and prefix reload also pass.

At that milestone the 24 palette equations remained assumptions. They have
since been replaced by the ordinary exclusion proofs documented above.

## New verification and cost (2026-11-26)

`four-color-m2-recurrence-verify` checks concatenation, compatibility cons,
all 96 observation cons cases, and weighted empty **after** the recurrences,
in fresh/continuation/reuse modes with both checkers:

| Continuation group | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Six concatenation laws | 423,064 | 274,664 | 2,711,840 |
| Four compatibility recurrences | 102,753 | 65,332 | 857,535 |
| 96 observation recurrences | 90,788 | 39,370 | 548,022 |
| Empty scan after named-run preparation | 2,749 | 1,810 | 22,048 |
| **Total** | **619,354** | **381,176** | **4,139,445** |

Fresh observation alone: 470,309 generated / 292,121 exported / 2,913,242
bytes, including recursion and list-map preparation. Saved-result reuse takes
6 calls / 4 exported steps. These are shared library costs, not charges per
configuration. The empty-after-run order test found and fixed a structural
assumption: the scan state may already be a named `diagramWeightedRun`
application. The proof now unfolds that one application explicitly.

`four-color-m2-codecs3` checks all four decoded color codecs fresh/reused:
25,202 fresh calls / 13,326 exported / 125,672 bytes. `four-color-m2-witness2`
checks witness introduction and exact-trace extension-to-goodness. In sequence:
40,800 calls / 28,126 exported / 261,827 bytes. The original normalized extension
lemma now specializes the exact-trace lemma rather than reproving its quantifier
argument. Recipe-disabled substitution is covered by the finitary regression.

The final combined continuation is `four-color-m2-current`: all eight groups
(concat, compatibility, observation, empty-after-run, decoded codecs, witness
introduction, exact-trace goodness and normalized goodness), **661,489 generated
/ 405,245 exported / 4,447,849 bytes**, 0.872 seconds summed prover wall time.
The 110-challenge finitary test passes, including fresh/reused and cache/recipe-
disabled paths. Shared multi-graph raw/pruned replay and byte-identical prefix
reload pass both checkers. Workspace remains 2.9 GB.

Tools helped expose binder transport and preparation-order errors without
unfolding whole recursion definitions. The main remaining friction is the
missing semantic witness/finite-Boolean interface, not computation throughput.

## Previous verification and cost

`build/proof-dev/four-color-m2-verify/report.json` checks all seven groups below
in continuation, fresh and saved-result reuse modes, with both checkers.
The continuation starts from finitary axioms and follows the listed order.
Costs include each certificate's local challenge construction. They are not
per-graph charges; shared preparation is loaded only once in a batch.

| Group | Generated | Exported | Bytes |
|---|---:|---:|---:|
| Empty neighbor/collision folds | 147,761 | 106,016 | 998,532 |
| Weighted scan empty | 219 | 169 | 2,232 |
| Four compatibility bases | 3,505 | 1,950 | 24,139 |
| 96 observation bases | 34,113 | 10,717 | 146,210 |
| Seven singleton folds | 176,035 | 99,211 | 1,286,787 |
| Seven cons folds | 107,601 | 64,906 | 851,742 |
| General bit-path cons | 9,967 | 6,911 | 88,766 |
| **Continuation certificates combined** | **479,201** | **289,880** | **3,398,408** |

Fresh all-cons proof: 397,350 generated / 261,727 exported / 2,580,233 bytes.
Fresh path-cons: 321,590 / 219,737 / 2,150,323 bytes. These overlap heavily with
recursion/list preparation and must not be added to the continuation totals.
The continuation generation took 0.431 CPU seconds (0.583 seconds summed wall
time) in this run. Each saved challenge reuses in six generated calls / four
exported steps. The separately checked model-definition equation takes 285
generated calls / 45 exported steps / 399 bytes from a fresh finitary base
(`build/proof-dev/four-color-m2-model`).

```sh
python3 tools/proof-dev.py four-color-finitary \
  diagram-fold-empty diagram-weighted-empty diagram-compatibility-empty \
  diagram-observation-empty diagram-fold-singleton diagram-fold-cons \
  diagram-path-cons --fragment finitary --mode verify --profile
make check-four-color-bit-path check-four-color-sharing check-four-color-prefix
```

The complete finitary suite passes 95 fresh/reused challenges with both checkers.
Prefix reload reproduces fresh proof bytes; checkpoint resumption passes with
fact-cache sizes 0, 4,096 and 262,144. Semantic input replay passes cf001, cf004
and cf219 with the reduced candidate inventory (nine assumptions instead of
twelve).

Path tests cover zero through 4,096 leaves, uneven trees, repeated values and two
assignments, and reject a wrong descriptor. They now contain zero path
admissions. Shared-batch checks exercise raw/pruned exports, repeated/reordered
sources and reflections. The ordinary proof tests are essential: experimental
prefix checking alone is not evidence that these laws avoid other admissions.

The bounded-induction and lazy theorem-getter interfaces were useful. Remaining
workflow friction is manual integration of exact admission inventory counts and
link dependencies when a formerly assumption-only test starts using the ordinary
library. No full-catalog run or large proof artifact is needed for these checks.
