# Catalog quizzes and partial-neighborhood matching (U4b)

Current implementation: [native consumers](NativeConsumers.md) are the default;
`--legacy` selects the older evaluator measured below. Conclusions and input
formats are preserved; the direct mode uses a fixed indexed-source interface.

This is a finite certificate interface, not yet an exclusion theorem for
minimal counterexamples. It supplies the missing matching data for U4's
reducibility leaves. Ordinary definitions use only the finitary fragment;
fixed evaluation schemas remain admitted in the isolated experiment.

## What the reference checks

The reference's [quiz.v](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/quiz.v)
separates validity on a configuration map from fitting an ambient map. A valid
quiz has two `QaskR` roots at opposite darts of an edge. Its traversal tests
each internal face exactly once and no boundary face. Fitting that quiz in
another suitable map gives the reference's non-injective preembedding.

[cfquiz.v](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/cfquiz.v)
compiles the configuration construction program into questions.
[redpart.v](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/redpart.v)
matches questions against a partial two-neighborhood, with range splitting.
The quiz tree is a search index; an explicit certificate need not reproduce
the whole index or trust its lookup result.

There are seven constructors: empty, arity only, L, R, LR, LL, RR. In particular,
`qstepR = node(edge x)`, not `edge(node x)` (the reference's introductory comment
and its definition differ here; we follow the definition). LL tests at
`edge(node(qstepL x))`, then continues from `qstepL(qstepL x)`.
Its test dart has the same face as `qstepL x`, but is not generally that dart.
RR tests at `qstepR x`, continuing from `qstepR(qstepR x)`.

## Checked source-map quiz

`definitions/four-color/quiz.{c,h}` defines the concrete check. Input:

```
C = (structuralData, rows, leftRoot, rightRoot)
row = (tag, arity, leftChild, rightChild, startDart, testDart)
```

Tuples are False-terminated; rows are ordinary lists. Tags 0..6 are the
constructors above. Empty questions are explicit nodes but test no face.

Checks include:

- Both roots exist, are distinct R nodes, and start at opposite edge darts.
- Each used child precedes its parent and has the correct start dart.
- Every non-root has exactly one parent, and roots have none. Combined with
  decreasing indices this excludes cycles, unused nodes and shared subtrees.
- Test darts are calculated from the map, and nonempty questions test an
  exact arity between 5 and 11.
- Each face has one test iff it is internal, otherwise zero. This checks both
  coverage and face simplicity, including the articulation constructors.
- The existing full structural checker verifies the supplied map, orbits,
  ring, kernel radius, contract and graph adapter data.

The output is `true = quizCheck C`, computed using **63 fixed evaluation
schemas**. There is no assumed `quizCheck` result, no generic checker-soundness
assumption in this mode, and no occurrence/reducibility assumption. The
generic connection from this finite representation to the abstract valid-quiz
and preembedding interface is still mathematical work.

`experiment/quiz-input.py` is an untrusted compiler adapted from `cfquiz.v`.
It finds a root and emits explicit dart witnesses. The checker uses their
actual contents; names such as `cf001` and file hashes are provenance, not
evidence. The eventual consumer must use the **same structural/map object**
as its configuration/reducibility proof, rather than identify maps by names.

## Checked exact-arity neighborhood match

`definitions/four-color/quiz-match.{c,h}` adds:

```
M = (C, hub, degreeBox, locations)
location = (kind, sector)
```

There is one location per question. Kinds 0..14 follow `redpart.v`:
nil; hub/hubl/hubr; hat/hatl/hatr; fan0l..3l; fan0r..3r.
The cyclic sector index replaces the reference's duplicated-list zipper.
Checked L/R transitions use exact spoke degrees when crossing a fan.
Reversed fan indexing on the left is explicit. Missing/unknown degrees return
zero and cannot pass a quiz arity test.

The check verifies location bounds, lengths, root edge correspondence, all
child transitions and every tested degree, as well as `quizCheck C`. It currently
supports spoke/spoke, hub/spoke and inner-spoke root edges (described below). This is a sufficient,
deliberately incomplete matcher: no top-arity guesses, range popping, or
reflection/rotation identification is imported without checking.

Its output `true = quizMatchCheck M` uses **65 fixed evaluation schemas**.
It does **not** assert that the matched configuration is reducible or that the
part cannot occur. Transport from these symbolic locations to the actual
map observations is a separate, still-unproved global lemma.

The formerly open branch of the first hubcap's site-2 bound <=5 has a match
with **cf001**. Starting from the first hubcap part, hats 2 and 3 are additionally
fixed to degree 5. The quiz roots are `(Zhatl,1)` and `(Zhubr,1)`, where sectors
are zero-based. This was the initial standalone regression; the full bound
has since been assembled as described under Consumer integration.

## Verification and costs

```
make -j2 check-four-color-quiz check-four-color-quiz-match
python3 prover/four-color/experiment/quiz-replay.py \
  --output build/four-color/NEW-QUIZ-BATCH
python3 prover/four-color/experiment/quiz-replay.py --all \
  --output build/four-color/NEW-QUIZ-CATALOG
python3 prover/four-color/experiment/quiz-replay.py --match --names first-leaf \
  --output build/four-color/NEW-QUIZ-MATCH
```

The default batch cf001/cf003/cf006/cf219 has **4,535,853 generated calls,
2,882,654 exported steps, 34,288,651 bytes**, 1.82 s generation and 448,900 KiB
peak RSS. Both checkers pass. This includes full structural verification;
the named quiz operations account for 123,549 exclusive generated calls,
excluding shared list/Boolean operations. It is not a standalone incremental
quiz cost. Report: `build/four-color/quiz-batch-v1/summary.json`.

The first cf001 match has **546,009 generated calls, 360,219 exported steps,
3,761,133 bytes**, 0.21 s. Compared with the same cf001 quiz/structure check,
matching adds **9,467 generated calls and 6,752 exported steps**. Report:
`build/four-color/quiz-match-first-v1/summary.json`.
The matching baseline is `build/four-color/quiz-cf001-v1/summary.json`;
the byte difference is **71,179**.

Historical legacy run: all **633 catalog quizzes passed both checkers**, one fresh recording per
graph. Aggregate: **1,179,004,458 generated calls / 788,252,176 exported steps /
9,296,945,929 bytes**, 487.69 s recorded generation, 489.99 CPU seconds in the
export processes, 41.18 and 40.08 CPU seconds in the two checkers. Maximum
RSS was 290,292 KiB; maximum used theorem space 515,344 slots. Report:
`build/four-color/quiz-catalog-v1/summary.json`. All large artifacts were deleted.
This includes the existing full structural checks 633 times, and does not
measure their incremental cost when already available in a shared recording.

The current native backend also checks all 633 identical inputs, using
**220,336,187 generated calls / 180,709,172 exported steps / 1,973,249,008 bytes**.
See [NativeConsumers.md](NativeConsumers.md) for resource totals, source sharing
and the exact admitted interface. The older measurements above are retained as
baselines, not current costs.

Offline tests cover all seven constructors, 16 corrupt quiz witnesses and
11 corrupt matches. Articulation and three-fan self-matches (including cf472
and cf473) also undergo a direct permutation audit, separate from the symbolic
navigation tables. Reflected cf111/cf472/cf473 are independently checked as actual
maps; tests also reject replacing the reflected source with the original.
Those host audits are
tests, not imported evidence. Both replay checkers verify every positive case.
The bounded full-catalog driver checks one graph per recording and immediately
deletes its dump and proof. Aggregate totals consequently include repeated
library preparation and are not a shared-catalog size estimate.

## Consumer integration

The producer also supports `quiz-input.py --mirror` (or
`prepare(...,mirror=True)`). It constructs `F'=F^-1`, `N'=E N^-1 E`, leaves
the edge involution unchanged, and uses `E(reverse(ring))` for the boundary
node. Face sets, graph labels and contraction edges are preserved; orientation
and ring order change. Questions are reflected using the reference's `flipqz`,
then their traversal is checked against these actual new permutations.
Structural witnesses are regenerated. Neither a metadata flag nor a source
name certifies this transformation. The guarded consumer requires exclusion
of the reflected source itself; deriving it from the original coloring proof
still needs the mathematical reflection/encoding connection.

Both orientations of all 633 entries were prepared by the host search for the
fifth bound, but only the 13 selected oriented sources were used in that bound's
kernel certificate. This is not a claim that all 633 reflected quizzes were
independently replayed. Offline mirrored fixtures also cover LL/RR and fans.

[GuardedBounds.md](GuardedBounds.md) now implements the guarded DAG integration,
conditional vector/map theorems, and complementary-range splits. The cf001
leaf closes the full site-2 <=5 and sites-1+3 <=7 numerical bounds, retaining
actual configuration exclusions as premises. Reflected configurations close
the entire fifth first-hubcap bound; all five premises are now checked. Generic
geometric transport is admitted separately, not proved.

The following describes the integration obligations; items 1 and 3 are now
implemented by that module. The hard mathematics in item 2 remains deferred,
and item 5 still has incomplete coverage beyond the first hubcap.

1. Add a guarded local-bound DAG variant, retaining the existing unconditional
   degree-vector theorem unchanged. A forbidden matching part is a premise
   until its exclusion is justified, not a new unconditional arithmetic leaf.
2. Connect a checked match to the existing preembedding/occurrence definitions
   under the exact map hypotheses. Connect the same configuration's coloring
   certificate to exclusion in a minimal counterexample. These are fixed
   mathematical schemas in the present experimental phase, not per-case facts.
3. Assemble the complete site-2 <=5 bound using the cf001 matched branch.
4. Add complementary range coverage where an exact-arity match is insufficient;
   certify every branch before accepting the enclosing reducibility leaf.
5. [The first hubcap's count-to-score assembly](HubcapAssembly.md) is checked
   under fixed mathematical schemas. U5 presentation coverage and U6 remain;
   other hubcaps' local premises have not yet been checked.

No part of this work turns `diagramCodeBad`, a file name, or an untrusted
`redp=true` into an occurrence-exclusion theorem.

## Inner edges and rotated triangles

The matcher now also permits kinds 15..19. Write `E,N,F` for edge, node
and face permutations (composition right-to-left), and put
`x = F^sector(anchor)`, `j = kind-13`, `y = F^j(N(x))`.
The previous sector's spoke must have exact degree `d`, with
`5 <= d <= 8` and `2 <= j <= d-2`. Then:

- `arity(y) = d`;
- `E(y)` is `(Zhat,sector)` when `j=d-2`, otherwise
  `(Zfan(j-2)r,sector)`;
- `qstepR(y)` is location `(d-j+4,sector)` (Zhatr or a left fan).

These are extra **R-root positions**, not a general navigation extension.
L on these kinds is unsupported. Valid source quizzes have R roots, and none
of the old transitions produces a new kind, so a successful match never relies
on an unsupported nonempty traversal. All bounds, exact degrees, root partners,
and child transitions are checked. Quiz-match definitions are versioned `.v2`.
The fixed geometric transport interface must ultimately prove these identities;
it remains admitted, as before. No per-root or per-graph admission was added.
Direct permutation tests cover all five new kinds and degrees 5..8.

`quiz-input.py:rotated_quizzes` supplies alternative rootings of the central
triangle following `quiztree.v:store_qz/quiz3/fitqz_rot`. Every alternative uses
the **same source-map object** and receives a new checked traversal and exact
kernel-face coverage proof. No rotation-equivalence assumption is needed.
Empty LR branches are simplified before serialization. The producer prepares
4,922 alternatives across the two orientations of the catalog; only selected
alternatives enter the certificate. A host audit of all alternatives verified
source coverage, but this is not a kernel check of the entire set.

`QuizCatalog` indexes root arity pairs once. It preserves catalog order and tries
old root positions throughout the catalog before new inner edges. This avoids
introducing additional source objects when a reusable old match exists. Index
selection is untrusted; selected witnesses still undergo the same kernel checks.
The line-288 proposal comparison is byte-identical, taking 20.68 s with linear
search versus 6.24 s indexed (catalog construction excluded).

The offline regressions include the cf002/mirror inner-edge match and a rotated
cf005 match from the formerly failing line-290 bounds. Eleven match cases pass
both checkers in both backends, with 15 rejected mutations; the source-quiz
suite checks 15 traversals including rotations and rejects 17 mutations.
See [TypedRefinements.md](TypedRefinements.md) for their enclosing checked proof.
