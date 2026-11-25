# Scoped presentation certificates

Current default: [native component replay](NativeConsumers.md#native-component-assembly).
`--legacy` selects the historical evaluator used by the measurements below.
The checked semantic contracts are unchanged; current cost comparisons are in
[NativeConsumers.md](NativeConsumers.md).

This extends [presentation subtrees](PresentationCertificates.md) with the
reference's two-part invariant and scoped labels. Definitions are finitary;
ordinary axioms are unchanged. The experiment still admits a fixed generic
soundness schema, not concrete branch facts. This is algorithmic certificate
coverage, not a completed proof of unavoidability.

## Semantic contract

Fix a hub degree n. A valid hub is a dart in a minimal-counterexample map,
with face arity n and positive discharge charge. Define:

- `successful(B,n)`: no valid hub fits degree box B.
- `forced((B,P),n)`: every valid hub fitting B also fits P.
- A node with base B, concrete box P and available labels Gamma means
  `success(Gamma) -> forced((B,P),n) -> successful(P,n)`.

A label denotes the **base** of its referenced node, not its concrete box.
These predicates are defined in `definitions/four-color/presentation-scope.c`,
including the intermediate node claim. They quantify actual maps/darts, not
only a finite observation sample.

The final conclusion keeps all actual configuration exclusions and states
`forced((rootBase,rootBox),n) -> successful(rootBase,n)`. The root has no open
labels. In ordinary closed trials rootBase=rootBox, so the forced predicate
is reflexive; for a broader base it is a genuine, explicit hypothesis. No
broader-base result is published unconditionally.

## Finite certificate

`P=(hub,rootPart,nodes,hubcaps,matches,rootBase)` is a False-terminated tuple.
Each postorder node is `(box,kind,pivot,first,second,base,labels)`.
Both boxes have length 5*hub. Label lists contain normalized node indices
strictly smaller than the current node index. The last node is the root;
its concrete box must decode rootPart, its base must equal rootBase, and its
labels must be empty.

| Kind | Check |
|---|---|
| 0 / 2 | Existing hubcap / quiz-match terminal, including actual component proof |
| 1 | Scoped split, described below |
| 3 | Box is contained in the base of an available label |
| 4 | Rotate box by a checked number of whole sectors, then contain it in an available label's base |
| 5 | Validate a supplied typed source part decoding to box; compute its constructor-aware mirror, rotate by whole sectors, then check label containment |
| 6 / 7 | Rotation / mirror reuse of an earlier **closed** node: its labels must be empty and its base equal its concrete box |
| 8 | [Typed reference split](TypedRefinements.md), including constructor changes and exact base fallback |

For kinds 3–5 the reference is an offset in this node's label list. For kinds
6–7 it is a direct earlier node index; a node with an open forced-base
hypothesis cannot be used this way. Rotation/mirror pivot data is
`(reference,rotatedBox,sectorShift,typedSource)`; the source is only used for
mirroring. Rotations include zero and a full turn, reject shifts beyond the
hub size, and use the existing exact U2 rotation checker. Mirroring uses
`dischargeMirror`, not reversal of the flattened box: hats move to neighboring
sectors and fan order depends on the constructor.

A split pivot is `(cell,cut,firstHigh,otherBase)`. Both child indices precede
the parent. The two concrete boxes must be the exact <=cut and >cut
intersections, in the specified proof order. The first child's base and
otherBase must similarly split the parent's base. The first child's labels
are exactly Gamma. The second child's base equals the parent's base, and its
labels are exactly `cons(firstChild,Gamma)`. Both low-first and high-first
orders are supported. Missing, added, self-referential or escaped labels are
rejected by computations that produce kernel equations.

The original kind-1 producer uses flat spoke/hat splits. Kind 8 now handles
reference typed splits, including fans; see [TypedRefinements.md](TypedRefinements.md).
Splitting one inactive flattened cell alone is not a faithful transcription.

## Why the split rule is valid

Assume Gamma and forced(B,P). Write A for the first branch's degree condition.
The first child has base B-and-A and concrete box P-and-A. Forced(B,P)
therefore supplies its forced predicate, so its claim proves successful(P-and-A).
Together with the same forced predicate, this proves successful(B-and-A).
That is the newly available label in the second child.

For every valid hub fitting B, the first label now rules out A, while the
parent forced predicate gives P. Thus forced(B,P-and-not-A) holds. Apply the
second child under its exactly checked label list to obtain
successful(P-and-not-A). Exact complementarity then proves successful(P).
Finally forced(B,P) yields successful(B).

Terminal claims ignore the forced hypothesis because the checked hubcap/match
already excludes their concrete box. Label reuse uses its explicitly assumed
successful base. Closed-node reuse uses the earlier claim with empty Gamma and
reflexive forced(P,P). Rotation transports the dart around the same hub;
mirroring additionally transports to the mirrored minimal map. Preservation
of valid hubs and fits is part of the deferred generic mathematical proof,
never asserted separately for an input instance.

## Reference consumer and regression boundary

`presentation-scope-input.py` scopes the three-hubcap subtree in reference
high-first order. Its `first_similar` producer then appends the actual first
`Similar to *L6_1[4]` from `present7.v`: s[5]<=7, s[6]>7 after L6_1 was closed.
It computes the mirrored typed part, rotates by four sectors and checks its
containment in the previously established L6_1 box. L6_1 has a closed concrete
proof here; later labels need the more general scoped mechanism above.
This closes that Similar branch, not its entire enclosing right subtree.

The offline fixture exercises a genuinely broader base: the first child's
base only restricts hat1, while its concrete box contains many more conditions.
The sibling can reuse the rotated base but cannot reuse the concrete box.
Separate fixtures check mirror fan/hat handling and reuse of closed proofs.
Every accepted fixture is independently replayed; malformed scope, branch,
rotation, mirror and closed-reference variants must fail.

```
make -j2 check-four-color-presentation-scope
python3 prover/four-color/experiment/presentation-replay.py \
  --scoped --three-hubcaps --output build/four-color/NEW-SCOPED-SUBTREE
python3 prover/four-color/experiment/presentation-replay.py \
  --first-similar --output build/four-color/NEW-SIMILAR
```

The same bounded evaluator/component recipes are used; no second proof engine
or per-label admissions are introduced. There are 181 fixed schemas, four more
than the unscoped experiment: two recurrence equations each for the label and
scoped-node folds. The final generic implication now expresses scoped
presentation soundness. Other mathematical implications are unchanged.

## Checked costs

All runs start fresh from the same ordinary foundation and fixed experimental
schema families; raw streaming avoids retaining a large optimization graph.
The following reports remain under `build/four-color/`; dumps/proofs were
removed after both checkers passed.

| Report | Generated calls | Raw exported steps | Certificate bytes |
|---|---:|---:|---:|
| `presentation-s4-v3` (unscoped baseline) | 52,502,382 | 52,502,388 | 798,120,014 |
| `presentation-scoped-three-v1` | 52,524,912 | 52,524,918 | 798,541,404 |
| `presentation-first-similar-v1` | 52,567,202 | 52,567,208 | 799,198,571 |

Scope tracking adds 22,530 generated calls (0.043%) and 421,390 bytes to the
same three-hubcap computation. Adding the actual Similar branch costs another
42,290 generated calls / 657,167 bytes net. These are whole-certificate deltas,
including changed sharing with subsequent computations, not exclusive costs
of an isolated mathematical lemma. Hubcap component facts are reused; none of
the seventeen local bounds is proved again for Similar.

The scoped subtree took 10.41 s; the complete Similar trial took 10.10 s
(timing variation, not a claimed speedup). The latter used 8,321,496 theorem
slots and peaked at 1,137,492 KiB RSS. Kernel checking took 2.51 s and independent
checking 2.36 s. Limits remain 1.5 GiB address space, 1 GiB per output file and
30 seconds per subprocess. Workspace after removing artifacts: about 2.3 GB.

The offline suite independently checks eight cases (including raw/optimized
export and repeated-input reuse), rejecting 31 invalid scopes/transforms.
The unscoped presentation and hubcap assembly regressions also pass. Logs:
`build/four-color/presentation-scope-final-tests.log`.

The useful infrastructure was the existing interval checker, constructor-aware
mirror and shared component recipes: no new per-shape schema or repeated hubcap
proof was needed. The reference inspection exposed the real semantic pitfall,
namely confusing a scoped base with an independently successful concrete box.
Keeping these as separate checked reference kinds made the distinction testable.

## Remaining algorithmic coverage

Typed refinements and the exact `good_split` base fallback are now implemented;
see [TypedRefinements.md](TypedRefinements.md). The full presentation importer
still needs complete leaf witnesses and connected label/component replay. The
original flat-box kind-1 rule remains valid, but the typed importer uses kind 8
and does not silently identify different reference bases.
