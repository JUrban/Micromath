# M3–M7 work packages and effort estimate

Planning baseline: 2026-11-26, after the semantic-interface redesign.
This supplements [MathematicalPlan.md](MathematicalPlan.md); it does not change
its mathematical targets or mark any new theorem proved. IDs M3.1, M3.2, …
are stable task names for subsequent work.

## What the estimates mean

A **development stretch** is a focused cycle of argument/contract preparation,
implementation of one consumer-facing lemma or a closely related family,
fresh and independent checking, and a kernel-cost review. It is not a clock
hour, model turn, or token budget. A stretch may span continuations. There is
not enough measured throughput to give a credible calendar or token forecast.
Ranges below include routine helper work and local integration, assuming the
stated prerequisites have been proved. They are judgment ranges, not statistical
confidence intervals; an underspecified or false admission can invalidate them.
M4–M6 have appreciably lower confidence than M3 and the logical parts of M7.

Each numbered row is a bounded **consumer obligation**, not a promised one-turn
proof. At a risky row, first identify its supporting lemmas and check them
against the reference. If they form another substantial chain, split that row
into lettered substeps before implementation. Do not quietly leave the consumer
open and call the row complete. Contract-only audits are explicitly labeled.

These estimates exclude M8 (Euler-positive-charge and final finitary closure),
M9 (drawing transport), full-catalog server replay and recovery from unrelated
repository failures. Kernel certificate size cannot honestly be forecast from
these effort units: profile the first checked instance of each reusable family.

## Estimated total

Historical estimate from 2026-11-26: the M4 and M5 rows and combined total
below are not current remaining-work estimates. M4 is now complete. The M5
audit on 2026-11-28 exposes small finite Birkhoff checks and substantial patch
extraction, and replaces its coarse schedule with [31 packages](M5-Sol.md).
No new stretch forecast is claimed until those contract gates are resolved.

These are whole-stage estimates, including work already completed in M3.1
and the checked portion of M3.2; they are not estimates of remaining work alone.

| Milestone | Work packages | Development stretches | Main uncertainty |
|---|---:|---:|---|
| M3 — Compiled matching and flip semantics | 11 | 12–21 | Weighted folds and matching reindexing |
| M4 — Finite maps, surgery and patch soundness | 12 (two split) | 16–29 | Euler/separation and deletion interfaces |
| M5 — Minimal maps and exterior Kempe closure | 11 | 14–24 | Perimeter surgery and uniform matching quantifiers |
| M6 — Contraction and configuration exclusion | 9 | 13–21 | Contraction eligibility, sparsity and triads |
| M7 — Discharging and direct presentation rules | 12 | 14–23 | Rule occurrence and typed fan geometry |
| **Total** | **55 (two split)** | **69–118** | **Largest risk is M4–M6** |

The upper end is not a guarantee. Re-estimate after M3.5, M3.10, M4.1, M4.8,
and M6.1, when the major remaining interfaces become concrete. In particular,
the contract audit M4.1 should precede substantial map development, and the
M6.1 contraction audit can be started as soon as its definitions are understood.
A useful early stop is an explicit report of a missing hypothesis or required
planar lemma, rather than an optimistic promise of final assembly.

## Execution order and proof-size discipline

Proceed with M3.1–M3.6 and then the matching branch M3.7–M3.11. Audit M4.1
early; M4 and M7.1/M7.7 do not need completed M3. M5.1–M5.3 can start as
soon as their map prerequisites are ready. M7 can advance while M5/M6 are
unfinished: its conclusions retain configuration exclusions as premises. M6
finally joins computed goodness, exterior closure and contraction correctness.
The dependency DAG records these as contract nodes, without invented theorem
registrations or manually assigned proof status.

Keep shared raw Boolean algebra and program recipes; prove interpretation once.
Derive native constructor/application equations from global mathematical facts,
then keep them folded in generated proofs. Separate named background costs from
per-cover/per-graph work. A proof-size regression from repeated interpretation
is a design problem to fix, not an unavoidable cost of removing admissions.
Every integration item includes fresh/continuation/reuse checking, constructor
coverage, and before/after generated calls, exported steps/bytes, slots and memory.
Do not regenerate the whole server certificate during these local steps.

## M3 — Compiled matching and flip semantics

### M3.1

**Rounded Boolean AND folds.** Prove roundBool(raw finite AND fold) equals bounded universal quantification, with empty/cons/concat laws. Keep the fold unrounded and allow an arbitrary, unrounded predicate.

Implemented and independently checked (2026-11-26): seven generic list/prefix
laws, documented in [the list library](../lists/README.md#raw-boolean-conjunction-folds).
The constructor laws on nonempty lists are rounded equations; the raw prefix
successor and raw empty equations are available separately. No hypothesis
requires predicate values to be rounded. Report:
`build/proof-dev/m3-and-fold-verified/report.json`.

Prerequisites: existing ordinary finitary library (plus the completed M1/M2 interfaces when used). Estimate: **1–2 stretches**.

### M3.2

**Rounded Boolean OR folds.** Prove the existential counterpart and the finite enumeration/reindexing law needed by the current weighted matching factor. Reuse the choice-enumeration library; do not hide this retained dependency behind the new semantic interface.

Implemented and independently checked (2026-11-26): `natural-or-fold-zero`,
`natural-or-fold-successor`, `natural-or-fold-round`, `list-or-fold-round`;
OR is defined by duality, and the new `quant_bounded_duality` is a proved
global recipe, without roundedness assumptions. Also checked in the cardinal
library: `finite-ordinal-cardinality`, `finite-choice-length`, and
`finite-choice-enumeration`. The latter proves the actual enumeration graph
on `natCard(A)` is a bijection onto finite `A`; it does not substitute an
unrelated chosen list enumeration.

The consumer `finite-choice-or-fold-round` reindexes the OR prefix over
`choiceEnumeration(A,i)` as an existential over `A`, under `finite(A)`.
The shared `set_exists_image` recipe proves existential transport through an image:
`exists(x in image(D,F). P(x)) = exists(i in D. P(F(i)))`.
It uses the existing image membership witness, followed by
`fun_graph_range` and the proved enumeration-image equation. This avoids
unfolding the enumeration recursion or rechecking each enumerated object.
The fold statements retain arbitrary, unrounded predicate values.
`natural-or-fold-recursion` proves the exact raw equation between the dual
fold and the compiler's direct OR recursion. Its induction is prepared once;
`finite-choice-or-fold-recursion-round` gives the final native recursion
interpretation without requiring a per-matching induction or conversion.
All three new interfaces passed fresh/continuation/reuse and both checkers.
Reports: `build/proof-dev/m3-choice-fold3/report.json`,
`build/proof-dev/m3-or-recursion2/report.json`, and
`build/proof-dev/m3-native-choice-fold2/report.json`.
The native endpoint's standalone export has 406,255 steps / 4,043,729 bytes,
including shared recursion, cardinality and fold preparation. Its own builder
uses 2,493 calls; this is a global theorem, not per-enumerated-element work.

Prerequisites: M3.1. Estimate: **1–2 stretches**.

### M3.3

**Mask and port constructor interfaces.** Discharge the remaining list normalization, mask validity, code head/tail/append and mask-port access laws through existing list/function interfaces. Retain their exact native equations.

**Complete.** Fourteen native constructor admissions have been replaced by
ordinary finitary proofs: binary-mask empty/zero/one, normalization
empty/cons/concat, code head/tail empty/cons, code append empty/cons, and
mask-port empty/successor. `mask-laws.c` supplies on-demand native getters;
`sufficient-flips.cpp` builds them after recording starts and keeps the exact
application equations used by the computational loop. Repeated graphs reuse
the named results.

The new general list interfaces are `list-cons-concat`,
`list-tail-bounded-value`, `list-graph-shape`, and `list-graph-cons`.
`fun_graph_congruence` belongs to the set-function library. Mask-port cons uses
these interfaces and the shared chord-row shift theorem, rather than scanning
or unfolding a concrete mask. Code append preserves its arbitrary right tail
on empty input; it is not silently replaced by normalized concatenation.

All new equations passed fresh/continuation/reuse with both checkers; the full
79-law list regression also passed. See the M3.3 entry in
[ContinuationHistory.md](ContinuationHistory.md) for reports and costs.
The mask-port cons builder owns 4,647 generated calls; its standalone
certificate has 240,261 steps / 2,356,726 bytes including shared background.
The integrated wheel uses 81,876 calls to prepare all fourteen native rules
with its already-loaded prerequisites. Subsequent graphs require zero calls
for these getters. Core admissions are now **139**, sparse semantic **149**.

Prerequisites: existing ordinary finitary library (plus the completed M1/M2 interfaces when used). Estimate: **1 stretch**.

### M3.4

**Semantic mask-action recurrence.** Prove empty/cons action equations by separating active and inactive heads and updating active-port rank. Include short masks, malformed lists, invalid letters and the copy-input convention.

Prerequisites: M3.3. Estimate: **1–2 stretches**.

Checked and complete. Reusable infrastructure:

- `natural-filter-valid`: the cardinal of a selected natural prefix is natural.
  It retains the finiteness half of the existing count induction instead of
  repeating induction.
- `natural-filter-shift`: split a predicate count into its first test and
  shifted tail. Conditional increments commute; no four-case predicate split.
- `natural-filter-restrict`: rank in a selected ambient set equals the count
  on the restricted natural prefix.
- `list-prefix-count-cons` and `list-prefix-rank-cons`: specialize these facts
  to list elements, with one reusable predicate/binder interface.
- `color-mask-action-empty` and `color-mask-action-shape`: all eighteen actions
  preserve empty words and produce lists of the input length.
- `color-mask-action-cons`: all eighteen full head/tail recurrences, including
  invalid letters, malformed list inputs and exhausted masks.

All passed fresh/continuation/reuse with both checkers. The rank law's fresh
export is 383,107 steps / 3,808,379 bytes including shared cardinality/recursion;
its builder owns 1,966 calls. Action bases together export 31,515 steps /
293,390 bytes in continuation. Reports: `m3-list-rank`, `m3-action-bases3` in
`build/proof-dev`. No additional experimental admission was removed here.

The final consumer for `w=cons(a,l)` writes the output head using the bounded
mask head, and the tail as `ite(active(a), action(l,tail(mask)), action(l,mask))`.
Use `list-graph-cons` to expose the two parts, the rank recurrence for the
tail's index shift, and bounded lookup to handle exhausted masks. Active means
nonzero color unequal to the direction; invalid letters are copied. Do not
silently require a valid mask or a valid input word. Its ordinary builder is
in `mask-action.c`. `m3-action-cons3` passed fresh/continuation/reuse with both
checkers: 838,535 exported steps / 8,423,905 bytes, 1,553,696 fresh calls,
0.76 CPU seconds including the cardinal/recursion background. The full
207-result finitary regression also passed. Fresh own builder work is 950,004
calls across all eighteen instances, including unnamed context preparation;
this is fixed library work, never repeated for concrete colorings.

### M3.5

**Compiled flip equals semantic action.** Use the program recurrence to prove run(word,maskProgram(mask)) equals maskAction(word,mask). Derive the direction/palette instances and the 54 mask-program constructor interfaces once.

Prerequisites: M3.4, program-equations. Estimate: **1–2 stretches**.

**Complete and independently checked.** All **54 native constructor admissions have been removed**.
`color-mask-program-empty` proves eighteen empty cases; the shared
`color-mask-program-cons` has arbitrary mask heads and arbitrary row templates.
`color-mask-program-bits` checks all thirty-six bit specializations. Three
reverse-index laws feed the generic recurrence. All passed fresh/continuation/
reuse and both checkers; getters in `mask-program.c` supply the compiler's exact
native equations once after recording begins. Shared subsequent graphs reuse
these named results. No per-mask semantic conversion enters the hot loop.

Reports: `m3-reverse-index6`, `m3-program-cons3`, `m3-program-bits2` in
`build/proof-dev`. The generic recurrence owns 5,711 fresh calls; its standalone
certificate exports 453,488 steps / 4,520,370 bytes including background.
All bit instances together export 459,605 / 4,582,808 bytes from bare finitary
axioms. The integrated wheel shrank by 11,912 exported steps; generated calls
rose by 44,745, with identical native constructor application costs.
The full 222-result finitary regression now passes. `color-mask-program-action`
proves all eighteen unconditional run/action equalities, using structural list
induction with the mask universally quantified. Invalid letters are copied;
short, empty, and malformed masks require no extra hypotheses. The shared
emit/advance laws use the four cached transition rows, not recursion unfolding.
An empty-tail equality handles exhaustion in the advance law. Normalization
of runs and actions uses binder congruence, without an additional induction.

Fresh/continuation/reuse and both checkers passed in
`build/proof-dev/m3-program-action3/report.json`: 1,112,434 exported steps /
11,216,761 bytes including shared library preparation; fresh 2,263,146 calls /
1.102 CPU seconds. The eighteen induction builders own 91,678 calls in total.
The integrated individual-clause wheel remains exactly 993,020 steps /
10,046,191 bytes; generation is 21 calls lower. Extension fixtures, reuse and
the fixed admission audit also pass. No per-boundary conversion was added.

Dependency order within M3.5: the reverse-index laws, recursion comparison,
generic constructor, bit specializations, normalization, emit/advance and
run/action equations are checked. The list induction quantifies the mask in
its induction hypothesis.
Deriving constructors does not depend on run/action equality.
For natural n and i in n the required index equations are
`rev(succ(n),n)=0`, `rev(succ(n),i)=succ(rev(n,i))`, and `rev(n,i) in n`.
The generic constructor has arbitrary mask head and templates; direction/
palette tables are specializations, not separate inductions.

### M3.6

**Count and predecessor interfaces.** Discharge the 48 count and 24 predecessor interfaces from shared scan/rank laws and semantic action. Establish the rounded quantified predecessor view. Do not prove validity separately for every concrete boundary.

**Predecessor half complete and integrated (2026-11-26).** All 24 empty,
concatenation and palette rows now come from ordinary finitary getters in
`predecessor-laws.h`. `color-predecessors-round` is the rounded quantified
interpretation; the constructor equations themselves retain raw conjunctions.
Palette table inequality projects a single differing row, proved once per
table pair; M3.5 supplies the run/action equation. Both checkers accept the
fresh/continuation/reuse chain in `build/proof-dev/m3-predecessors-verified`.
No hot application was added. Native getter reuse does zero kernel work on
later graphs. Core experimental admissions fell from 85 to 61.

**Zero-length half completed and integrated (2026-11-26).** All 24 zero-length
rows now specialize `color-count-zero-length`; core inventory 61 -> 37.
`color-count-zero-ticks` independently checks all rows together, including both
active-tick shapes and all direction/XOR values. Shared trace-XOR head/closure
and active-count cons laws are checked too. `list-filter-count-cons` supplies
the full-length natural-count equation without another induction.

**Positive-length half completed and integrated (2026-11-27).** All 24
positive-length rows now specialize a shared semantic head decomposition and
72 fixed-head count equations. The decomposition uses nonzero support,
length, active cardinality and trace XOR; it does not rewalk concrete words.
XOR target transport follows cancellation and closedness once, rather than
enumerating triples. Natural successor cancellation handles both tick shapes.
The compiler retains exactly the original native endpoints.

Core inventory is now **13**, sparse semantic prefix **23**. All 48 count
and 24 predecessor rows are proved. Fresh/continuation/reuse and both checkers:
`build/proof-dev/m3-count-positive-native2`. Standalone positive rows export
482,595 steps / 4,825,558 bytes including background. On the same individual
wheel, replacing these last 24 assumptions adds 52,234 exported steps /
539,710 bytes in shared preparation. The 25 count applications still take
558 calls. Cross-graph preparation reuse remains zero-call; prefix reload
reproduces the fresh proof byte-for-byte. All 245 finitary challenges pass.
**M3.6 is complete.** See history for the full measurements and tests.

The actual compiler uses `listConcat` for predecessor moves; `colorCodeAppend`
belongs to matching-code assembly. Keep these consumers distinct.

Prerequisites: M3.1, M3.5, colors-traces-extensions. Estimate: **1–2 stretches**.

### M3.7

**Order-preserving matching transport.** Transport matching and invariant-selection predicates along an order-preserving bijection of finite carriers. Specialize to the shifts that relabel open chord intervals to initial segments; reuse the proved restriction/evenness theorems.

**Complete (2026-11-27).** `graphConjugate(f,m)` is a defined function on
image(f), evaluated by the shared function-library conjugation law.
`matching-transport` and `matching-inverse-transport` preserve noncrossing
matchings through an order isomorphism in either direction. These general
statements do not need finiteness or ordinal hypotheses. The companion
`matching-selection-transport` equates invariance with invariance of the
pulled-back mask; no subset condition on the target mask is required.

`naturalShift(n,k)` is the totalized function i -> toNat(k)+i on toNat(n).
The arithmetic theorem `natural-shift-properties` proves its exact domain,
range [k,k+n), injectivity and order preservation, reusing existing addition
laws. `matching-shift-transport` is the checked consumer taking a matching
on this translated interval back to its initial segment. This includes empty
intervals. M3.8 supplies the endpoint equations for offsets 1 and j+1 when
applying it to the actual first-chord restrictions; that decomposition remains
open. See [exact contracts](MatchingTransport.md).

Fresh/continuation/reuse and both checkers:
`build/proof-dev/m3-shift-transport2` (262,995 exported steps / 2,586,159 bytes,
including shared arithmetic/recursion). The interval matching wrapper owns
3,253 calls. All 252 finitary four-color and 135 arithmetic challenges pass
the regressions. No experimental assumption was added or removed in M3.7;
the remaining core count stays 13. Detailed costs are in history.

Prerequisites: existing ordinary finitary library (plus the completed M1/M2 interfaces when used). Estimate: **1–2 stretches**.

### M3.8

**First-chord decomposition and reconstruction.** Upgrade matching-first-split to relabeled inside/outside matchings, and prove the converse construction. Cover empty intervals and adjacent endpoints; expose only uniqueness used by the polynomial recurrence.

Completed and independently checked, 2026-11-27:

- `matching-first-decomposition` supplies paired natural sizes a,b with
  j=1+a, n=(j+1)+b and the two restricted, relabeled matchings.
- `matching-first-reconstruction` glues matchings on the original intervals
  (0,j) and [j+1,n), adding the chord 0--j. It allows empty intervals.
- `matching-shift-forward` complements the inverse interval adapter from M3.7.
- Reusable `matching-disjoint-union`, `matching-separated-union`,
  `matching-single-chord` and `matching-enclosed-union` discharge the geometry
  without enumerating ports. Ordinary set/function lemmas provide disjoint
  function union, union projections, positive ordinal tails and separation
  from an ordinal difference.

`matching-pair-reconstruction` now composes the two forward shifts with that
construction. `matching-first-round-trip` strengthens the paired decomposition
with exact recovery of the original graph. General conjugation round-trip and
restriction-union/full/singleton laws live in the function library. No extra
enumeration or unnecessary uniqueness theorem was introduced. Exact contracts:
[MatchingTransport.md](MatchingTransport.md).

The checked continuation chain (`m3-decomposition-chain`) is 391,066 exported
steps / 4,120,982 bytes including shared preparation. The standalone original-
label reconstruction is 139,455 steps; its assembly owns 6,863 generated calls.
Fresh, continuation and saved-result reuse all pass both checkers.
The final integration chain (`m3-reconstruction-complete2`) exports 424,458
steps / 4,471,715 bytes including prerequisites. All 262 four-color finitary
challenges and the set-theory regression pass. A continuation-only arithmetic
view mismatch was fixed by closing the intAdd wrapper at the interval boundary.

Prerequisites: M3.7. Estimate: **1–2 stretches**.

### M3.9

**Weighted matching-factor recurrences.** Prove the raw factor/partner/coverage equations from the decomposition and finite-fold algebra. Arbitrary Boolean chord weights must remain supported. This is the highest-risk M3 algebraic interface.

Implementation order and exact proof boundaries:

1. Derive raw list OR empty/cons/concat laws from the AND laws by De Morgan
   duality. Identify the literal coverage recursion with this fold once; prove
   the three native coverage equations and the defining cover equation. These
   must preserve arbitrary weights and require no matching enumeration.
2. Establish raw finite-fold reindexing and product/distribution algebra.
   Rounded existential interpretation alone is insufficient. The checked shared
   interface characterizes `fold(A,F) || p = p` by bounded universal domination
   `F(x) || p = p`; two bounds recover exact equality. This interface, arbitrary
   image reindexing, union, Cartesian-product and common-weight distribution
   are proved in the list/fold library. `color-matching-factor-fold` identifies
   the existing literal factor recursion with `finiteOrFold` once.
3. Use the M3.8 split and recovery to reindex matching products into the two
   smaller matchings, with first-chord weight factored out. Derive the factor
   equation and semantic choice constructors in their native layouts. Prove
   these globally; do not enumerate concrete matchings in certificate builders.

**Completed (2026-11-27).** All raw equations now replace their native admissions.
`color-matching-factor-cons` is proved by two raw Boolean upper bounds:
weighted decomposition bounds each original matching by the semantic choices;
weighted reconstruction and two weighted upper-bound applications prove the
reverse bound. No new induction or execution trace was introduced. Native
first-factor applications retain their exact former schema shape. The remaining
core inventory is four admissions (reflection and three sufficient rules).
Reports and integration checks are in [Current.md](Current.md).

#### Semantic-first partner interface

The compiler's `sufficient-flips.cpp` uses only `factor` and `partners` plus
their empty/first/last/next equations. It does not unfold the partner iterator,
or consume its accumulator, saturation or run theorems. Therefore those
implementation-specific proofs are not justified by a requirement of the
computational certificate. The previous audit did not establish an efficiency
advantage for that representation.

Implemented compiler contract: for a first port v,
remaining list R and preceding inside list I, define partners as the raw finite
disjunction over **even offsets** k < length(R). Each term is:

    sameBit(v,R[k]) && chordWeight(v,k)
      && factor(I ++ R[0:k]) && factor(R[k+1:])

Here chordWeight is the head of v's row after k tails. All list views normalize
their input as the existing interface does. The semantic candidate uses ordinary
list concatenation. Its normalization differences from `colorCodeAppend` must
be discharged by the checked factor-normalization law, including arbitrary or
non-list I; do not identify the underlying list nodes without a proof. The
even-offset restriction is essential for
the existing arbitrary-I next-partner equation (which advances two positions).

Prove the native empty/last/next equations by finite-disjunction decomposition
and list interval identities. Prove the first-factor theorem directly by the
already checked noncrossing matching decomposition/reconstruction: pair the
first point, then choose the inside and outside matchings independently.
Maintain raw Boolean weights, using the existing finite-fold algebra rather
than rounded existential equality. The chord-product interval/restriction laws
are semantic prerequisites common to both representations.

This preserves the application shapes and counts in the compiled proof. The
two-graph wheel comparison (`m3-semantic-before2` versus `m3-semantic-clean`)
passes both checkers: 1,647,988 -> 1,630,456 exported steps, 16,708,876 ->
16,526,565 bytes. Calls change from 3,829,713 to 3,831,700; the second graph
repeats no constructor preparation. The old iterator definition, its state/run
theorems and its separate proof module have been removed. These are fixed
preparation measurements on the small fixture, not a full-catalog estimate.

M3.9's complete native first-factor theorem passes fresh, continued and reused
checks with both checkers; the compiler uses the same application layout as
before. Its final shared certificate has 817,471 steps / 8,214,216 bytes.
The two-wheel batch now has four admissions; its second graph repeats no
constructor preparation. See Current.md for measured integration costs and
ContinuationHistory.md for the intermediate development and optimization records.

Remaining M3 interface audit: M3.10 relates a weighted matching disjunction to
universal matching coverage. Keep its proof as an algebraic implication between
mathematical predicates. M3.11 applies the semantic cover/goodness theorem to
chosen moves and predecessor facts. Neither should introduce an execution trace
or a correctness induction over the C compiler's derivations.

Prerequisites: M3.2, M3.3, M3.8. Estimate: **2–3 stretches**.

### M3.10

**Polynomial coverage implies semantic coverage.** Prove the exact new closed-cover -> colorSemanticMoveCover law by specializing chord data to a matching and interpreting the rounded mask selections. Its application remains once per shared cover.

The [exact argument and interfaces](MatchingReflection.md) now have checked
rounded product/factor/coverage views, mask membership, finite row/matrix
representability, an isolating chord valuation, and two oriented matching laws.
The masked-factor interpretation and final coverage implication are now proved;
the native reflection admission is removed. `m3-coverage-reflection2` checks
fresh/continued/reuse, and `m3-reflection-native6` checks the two-wheel integration
with both checkers. The latter has 3 admissions and 1,970,820 exported steps.
All 312 finitary challenges pass. There is no new compiler trace or induction
over its derivations. **M3.10 is complete.**

Prerequisites: M3.1, M3.2, M3.9. Estimate: **1–2 stretches**.

### M3.11

**Complete (2026-11-27).** Apply the guarded semantic code-good cover
and palette rules to semantic coverage and predecessor facts; derive all three
native sufficient rules. Replace the remaining core schema providers, audit all
153 core equations, and check small complete seed/Kempe/SAT cases plus
sharing/reload.

The individual `diagram-code-cover-good` and `diagram-code-palette-good`
inferences are now proved and independently checked, as are `trace-space-shape`,
`trace-active-views`, `color-mask-valid-selection`, and the eighteen
`color-mask-trace` action equalities.
Do not wrap these in a recursive derivation predicate: the C generator composes
their proved applications. Trace validity comes from code-good's own guard and
the closed Kempe family, rather than a new count-soundness argument. All three
sufficient-flip schemas now come from `four_color_sufficient_native`, validated
against the exact native `q = good && q` statement. The action equality explicitly requires validity of the selected flip;
the closed family supplies that hypothesis when the rule is applied.
See [the continuation record](Current.md) for reports and exact next obligations.

`color-predecessors-semantic` identifies the raw predecessor conjunction with
its universal proposition. Roundedness comes from the generic
`natural-and-fold-round-map` law and the proposition-valued goodness body.
This is Boolean-fold algebra, not an induction over Kempe inference steps.

`m3-sufficient-final` checks all three rules fresh, continued, and reused:
868,909 fresh generated / 492,328 exported / 4,928,080 bytes; reuse 6 calls /
4 steps. Native two-wheel (`m3-sufficient-native4`) has **zero** extra admissions,
5,282,107 generated / 2,117,918 exported / 21,875,133 bytes, versus the M3.10
baseline 4,434,163 / 1,970,820 / 20,214,614. The cf001+cf004 catalog test
(`m3-sufficient-catalog`) has **10** remaining mathematical admissions,
7,240,442 / 3,369,130 / 44,932,308, versus 6,374,181 / 3,037,293 / 40,508,096.
Both batches pass both checkers; the second graph has zero constructor
preparation. The native application algorithm and statement are unchanged.
All 153 former core interface admissions are removed on the semantic path.
Opaque legacy comparison modes deliberately retain their explicit assumptions.

Integration caught an initialization-order alias in mask selection: a cached
membership law can mention the explicit unary application while a later
consumer uses its canonical symbol. Preparing unary evidence and aligning the
backward implication with a proved equality fixes it; no symbol identification
or relaxed matching is used. Sharing and prefix-reload tests also pass.
The full finitary suite checks 320 challenges, the list suite checks 108,
and all 18 native template-sharing modes pass both checkers. Full in-memory
pruning needs a 1.5 GiB address-space test cap after adding the fixed proofs;
bounded-window modes still pass at 1 GiB. Peak RSS on the four-graph comparison
is 752,692 KiB full versus 207,712 KiB windowed. No full-catalog run was made.

Prerequisites: M3.6, M3.10. Estimate: **1 stretch**.

## M4 — Finite maps, surgery and patch soundness

For detailed execution instructions, exact consumer shapes, library pointers,
reference-contract gates and verification commands, follow
[M4-Sol.md](M4-Sol.md). It subdivides the remaining work into 29 packages;
the older stretch estimates below are rough orientation, not completion
guarantees. In particular, deletion planarity must establish the Euler
inequality before translating the reference's truncated-genus argument.

Implementation order is the section order below. Task IDs are retained so
existing links and audit references remain valid; they no longer indicate the
execution order. M4.8 and M4.12 are aggregate completion gates, not extra proofs.

| Phase | Tasks in implementation order | Consumer closed |
|---|---|---|
| Audit (complete) | M4.1 | Exact hypotheses and representation contracts |
| Direct structural proofs | M4.2 → M4.10 → M4.11 → M4.12a | Map/patch witness soundness and compact encoding |
| Transport and reflection | M4.3 → M4.4 → M4.12b; close M4.12 | Reflected occurrence and exclusion |
| Semantic gluing | M4.9 | Conditional coloring restriction/gluing |
| Surgery and separation | M4.5 → M4.6 → M4.7 → M4.8a → M4.8b; close M4.8 | Perimeter reduction infrastructure for M5 |

M4.7 proves surgery conditional on a suitable perimeter dart; M4.8b later
provides its existence. This order does not assume the selection result early.
These are scheduling choices, not additional mathematical dependencies.

### M4.1

**Map consumer hypothesis audit.** Fix exact contracts for deletion, perimeter maps, separation, occurrence and contraction. Map each needed hypothesis to an existing predicate or a later theorem. Do not strengthen eligible/minimal definitions. This is a contract deliverable, not a proved map theorem.

Completed 2026-11-27: [exact contracts and detour audit](MapAudit.md).
No new map theorem is claimed. The audit separates structural/encoding
soundness from surgery, separates a unique Kempe perimeter from a simple
configuration ring, and keeps the missing minimal-map hypotheses in M5/M6.
M4.2, M4.10, M4.11 and M4.12a are complete; next consumer: M4.3; the surgery and reflected
occurrence branches remain separate. M4.8 is split below because the reference
uses an independent finite separation theorem before perimeter selection.

Prerequisites: exact-contracts. Estimate: **1 stretch**.

### M4.2

**Finite orbit and component interface.** Prove closure, equivalence/partition and finite-cardinality facts for map orbits and components, including out-of-carrier inputs. Reuse general function/permutation theory before adding map-specific wrappers.

**Complete (2026-11-27).** All 38 statements pass fresh, continuation and
saved-result reuse with both checkers under finitary axioms. See
[Orbits.md](Orbits.md) for the contracts, mathematical argument, and cost
breakdown. Closed-restriction surjectivity reuses finite injective
endomorphisms; closed complements give symmetry and the partition laws.
Components use the three normalized map permutations. No execution trace,
new admission, or native certificate interface was introduced.

Full continuation chain including existing background: 776,381 generated /
542,303 exported / 5,909,749 bytes; all new M4.2 builders own 152,058 calls
(149,197 in targets plus 2,861 in a lazily built M4.2 prerequisite).
M4.10 now uses these semantic orbit/component laws with structural witnesses.

Prerequisites: M4.1.

### M4.10

**Structural witnesses imply a valid planar map — complete.** The ordinary
getters `structure-map-planar` and `indexed-structure-map-planar` prove the
original check implies both raw map validity and Euler planarity. Dense and
indexed orbit witnesses feed the same representative-cardinality theorem;
edge involutions use their larger endpoint. Ranked connectedness gives one
component, and the checked Euler equation closes the argument.

All eleven finishing results pass continuation, fresh finitary construction,
saved-result reuse and both checkers. Fresh final certificates take 648,364
steps (dense) and 625,913 (indexed), including their prerequisites. See
[StructuralSemantics.md](StructuralSemantics.md) for contracts and measurements.
No generated interface or axiom was changed. The larger structure-soundness
admission also requires the labeled encoding conclusions in M4.12a; M4.11's
patch conclusions are now proved.

Prerequisites: M4.2. Its M4.11 and M4.12a consumers are now complete.

### M4.11

**Structural witnesses imply the patch interface.** Finish the boundary/incidence/embedding portions of structure-soundness. Distinguish actual witness consequences from hypotheses only available when the patch occurs in a minimal map.

This proves the source's `mapEmbeddable` and `mapValidContract` fields, not the
existence of a disk/remainder embedding in an ambient map. Radius and incidence
witnesses directly supply the semantic fields. No gluing theorem is needed.

**Complete and independently checked.** Both structural formats now imply
`mapEmbeddable` and `mapValidContract`, including radius, endpoint identity,
sparsity, off-ring/size bounds and the triad witness. See
[PatchSemantics.md](PatchSemantics.md) for interfaces and measured costs.
Fresh finitary, continuation and saved-result reuse pass both checkers.
The complete structure-soundness implications, including their labeled output
fields, have subsequently been proved in M4.12a.

Prerequisites: M4.10. Its M4.12a consumer is now complete.

### M4.12a

**Compact encoding soundness.** Derive the named vertex bijection and decoded
graph/ring/contract equations directly from uniqueness, incidence and the
degree-sum exhaustion argument. Prove disjointness of edge categories before
using equal cardinalities. Keep the current compact representation and native
adapter; do not translate through map surgery or all dense adjacency pairs.

Prerequisites: M4.11.

**Complete.** Dense and indexed structural and compact encoding soundness are
ordinary finitary theorem providers. The six oriented edge categories are
pairwise disjoint, their finite cardinality equals the checked degree sum, and
subset plus equal finite cardinality establishes exhaustion. This proves the
exact decoded graph, ring and contract equations without extra hypotheses.
See [EncodingSemantics.md](EncodingSemantics.md#completed-consumer-interface)
for the interfaces, fresh costs and native malformed-witness regressions.

### M4.3

**Map relabeling and coloring transport.** Transport permutations, orbit counts, eligibility and colorings under a finite carrier bijection. Keep cardinal and coloring transport as reusable results.

**Complete.** A carrier bijection transports validity, permutation values,
orbit and component families, individual orbit sizes and the Euler counts.
The coloring construction accepts arbitrary coloring objects and uses their
clamped finite graphs. The eligibility and minimality results have a
normalized-map entry point with the carrier bijection premise.

Prerequisites: M4.2. See [the contracts and arguments](M4-Sol.md#m43--relabeling)
and [the verification record](ContinuationHistory.md).

### M4.4

**Mirror and boundary rerooting. Complete.** Native reflection preserves map
properties and transports the reversed boundary, including the kernel. One
cyclic shift preserves the perimeter predicates and commutes with color
trace. M4.7 needs the rotation witness for its selected dart.

Prerequisites: M4.3. See [the checked interfaces](M4-Sol.md#m443--ring-reversal-and-rerooting).

### M4.12b

**Reflected occurrence and exclusion. Complete.** The native check recovers
the mirror map and reversed ring once the target occurs. The same witness
gives a reflected occurrence on the unchanged kernel. The native compiler
uses the ordinary finitary exclusion law with zero reflection admissions.

Prerequisites: M4.4, M4.11. See [the checked argument](M4-Sol.md#m412b--reflected-occurrence-and-exclusion).

### M4.12

**Encoding and reflected occurrence soundness. Complete.** Dense and
indexed encoding and reflected exclusion all use checked native providers.

Prerequisites: M4.12a, M4.12b.

### M4.9

**Patch restriction and gluing interface.** Use the explicit semantic patch
relation in [the audit](MapAudit.md#gluing-and-reflection): injections, boundary
orientation, carrier overlap and the four permutation preservation conditions.
Prove coloring restriction/gluing under those premises. The trace seam uses
rotated reversal and a palette shift. Do not first encode a sequence of cuts;
constructing this patch from an occurrence remains M5/M6 work.

**Checked.** The patch carrier and seam laws, coloring restriction and
gluing, and the conditional trace-based colorability equivalence are
available through the finitary getters. The trace condition uses one
rotation of the reversed disk trace. Compatibility yields seam agreement
after a single XOR translation of the disk colors.

Prerequisites: M4.3. Estimate: **1–2 stretches**.

### M4.5

**Single-dart deletion equations.** Define permutation skip and coupled Walkup deletion and prove their carrier, permutation and inverse equations. Independently skipping all three map permutations is not valid. Kempe uses WalkupN then WalkupE; contraction uses two WalkupF steps. Reuse the elementary equations but preserve these distinct consumers. See [the audited formulas](MapAudit.md#deletion-and-the-kempe-perimeter).

**Checked.** Permutation skip, coupled WalkupE, the cyclic variants
WalkupN and WalkupF, their pointwise equations, and the surviving
carrier inclusion and cardinal decrement are available through the
finitary getters.

Prerequisites: M4.2. Estimate: **1–2 stretches**.

### M4.6

**Deletion orbit and Euler accounting.** Prove the orbit split/merge cases, cardinal change and their exact effect on the Euler planarity equation. Keep degenerate orbits and component changes explicit.

The ordinary skip orbit-family bijection and all three WalkupE orbit
counts are checked. Both checkers accepted the exact surviving component
region, the component-family partition, the affected cardinality
cases, and the total component-count change. Both WalkupE Euler
correction equations and the order of their corrections are checked.
The universal Euler inequality and planarity preservation for
WalkupE, WalkupN, and WalkupF passed both checkers.

Prerequisites: M4.5. Estimate: **2–3 stretches**.

### M4.7

**Paired boundary deletion and color transport.** Compose the two deletions used by Kempe_map. Prove the surviving-dart injection, perimeter update and conditional coloring restriction/lift equations; retain the two geometric cases separately.

The paired-deletion carrier, size, plainness, planarity, and
pointwise edge and node laws passed both checkers. The checked
rotation brings the chosen dart and its node successor to the
front. Both checkers accepted the new perimeter in both cases, including
its surviving range, cyclic links, and off-perimeter cubicity. The same
clamped coloring restricts, and both lift witnesses and exact incoming
trace changes passed both checkers. One left rotation recovers the native
forward trace from the incoming trace.

Prerequisites: M4.6, M4.3. Estimate: **2–3 stretches**.

### M4.8a

**Euler planarity implies finite separation.** Prove the forbidden-Moebius-path
property used by reference `planar_Jordan`, from our exact Euler equation.
Use finite path shortening, coupled deletion and induction on dart cardinality.
First fix the path/ordered-occurrence contract; reuse lists rather than adding
a path execution language. This is independent mathematical work, not a
consequence of the structural checker alone.

Both checkers accepted `map-planar-jordan`, including the exact one-dart
decrease in each shortening and the three-dart Euler contradiction.

Prerequisites: M4.6. Estimate: **2–4 stretches**.

### M4.8b

**Perimeter selection.** Derive the relevant `Euler_tree` consequence in the
cyclically permuted map. A nonempty unique node cycle in a planar plain
map has a dart `z` with `face(z)=z` or `face(z)` outside the cycle.
The reduction consumer adds cubicity off the ring and a source coloring.
The selection theorem uses finite separation and the clink extension,
with no additional geometric hypotheses.

Both checkers accepted `map-perimeter-select` in `m48b-verified`.

Prerequisite: M4.8a.

### M4.8

**Combinatorial separation and boundary reduction.** Establish the Euler/finite-map separation lemma actually needed to locate a reducible perimeter position and rule out crossing connections. Audit the reference Euler_tree/planarP dependencies first. No appeal to continuous JCT. This item must be split further if that prerequisite audit exposes a missing independent planar theorem.

`map-perimeter-selected-reduction` closes the aggregate. It exports the
empty perimeter branch and the exact witness that drives both deletions,
perimeter geometry, strict size decrease and coloring restriction.
Both checkers accepted it in continuation, fresh construction and reuse.

Prerequisites: M4.7, M4.8a, M4.8b.

## M5 — Minimal maps and exterior Kempe closure

The execution guide specifies 31 consumer-oriented packages. **M4 and
M5.1.1 are complete.** The audit
changes the order: general perimeter Kempe closure must precede the small-ring
Birkhoff arguments that use it. Occurrence extraction comes afterward. [M5-Sol.md](M5-Sol.md)

Implementation order: **M5.1 → M5.2 → M5.3 → M5.5a → M5.6 → M5.7 →
M5.8/M5.9 → M5.10 → M5.11a → M5.4 → M5.5b → M5.11b**.
M5.5 and M5.11 are aggregate gates. The old stretch estimates are superseded
by the finer packages and explicit contract gates in the guide.

### M5.1

**Least counterexample and native minimality reduction.** Select bad sizes
from a bounded natural interval supplied by an existing counterexample. Obtain
the least-size witness, then prove the exact `noMinimalMap =>
combinatorialFourColor` native interface. Handle normalized invalid inputs and
empty maps explicitly. [Packages M5.1.1–3](M5-Sol.md#start-here-m51--least-counterexample).

Prerequisites: M4.2.

### M5.2

**Minimal-map component reduction.** Prove closed-component eligibility using
Euler-defect additivity/nonnegativity, then combine chosen component colorings
as one finite function. Derive connectedness, not an assumed connectedness
premise. [Packages M5.2.1–2](M5-Sol.md#m52--components).

Prerequisites: M5.1, M4.2, M4.6.

### M5.3

**Cubicity of a minimal eligible map.** Eliminate valence two by WalkupE at x
then at the surviving original n(x), prove eligibility and coloring lift, and
apply minimality. This differs from the N-then-E perimeter surgery.
[Packages M5.3.1–3](M5-Sol.md#m53--cubicity).

Prerequisites: M5.1, M4.5, M4.6.

### M5.4

**Required small-separator consequences.** Audit the exact Birkhoff, spoke-ring
and common-neighbor consumers; construct semantic cut/sew maps; prove the small
finite boundary lemmas by direct semantic applications; derive the needed
length 2–5 ring exclusions and downstream geometry. This uses general Kempe
closure and is not merely another application of planar separation. Do not
port the reference's coloring-tree checker/interpreter.
[Packages M5.4.1–4](M5-Sol.md#m54--small-separators-an-explicit-preparation-gate).

Prerequisites: M5.2, M5.3, M4.8, M4.9, M5.11a.

### M5.5

**Trace family and exterior construction — aggregate.** Both following parts
are required; generic closure must not depend on the occurrence construction.

Prerequisites: M5.5a, M5.5b.

### M5.5a

**Generic semantic trace family.** Select from traceSpace those traces realized
by colorings of a map/perimeter. Prove the exact membership characterization,
finiteness and incoming/forward conversion. Do not enumerate coloring witnesses.
[Packages M5.5a.1–2](M5-Sol.md#m55a--m56--generic-trace-family-and-transport).

Prerequisites: M4.3, colors-traces-extensions.

### M5.5b

**Occurrence-to-patch construction.** Prove local and full kernel injectivity,
extend the preembedding to the disk, construct the remainder, and establish
the semantic patch and perimeter geometry. Record the exact exterior cotrace
orientation. This substantial argument cannot assume preembedding injectivity.
[Packages M5.5b.1–4](M5-Sol.md#m55b--occurrence-to-an-actual-exterior).

Prerequisites: M4.9, M5.2, M5.3, M5.4, M5.5a.

### M5.6

**Generic palette and cyclic transport.** Prove palette invariance and cyclic
covariance for the family, including noncrossing matching transport through a
cyclic cut of active-port ranks. A cyclic rotation is not a linear order
isomorphism. [Packages M5.6.1–2](M5-Sol.md#m55a--m56--generic-trace-family-and-transport).

Prerequisites: M5.5a, M4.4, M3.8, colors-traces-extensions.

### M5.7

**Use the completed selected reduction.** Extract a coloring from trace
membership and apply `map-perimeter-selected-reduction`. Keep its rerooting
and reduced coloring witnesses shared. M4 already proves selection, geometry
and strict decrease: do not reprove them here.
[Package M5.7.1](M5-Sol.md#m57--use-the-completed-reduction).

Prerequisites: M4.8, M5.5a.

### M5.8

**Fixed-face semantic reconstruction.** Insert two equal differences; they
are either inactive or two newly paired active ports. Prove compatible mask
transport and use the existing coloring lift.
[Packages M5.8.1–2](M5-Sol.md#m58--fixed-face-case-duplicate-a-difference).

Prerequisites: M5.7, M4.7, M3.8.

### M5.9

**External-face semantic reconstruction.** Merge two distinct nonzero
differences. For their XOR direction smooth the first two active matching
ports, reconnecting their partners; for the other directions keep active ranks.
Prove selection lifting and invoke the guarded coloring lift. No chromogram
execution language. [Packages M5.9.1–3](M5-Sol.md#m59--external-face-case-merge-adjacent-differences).

Prerequisites: M5.7, M4.7, M3.8. Global cubicity M5.3 is not needed.

### M5.10

**Induction step and rerooting.** Combine both reconstruction cases and undo
the saved rerooting, preserving `forall (trace,direction), exists matching,
forall selection`. [Package M5.10.1](M5-Sol.md#m510--m511a--general-kempe-theorem).

Prerequisites: M5.8, M5.9, M5.6.

### M5.11

**Exterior Kempe closure — aggregate.** Requires both the general mathematical
theorem and its actual occurrence/goodness consumer below.

Prerequisites: M5.11a, M5.11b.

### M5.11a

**General perimeter closure.** Strong induction on dart cardinality, with an
empty-perimeter base, proves `kempeClosed` for the generic family. No minimality
or occurrence assumption. Check a conditional application of diagram goodness.
[Packages M5.11a.1–2](M5-Sol.md#m510--m511a--general-kempe-theorem).

Prerequisites: M5.10.

### M5.11b

**Actual exterior and goodness/gluing.** Apply general closure to M5.5b's
remainder; prove orientation/length alignment and the graph/map coloring
adapter, then use goodness and gluing under the explicit initial-trace premise
that M6 will supply. Do not assume the exterior family nonempty.
[Packages M5.11b.1–2](M5-Sol.md#m511b--close-the-exterior-consumer).

Prerequisites: M5.11a, M5.5b, M4.12a, colors-traces-extensions.

## M6 — Contraction and configuration exclusion

Detailed implementation handoff: [M6-Sol.md](M6-Sol.md), with **26 work
packages** and a separate [dependency graph](m6-plan.json). Prepared while M5
is active; its prerequisite gates do not assert completion of M5. Follow that
guide's exact contracts and order rather than the early stretch estimates below.
It contracts the ambient map using two WalkupF operations, preserves absence
of contract rings under reduction, and keeps the root minimality bound fixed.
One resulting coloring supplies both the source and exterior witnesses. The
native occurrence-to-candidate theorem feeds the existing semantic certificate
interface directly; no contraction execution trace or repeated coloring check
is required. The guide also separates geometric node sparsity from the sparse
input-codec adapter.

### M6.1

**Occurrence and contraction obligations.** Audit the exact sparse/triad/occurrence certificates against the reduced-map and coloring-lift contracts. Identify degenerate remnants and make a single integration argument with explicit missing dependencies.

Prerequisites: M4.1. Estimate: **1 stretch**. This is a contract audit, not a proof of contraction correctness.

### M6.2

**Construct the reduced map.** Use two WalkupF operations at an edge and its opposite dart. Prove raw validity, the surviving inclusion and exact face merging, then a conditional one-edge coloring lift. Handle faces with no surviving dart; do not claim bridgelessness yet.

Prerequisites: M6.1, M4.7. Estimate: **2–3 stretches**.

### M6.3

**Sparsity and contract rings.** Distinguish node-orbit sparsity of the endpoint list from sparse input encoding. Transport the endpoint list through the extended embedding. Define the proper face-simple contract-ring obstruction and prove its two sides nonempty under minimality and sparsity.

Prerequisites: M6.2. Estimate: **1–2 stretches**.

### M6.4

**Triad and separation conditions.** Bound a contract ring by contract length plus one. Use Birkhoff for short contracts and the five-ring/triad argument for length four. Separately transport the triad witness, including its negative adjacency condition, into the ambient minimal map.

Prerequisites: M6.3, M5.4. Estimate: **2–4 stretches**.

### M6.5

**Contract coloring from minimality.** Establish eligibility and strict size decrease of one reduction, and preserve absence of contract rings for the residual contract. Induct on contract length with the original minimality bound fixed; intermediate maps need not be minimal. Lift the resulting coloring through the semantic one-edge lemma.

Prerequisites: M6.4, M4.6. Estimate: **2–3 stretches**.

### M6.6

**Decoded coloring, palette and boundary.** Transfer source contract coloring to the decoded graph. Prove palette normalization for arbitrary finite order data, using full four-color relabeling and its induced trace transport. Prove the native boundary-observation equality; do not assume arbitrary overlapping bit paths can be assigned independently.

Prerequisites: M6.5, M4.12. Estimate: **2–3 stretches**.

### M6.7

**Connect the coloring to the exterior family.** Pull back one ambient contract coloring to the source and restrict that same coloring to the exterior. Prove properness on the exterior and exact seam trace agreement using M5's recorded orientation.

Prerequisites: M6.6, M5.11. Estimate: **1–2 stretches**.

### M6.8

**Supply the semantic candidate.** Goodness of that trace would extend and glue to color the ambient map, contradicting minimal noncolorability. Thus the trace is not good. Normalize the palette and prove the exact native occurrence-to-candidate theorem; the existing computational refutation then closes configuration exclusion.

Prerequisites: M6.7, M3.11, M4.9. Estimate: **1–2 stretches**.

### M6.9

**Replace the exclusion adapters.** Discharge the boundary/candidate/sparse/occurrence wrappers. Independently check a complete small exclusion, a contraction-sensitive case and reflection, with fixed assumptions removed from this dependency closure.

Prerequisites: M6.8. Estimate: **1 stretch**.

## M7 — Discharging and direct presentation rules

For the remaining work, use [M7-Sol.md](M7-Sol.md) and
[m7-remaining-plan.json](m7-remaining-plan.json). The original stretch estimates
below substantially understate the geometric converse and native-interface work.
M7.1–5 and M7.7 are checked; M7.6 source coverage, M7.8–9, semantic step assembly,
and final provider/integration audit remain. The initial-degree-root proof now
has a fresh/continuation/reuse report; its handoff verification gate is explicit.

### M7.1

**Semantic bound primitive laws.** Prove numeric interval/subset/disjointness and pointwise count-bound primitives at the exact native semantic interfaces. Reuse finite cardinality and integer order, not the old search-program induction.

Prerequisites: existing ordinary finitary library (plus the completed M1/M2 interfaces when used). Estimate: **1–2 stretches**.

### M7.2

**Semantic bound composition.** Prove state refinement, split, exclusion and signed-count combination rules. Keep source exclusions as explicit premises and share hypotheses rather than flattening them repeatedly.

Prerequisites: M7.1. Estimate: **1–2 stretches**.

### M7.3

**Rule matching implies occurrence.** Connect checked local quiz/rule matching to the map occurrence predicates, including orientation, anchor and degree observations. This is a semantic statement about any eligible local map, not catalog enumeration.

**Checked (2026-11-30):** `quiz-match-occurrence` constructs the actual
preembedding and proves occurrence. Observation-vector compatibility, source
checking and kernel connectivity are included. See [the reports and native
profiles](M7-Current.md), and reuse this theorem in the remaining consumers.

Prerequisites: M4.12, M5.3. Estimate: **2–3 stretches**.

### M7.4

**Count bounds imply local charge bounds.** Relate the semantic counts to the defined signed discharge contributions. Prove sign handling and source/target identities once; retain occurrence exclusions conditionally until M6.

Prerequisites: M7.2, M7.3. Estimate: **1–2 stretches**.

### M7.5

**Weighted hubcap aggregation.** Use finite-sum reindexing and the checked cover multiplicities to prove the hubcap weighted bound, then the score/charge conclusion.

Prerequisites: M7.4. Estimate: **1–2 stretches**.

### M7.6

**The uniform outside-degree bound.** Discharge the uniform-bound interfaces giving the outside range result from the certified local bounds and cap hypotheses. Do not mix in Euler-positive-charge, which belongs to M8.

Prerequisites: M7.5. Estimate: **1–2 stretches**.

### M7.7

**Scoped presentation logic.** Prove hypothesis-fold weakening/discharge and forced-box composition for presentationObligation. Include the asymmetric split where the second child assumes success of the first.

**Checked (2026-11-30):** forced composition, success pullback, hypothesis
empty/cons, obligation weakening, semantic cover and asymmetric split, and
same-box transport. Geometry remains an explicit premise of the cover rule.
Fresh, continuation and reuse proofs pass both C checkers; reports are linked
from [M7-Current.md](M7-Current.md).

Prerequisites: existing ordinary finitary library (plus the completed M1/M2 interfaces when used). Estimate: **1 stretch**.

### M7.8

**Ordinary and typed geometric splits.** Prove the actual degree/fan refinement and good-split fallback rules. The arithmetic partition and the map geometry are separate lemmas; neither may be replaced by an arbitrary-box tautology.

Prerequisites: M7.7, M4.9, M5.3. Estimate: **2–3 stretches**.

### M7.9

**Rotation, mirror and closed reuse.** Transport successful/forced claims, distinguish a local hypothesis from a closed cited theorem, and derive the exact reuse cases.

Prerequisites: M7.7, M4.4. Estimate: **1–2 stretches**.

### M7.10

**Prove native presentation step and root rules.** Assemble the generic semantic node rule from the local cases, then the header/root closure. Replace both fixed admissions; no induction over the host proof table.

**Partly checked (2026-11-30):** the root implication and its exact native
equation are proved, and the root admission is removed. The semantic **step**
remains admitted pending its geometric and charge cases. Nine bounded native
scope fixtures pass both C checkers; malformed scope/transform tests still fail.

Prerequisites: M7.5, M7.8, M7.9. Estimate: **1 stretch**.

### M7.11

**Initial degree roots.** Show the initial part covers the valid positive-charge hubs and prove the degree-root conclusion, with the required minimal-map degree facts explicit.

Prerequisites: M7.10, M5.3, M5.4. Estimate: **1 stretch**.

### M7.12

**Discharging integration audit.** Replace all remaining bound, matching, hubcap, uniform and presentation providers. Check the actual degree-5 path and a typed/symmetry-heavy bounded path; report shared background separately from generated per-case steps. Configuration exclusions may remain explicit until M6.

Prerequisites: M7.6, M7.11. Estimate: **1–2 stretches**.

## Reference and confidence checks

The current library already proves first-chord restriction/evenness and abstract
`diagram-cover-good`; M3 does not start from scratch. Existing map/embedding
getters include extraction of fields from predicates; that is not evidence
that map surgery or occurrence soundness has been proved.

The pinned reference gives the shape of the difficult obligations:

- `kempe.v`, `Kempe_map`: induction on smaller perimeter maps; two geometric
  reduction cases, rotation transport, and lifting of compatible recolorings.
  This motivates M5.7–M5.11 rather than a single “prove Kempe closure” task.
- `cfcontract.v`, `cfctr_correct`, `sparse_cfctr`, `ctrband_correct`: contraction,
  color transport and sparsity are separate arguments. Our semantic map/data
  representation should consume the same mathematics without recreating the
  reference's configuration-program interpreter.
- `coloring.v`, `minimal_counter_example_is_cubic`: cubicity has a genuine
  reduction proof. It is not already present merely because minimality and
  precubicity are defined.
- `present.v`, `discharge.v`, `hubcap.v`: distinguish logical scope composition
  from geometric fan refinement, occurrence interpretation and weighted sums.
  The former proof-table induction is not a remaining obligation.

The generic rounded AND/OR-fold interpretations and finite choice-enumeration
reindexing consumer in M3.2 are checked. Polynomial reflection remains unproved.
The weighted matching factor currently still uses a finite choice enumeration;
M3.2/M3.9 account for that fact. Avoid claiming the redesign already eliminated
its mathematical proof obligation merely because its consumers are semantic.
