# Complete the structural certificate interfaces

Goal: remove the remaining computational structural admissions, retaining only
explicit global mathematical soundness results. Do not replace a data-structure
admission by a renamed assumption. Preserve the current definitions and exact
consumer equations unless a measured, checked representation change is needed.
The plan began with 19 equations at the count-at milestone. Current inventory:
2 admissions, both global soundness results. All computational equations in
items 1–6 below are now ordinary proofs; item 7 passed for all 633 graphs
with both checkers. See Current.md for the report and cost separation.

## Dependency order and consumer contracts

1. **Shared recursion splitting.** Prove R(z,m+n,F) =
   R(R(z,m,F),n,(k,v). F(m+k,v)) with normalized natural indices and arbitrary
   accumulator/step. Use one induction on n. The binder keeps the step's own
   argument while lifting its free data. This supports both summary fold splits.
2. **Seeded list-fold splitting.** Identify the concatenation's prefix and
   shifted suffix using the existing indexed access equations. Split the
   recurrence with (1), then move the initial left summary through suffix
   updates using the proved join associativity. Handle each empty operand
   explicitly. Consumers: numeric-range-concat, summary-fold-concat.
3. **Summary invariants.** Induct over the same prefix recurrence, sharing
   bounds/endpoint/strictness invariants. Consumers: numeric-range-count-zero,
   numeric-range-count-full, numeric-sorted-summary, numeric-range-from-sorted,
   and the four summary-query equations. Retain explicit valid-model evidence;
   comparisons are rounded where the definitions require it. A strict summary
   counts each present element once; intersection counts left occurrences,
   not a product of multiplicities.
4. **Bit-list order.** Establish the reverse-scan suffix invariant, then its
   cons equation and transitivity. Equal prefixes may contain non-bit objects.
   Consumers: bit-less-cons, bit-order-transitive; name-order certificates
   already specialize the latter.
5. **Finite reindexing.** A verified sorted-view witness is a finite index
   permutation preserving values. Prove occurrence counts and sums of membership
   tests invariant. Consumers: sorted-view-count, sorted-view-inter-left.
   The right-intersection case already follows from the count interface.
6. **Set-coded trees.** Establish the existing valuation's well-founded
   recursion equation on TC({root}), then leaf/fork equations and indexed
   readback. Children are set-coded descendants, not arbitrary pair projections.
   Consumers: bulk-fold-leaf, bulk-fold-fork, bulk-readback. Reuse membership
   recursion existence/uniqueness, rather than assume constructor evaluation.
7. **Audit and full structural replay.** The only remaining admissions should
   be structure-soundness and encoding-soundness, unless the exact audit reveals
   another genuinely global mathematical interface. These are not proved by
   checking a host-language witness. Document their premises and conclusions.
   Independently check the whole available structural catalog, exclude coloring,
   measure generated/exported costs and bytes, and retain only small reports.

## Verification gates

- Every new generic theorem must be exported and checked independently, even if
  cf219 does not use it. Test saved-result reuse and fresh construction.
- Every replaced interface must disappear from the admitted inventory, with
  its exact theorem supplied through the ordinary getter. Test both consumers
  and an isolated conjunction containing the equation.
- Run raw lookup tests for numeric/edge/name orders, alternate tree shapes,
  repeated queries, empty/duplicate/gapped inputs and rejected bad witnesses.
- Use cf219 for comparable fixed-preparation costs, and the six-shape structural
  and encoding suites plus assembly tests for consumer coverage. Run the full
  structural catalog at the final milestone; do not infer its cost from cf219.
- Fixed preparation and per-instance costs must be reported separately. No
  runtime definition unfolding in the direct evaluator.

Completed-gate history: the shared
recurrence split and bounded agreement theorems are checked; both adjacent-summary and numeric-range concatenation are now checked.
The endpoint invariant and numeric sorted-summary characterization are checked.
All four generic summary query laws are now checked; the numeric range query laws are also checked. Finite reindexing is checked; the tree
group stays open. Bit cons comparison, normalization and transitivity are now checked; all
name-order/model/query consumers are ordinary proofs. Current checked admission counts
remain in Current.md; update them only after independent verification.

## Checked foundation: recursion splitting

`nat-recursion-split` in the ordinary arithmetic library is implemented and
independently checked, including fresh and saved-theorem reuse. Its exact
layout is X=(seed,(m,n)), Y=step, with both lengths normalized by toNat.
The shifted body is `let((m+bvar0_0,bvar0_1),Y ** ctxKeep(ctxTail))`.
It preserves the step binder; replacing ctxKeep by an ordinary lift is wrong.

The implementation uses ordinary weak natural induction, natural addition
closure and successor compatibility. It does not use the stronger translated
interval/disjointness theorem. Fixed proof costs from finitary axioms:
236,210 generated (219,468 prerequisites / 16,732 target / 10 outside),
164,681 exported / 1,591,104 bytes. Fresh generation is 236,339 calls with the
same export; reuse is 6 generated / 4 exported / 40 bytes.
Report: `build/proof-dev/recursion-split-verify3/report.json`.
Full arithmetic regression passes: 131 definition-only challenges, 131 replayed
proofs, including the new theorem in the saved-theory continuation sequence.

Next concrete consumer: `summary-fold-concat`. Its seed recurrence runs for
length-1. For nonempty a,b, split at length(a)-1, so the remaining length(b)
iterations append b's first leaf and then its suffix. Establish the prefix and
shifted row identities with the existing at-concat / at-concat-right theorems.
Use generic-join associativity to identify these iterations with joining the
two completed summaries. Handle empty a/b by their explicit guards. Keep the
recursion and named list operations folded; no new admission or concrete scan
is needed. The numeric-range consumer additionally carries the already proved
normalized-summary invariant through its join.

## Checked bounded recurrence agreement

`nat-recursion-congruence` is an ordinary arithmetic theorem. X=(seed,n),
Y=(F,G). Its premise universally quantifies a pair (k,v), requiring
`let((k,v),F)=let((k,v),G)` only when k belongs to toNat(n). Its conclusion is
`R(seed,toNat(n),F)=R(seed,toNat(n),G)`. It does not constrain either step
outside that prefix and does not assume pair eta.

The proof restricts the successor's row premise to the previous prefix,
applies the induction hypothesis, and applies the new row at the previous
value. This is the actual kernel dependency of the refactored count and
intersection prefix proofs (`concat_prefix` in count-laws.c). Their row
agreement is supplied by at-concat under the verified index bound. Both
concrete paths and malformed-data tests pass independent checking.

Fresh: 196,636 generated / 138,316 exported / 1,325,271 bytes, including
178,323 prerequisite and 18,303 target calls. From the saved split theory:
21,244 / 14,420 / 187,247. Reuse: 6 / 4 / 40. Full arithmetic regression:
132 definitions-only challenges and 132 proofs replayed. Report:
`build/proof-dev/recursion-congruence-verify/report.json`.

This abstraction currently adds fixed preparation: cf219 is 1,155,993 generated,
741,823 exported, 7,501,234 bytes (+16,583 / +11,330 / +114,879). It is retained
for sharing across the remaining fold consumers, not presented as a saving.
The statement and graph runtime are unchanged; no new admission was added.

For the seeded-summary prefix, use this theorem at length(left)-1. A positive
natural length is succ(bigunion(length)); the one-step structural subtraction
must be identified with that predecessor. Each row then uses at-concat at
succ(k), with the bound obtained by successor comparison. Initial seeds agree
at index zero. This is the next missing concrete premise of step 2; do not add
another generic induction theorem before supplying it.

## Checked adjacent-summary concatenation

`summary-fold-concat` is no longer admitted. Prefix agreement, suffix induction
and the empty-operand cases are connected in the production builder in
`summary-laws.c`. The prefix and suffix have named theorem-store entries and
are also separate test conclusions; repeated final assembly reuses their proofs.
The suffix induction applies one recursive update, right-block indexing, and
join associativity per symbolic step. There is no new concrete-list scan.

The list library now provides `list_empty_from_length`: length(x)=0 implies
normalization(x)=0. Its extensionality value case is vacuous. The summary's
normalization law handles malformed inputs through this existing totalization.
The arbitrary pair of model bodies must be rebased with ctxKeep, not treated as
ordinary lifted data. Native context aliases are matched at the case boundary.

All 15 isolated summary equations are checked without experimental admissions,
and the full foundation has 146. Current indexed inventory is 18 admissions.
The next consumer is numeric-range-concat, whose normalized-extrema invariant
must be retained while sharing the same prefix/suffix argument. Do not replace
it by an unconditional associativity claim on arbitrary records.

## Checked numeric-range concatenation

The numeric and adjacent constructors share the seeded prefix/suffix/empty-case
engine. Numeric prefixes additionally carry a checked invariant N(R(word,n))=
R(word,n) under natural(n). The leaf is normalized; its join preserves normalized
extrema. One induction proves that fact, independently of list validity or
whether the summary flag is true. Thus normalized-argument associativity is
applied with actual proofs for the left prefix, right prefix and next leaf.

The three numeric algebra laws and prefix invariant are named cached lemmas.
The concatenation target retains its original definition and exact endpoints.
This removes numeric-range-concat; 17 structural admissions remain. The full
foundation (147 equations) and numeric lookup tests export and independently
check the proof. Cf219 uses the sorted-summary shortcut and mostly prunes it;
its small export change is not the proof's standalone cost. Current.md records
both measurements and the next consumer obligation.

## Checked endpoint observations and numeric sorted-summary characterization

The generic raw fold theorem observes the two endpoint projections separately:
for natural n, low(R(word,n,model)) = low(leaf(at(word,0))) and
high(R(word,n,model)) = high(leaf(at(word,n))). The result is one paired
observation equation; it neither reconstructs arbitrary leaf records nor assumes
pair eta, leaf faithfulness, or comparator laws.

For the numeric model, one further prefix induction proves that flag(R(word,n))
equals the defining strict-sortedness universal over ordSucc(n). The universal
at the preceding prefix supplies the previous entry's natural-valuedness.
Together with the next leaf's flag, this removes normalization from the single
boundary comparison. No second counting or list traversal is used. The empty
list case and the existing length-predecessor theorem close numeric-sorted-summary.
The exact production equation is unchanged and no longer admitted.

Next consumer: numeric-range-from-sorted or the general summary query bounds.
Use the checked endpoint law rather than reopening or re-proving endpoint
transport. The numeric prefix invariant is stored as
lemma.fourcolor.summary.numeric-prefix.v1; the arbitrary-model endpoint law is
lemma.fourcolor.summary.endpoints.v1. Costs and verification are in Current.md.

## Checked numeric range from a successful sorted summary

`numeric-range-from-sorted` is now an ordinary proof. A synchronized-prefix
invariant states, for natural n, that exact True of the adjacent prefix flag
implies equality with the range prefix and the endpoint relation
low=high or structuralLess(low,high). At an extension, the new True conjunction
supplies exact True for the previous flag. Transitivity (or substitution in
the equal case) makes the new value greater than both previous endpoints,
so the two range selectors choose precisely the adjacent summary's endpoints.
The base consists of the same numeric leaf in both recurrences.

The final consumer still uses its original p0(summary) ite condition. The
proved numeric sorted-summary characterization identifies that flag with a
rounded bounded universal in the nonempty case; it bridges to the invariant's
exact-True guard. The empty case is excluded by the checked fold definition,
not by an assumption. This distinction prevents attempting to prove generic
rounding by unfolding a recursor. The closed sortedness characterization and
coupled prefix are retained once in the theorem store.

Next: the general summary query bounds/count laws. Here leaf flags and supplied
comparators need not themselves be rounded. The model's faithfulness/strictness
premises concern rounded observations. Preserve those rounds rather than
copying the numeric exact-True invariant without its justification.

## Bulk valuation: exact remaining integration

Descendant closure and induction support is checked in `prover/sets/closure.inc`.
It supplies the well-founded induction needed here without a rank construction.
The remaining constructor proof must supply these contracts:

1. **Descendant-recursive local graphs — checked.** For a transitive-domain function g,
   rows have g(x) = F(x, restrict(g,tc(x))). Prove agreement on overlapping
   domains, union of compatible local solutions, extension at a new point,
   and existence of a local solution containing any specified root are now
   checked, including a solution on the exact rooted closure. The implementation
   shares the membership-recursion graph engine. Using tc(x)
   instead of x changes the induction and restriction premises; it is not an
   unchecked substitution of names.
2. **Locality of the actual bulk rule — checked.** On a transitive domain containing x,
   replacing its valuation by the restriction to tc(x) leaves bulkTreeRule
   unchanged. A leaf uses only its payload; a malformed node uses the default;
   a fork's two decoded children are genuine transitive descendants of x.
   Their inclusion follows from Kuratowski-pair membership and transitivity, not
   opaque pair eta. No per-tree assumptions enter this argument.
3. **Choice valuation and both constructors — checked.** Apply the generic solution on
   tc(singleton(root)), use locality to establish the exact predicate appearing
   in bulkTreeFold, and use agreement to identify child values with their own
   folds. This proves bulk-fold-leaf/fork in their original consumer forms.
4. **Readback — checked.** The list/values/range specializations and proof that a
   successful contiguous range starting at zero makes readback agree with
   values preserve the validity premise, arbitrary payloads and malformed-node
   behavior. The admission is removed; full structural catalog verification
   passed for all 633 graphs with both checkers.

The choice valuation, solution interface, agreement, and both constructor
laws are independently checked. Neither bulk-fold-leaf nor bulk-fold-fork is
admitted. The generic default-node equation is also checked. Readback is now proved and wired into replay. Only the two global mathematical
soundness interfaces remain admitted.

The v2 rule uses X=(node,valuation), with a uniformly binding algebra Y.
Across graph/node binders, ctxKeep preserves the algebra's future argument;
the old ordinary ctxLift treatment was incorrect. This is fixed mathematical
preparation, not work repeated by generated certificates.

### Readback: checked integration

Let T(t)=bulkTreeList(t), V(t)=bulkTreeValues(t), and
R(t)=(flag(t),(lo(t),hi(t)))=bulkTreeRange(t). The checked interfaces are:

1. T(t) is a list (constructor/default case analysis suffices).
2. roundBool(flag(t)) implies hi(t)=intAdd(lo(t),listLength(T(t))).
3. roundBool(flag(t)) and listLength(prefix)=lo(t) imply
   bulkTreeRead(t, prefix ++ (T(t) ++ suffix)) = V(t).

The latter two use the existing transitive-descendant induction theorem.
Prefix/suffix are paired under one quantifier. A successful fork supplies both
child flags and hi(left)=lo(right); the left length equation gives the right
prefix offset. List concatenation associativity identifies the common table.
The leaf uses one cached append/head access equation and normalizes its key.
Malformed nodes have false range flag and empty flattened list; their guarded
readback obligation is vacuous. No constructor coverage or opaque pair eta is
assumed.

Empty prefix/suffix and the ordinary list-normalization identity give the final
consumer. Its ite condition already observes the rounded flag, so no additional
flag-typing or endpoint-naturality proof is necessary. The exact original native
readback equation, including its invalid-input branch, is preserved.

All these derivations are fixed library preparation. Concrete trees still use
only the existing native constructor/readback equations. Full-catalog validation
status and the current reproduction command are in Current.md.
