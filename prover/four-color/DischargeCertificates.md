# Discharge-rule compilation

U3 computational layer is implemented. It imports the exact base multiset,
computes its symmetrization, specializes source/target rules, and classifies
rules against a part. Concrete results are kernel derivations from **fixed
evaluation laws**, with **no discharge-soundness admission**. Geometric
soundness, local charge bounds and presentation coverage remain separate work.

## Data and interpretation

`definitions/four-color/discharge-catalog.c` is ordinary definition data:
37 literal parts, assembled into the reference's ordered **38-entry multiset**.
The duplicate `drule1` is intentional. Each range is printed in the table as
its reference `PrXY` code; upper digit 9 means infinity. The declaration does
not depend on prover code or on an external reference file at runtime.

`experiment/discharge-input.py` reads the local `discharge.v`, proposes the
transformed data, and supplies it to the checker. The catalog check compares
that supplied multiset with the **compiled definition**, including length,
order and multiplicity. An altered source cannot redefine the catalog by
supplying a different list. The measured source SHA-256 is recorded in the run
report. Every base entry is also present in the checked-in source table, so
ordinary regression tests do not require the external checkout.

A constructor-aware sector is

```
(tag, [spoke, hat, fan1, fan2, fan3])
```

Tag 0 represents `Pcons`; 1, 2 and 3 represent `Pcons6`, `Pcons7`, `Pcons8`.
Explicit fans require the corresponding exact spoke degree. Inactive fields
are `Pr59`. Keeping the tag is necessary: a plain sector with exact degree 6
is not the same reference constructor as one with an explicit fan. Converse
and the conservative comparison distinguish them.

Scalars use `toNat` and tables use the list totalization. Validation requires
five range fields, legal reference intervals, the proper spoke degree and
inactive fields. Structural equality predicates compare normalized tags and
range endpoints, not raw object-language equality of possibly differently
encoded records. Their consumers must use this declared interpretation.

`dischargeBox` converts constructor data into U2's flat observation box; inactive
fans become unconstrained `(0,infinity)`. `discharge-fit.c` defines the public
semantic interface:

- `toDischargePart`: after normalized field validation, return the list; an
  invalid part becomes the empty part.
- `dischargePartFit`: fit the decoded box against a degree vector.
- `dischargeMapFit` / `dischargeMapExactFit`: use the map observations defined
  in U2, with the number of sectors taken from the normalized part's length.

These definitions require only the finitary fragment. The raw constructor
operations are internal to the finite checker; all geometric claims must pass
through the fit interpretation and its validity/transport lemmas.

## Checked operations

`discharge.c` defines the computations themselves; Python only proposes outputs.

1. **Mirror.** Reverse sector order, move the next sector's hat onto the
   reflected sector (including wraparound), and reverse its active fans.
   This follows `mirror_part_rec`; it is not reversal of a plain list.
2. **Symmetrization.** Apply mirror followed by five right rotations. Keep
   `[original]` when reference comparison certifies containment; otherwise
   keep `[reflected, original]`. Concatenate in original rule order.
   The 38-entry base becomes **71 entries**, retaining duplicates.
3. **Converse.** Translate `conv_part12`, `conv_part3`, `conv_part4` and
   `conv_part5` constructor-by-constructor, returning a hub range and a part.
   A failed prefix constructor may discard its entire suffix. The implementation
   preserves that behavior rather than retaining apparently useful constraints.
4. **Source specialization.** Filter by exact sector count.
5. **Target specialization.** Compute each converse and retain its part exactly
   when the new hub range contains the requested arity.
6. **Comparison and classification.** Preserve the reference's three outcomes:
   disjoint, unresolved, contained. In particular, a plain exact-degree sector
   compared against an explicit-fan sector remains unresolved when the reference
   returns `Pstraddle`; it is not promoted to containment. Count contained rules,
   discard disjoint rules, and return unresolved rules in **reverse input order**,
   as `sort_drules_rec` does.

Converse provides an over-approximation in the geometric interpretation. In
particular, the target rule count is used to **upper-bound** incoming transfers;
it is not in general an exact score formula. The reference's `dbound2_leq`
uses that inequality. Finite equality of the compiled output does not change
this mathematical contract.

## Certificate forms and trust boundary

Input cases are False-terminated logical-pair tuples

```
(kind, part, rules, expected, hub)
```

Kinds 0–8 check mirror, converse, complete symmetrization, source selection,
target selection, classification, base catalog, box decoding and comparison,
respectively. Catalog/selection modes are anchored in `dischargeBaseRules`;
local transformations/classification take explicit part data.

The resulting theorem is the defined `dischargeCheck(case)`. Its body records
validity and componentwise equality of the actual calculation and supplied
result. A caller can expose the selected branch using ordinary Boolean/equality
reasoning; there is no host-side import of a claimed calculation. This provides
finite data facts for the later fixed geometric/counting lemmas. The current
standalone tool exports a balanced conjunction of cases; it is not yet an
integrated local charge-search prover.

Exactly **67 fixed evaluation schemas** precede input loading:

- 23 shared natural/list laws;
- 12 recurrence equations from the U2 folds;
- 32 recurrence equations for 16 discharge folds.

There is **no checker-soundness implication** in this mode. The family checker
and conclusion are the same defined Boolean, so the common evaluator exports
its equality to true directly. No graph-, part-, rule- or arity-specific theorem
is admitted. The fixed evaluation laws still need ordinary library proofs;
this remains an isolated experiment, not an axiom-only discharge development.

The shared evaluator now supports a concatenating fold. Its recurrence is
`fold(succ n,data) = concat(fold(n,data),row(n,data))`, with empty initial list.
Constructed concatenations remain shared term trees; indexing and length are
proved with the existing generic laws. Whole duplicate cases and repeated
subcomputations share results. Output multiplicity is preserved despite proof
sharing. Cache entries are released after the recording.

## Measurements

Report: `build/four-color/discharge-reference-v2/summary.json`.

The **121-case** batch contains:

- base catalog and complete symmetrization;
- mirror and converse of all 37 literal definitions;
- source/target specializations for arities 5 through 12;
- 29 classification examples using the actual selected rule lists.

| Scope | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Catalog and symmetrization only | 809,568 | 526,692 | 5,561,834 |
| Full 121-case batch | 4,050,220 | 2,389,524 | 27,054,659 |

The catalog-only row is a separate run with the same binary/base definitions;
it is not an exclusive attribution inside the full recording. Full-batch
export takes 1.61 s, peak RSS 399,352 KiB, used theorem slots 725,253.
Each checker takes about 0.10 s. Costs count proof recording, not the creation
of the starting definitions and fixed schemas. These are small global
compilation costs, not a prediction for thousands of local U4 searches.

The generated/exported gap includes temporary unfolding, comparisons and list
traversal. Repeated calculations already share the evaluator cache; full
symmetrization and converse data are computed once in the batch. Later local
search profiling should distinguish these reusable results from the cost of
classifying new parts, rather than multiplying whole standalone-run costs.

## Tests and remaining work

`check-four-color-discharge` checks **224 computations** with both checkers,
including constructor branches, converse failures, asymmetric three-sector
mirrors, mirror involution instances, incomplete parts, conservative comparisons,
box decoding, duplicate reuse, and arities 0, 4 and 100. The last checks that
unbounded ranges are not implemented with a finite cutoff; it does not prove
all high-degree cases of unavoidability.

Fifteen corrupt witnesses are rejected: lost duplicates, altered/reordered
catalog entries, missing mirrors, wrong fan order, invalid constructor data,
wrong converse hub/output, incorrect source/target selection, invented forced
rules, discarded unresolved rules and unsafe containment. Fixed schema
inventories are identical between large and small inputs.
Parts, hubcap, structural, encoding and structural/coloring assembly regressions
also pass after the shared evaluator change. Logs are in
`build/four-color/discharge-regressions.log`.

```
make -j2 check-four-color-discharge
python3 prover/four-color/experiment/discharge-replay.py \
  --output build/four-color/NEW-DISCHARGE-RUN
```

The driver bounds time/address space/output size and removes temporary dumps
and proofs. Only small reports remain. Workspace stays about 2.2 GB.

Next is **U4**: compile local one-/two-edge charge-bound searches. Every leaf
must be a checked arithmetic bound, incompatible part, or an explicit reducible
configuration match; an unchecked `redp` decision is not evidence. U5 presentation
coverage and U6 high-degree/global charge arguments follow. Fixed proofs
connecting mirror/converse, fit comparison, counting and charge semantics to
maps remain mathematical work, not additional per-instance admissions.

The reusable evaluator and independent checks worked well. Constructor tags
were the significant representation issue; retaining them made the converse
translation direct. A regression fixture initially reused a loop variable and
constructed the wrong negative input; it was corrected to test the intended
mirror failure. No extra reference download was needed.
