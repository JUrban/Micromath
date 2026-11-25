# Bulk table readback

For the current sorted-query implementation, inventory and full-catalog costs,
see [SortedCounts.md](SortedCounts.md). Measurements below describe the earlier
range/bulk milestone.

Implemented in `definitions/four-color/bulk-tables.c` and
`experiment/direct-ground.cpp`. This replaces size/index adapter preparation
for large tables. The smaller-table path in [BalancedLookup.md](BalancedLookup.md)
remains the default below 64 entries: compiling bulk readback for every small
size was a measured regression.

## Semantic interface

The tree constructors are set-coded Kuratowski pairs:

- `bulkTreeLeaf((key,value))` is `(0,(key,value))` in that encoding.
- `bulkTreeFork(left,right)` is `(1,(left,right))` in that encoding.

These are well-founded finite objects, unlike arbitrary opaque logical pairs.
A choice-defined valuation on `transitiveClosure(singleton(tree))` interprets
four folds: values as a balanced logical pair tree, values as a library list,
reading a table at every key, and validating consecutive natural keys. Exact
constructor checks are part of the definition. No universes are required.

The range fold records `(valid,(start,end))`. A leaf has range
`[toNat(key),natSucc(key))`; a fork requires valid children with equal adjoining
endpoints. `bulkTreeValid` additionally requires start zero. The fixed readback
schema retains this hypothesis:

```
read(tree,list(tree)) = ite(valid(tree),values(tree),read(tree,list(tree))).
```

Nine **fixed experimental mathematical schemas** remain admitted: leaf/fork
laws for the three unary folds, two read laws, and guarded readback. Their
mathematical proofs are deferred. No shape, key, table or graph instance is
admitted. Ordinary axioms and the kernel are unchanged.

## Proof generation

For each used size, construct one balanced symbolic keyed tree whose leaf
values are projection paths from X. Prove its fold results and validity by one
shared traversal. Specialize readback and split each parent equality into two
child equalities. Each leaf is already a native application theorem

```
projection = structureAt(symbolicList,numeralKey).
```

The tree compiler shares fold applications and checks supplied child facts.
Reader specialization uses native substitutions with an explicit invariance
fact. It must not depend on the recipe vocabulary introduced by another
consumer: that previously changed the spelling of an intermediate keyed tree.

Concrete data still use ordinary balanced singleton/concat lists plus the
checked pair view described in BalancedLookup.md. **This does not yet replace
those two representations with one primary input tree.** Runtime lookup keeps
its existing two-call native path, with zero calls on a retained exact cache
hit. The change is to symbolic preparation, shared across tables of a size.
Small sizes still use their cheaper per-index preparation.

## Measurements and controls

[CountIndex.md](CountIndex.md) records the complete 633-graph costs, including
the subsequent numeric-range optimization. Bulk readback alone reduced exported
steps from 120,343,881 to 119,466,608. Forcing bulk on every size increased them
to 121,325,139, so that option is not the default.

In the warmed powers-of-two stress test, preparation for size 1,024 fell from
381,901 to 100,876 calls. Concrete view construction remained 6,656 calls and
lookup remained 2,047 calls. A second distinct table reused preparation entirely.
This is a lookup stress measurement, not an extrapolation to the catalog.

- Default: bulk for sizes at least 64.
- `MM4CT_BULK_LOOKUPS=1`: force bulk from size 2 for comparison/testing.
- `MM4CT_BULK_LOOKUPS=0` or `MM4CT_PAIR_ADAPTERS=1`: per-index preparation.
- `MM4CT_NUMERIC_LOOKUPS=1`: original numeric lookup path.

The fixed admission inventory is unchanged by these switches. Tests cover
empty/singleton/uneven/power-of-two shapes, pair-valued leaves, a second table,
repeated queries, out-of-range indices and invalid duplicate/gapped/reversed
keys. Raw diagnostic certificates pass both checkers, so diagnostic facts are
not removed by export pruning.
