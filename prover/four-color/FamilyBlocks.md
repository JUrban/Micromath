# Families of Kempe consequences: cf219 investigation

The follow-up [optimization trials](KempeOptimizations.md) improve the concrete
baseline below by a further 16%, and investigate sharing matching-cover shapes.

The question is whether whole families of boundary colorings can share one
Kempe argument, without paying more to manipulate the abstraction than it saves.
This experiment tests that on **all 11,794 cf219 targets**, including their shared
predecessors. It is not just a sample of early or easy derivations.

The family search is an untrusted, exhaustively audited finite computation.
It introduces no symbols or assumptions into the ordinary theory. The separate
kernel measurement below uses the existing [admitted-lemma experiment](ListFlips.md),
with singleton conclusions; it does **not** certify the new family rules.

## Representation and argument

A family consists of a list of allowed-color masks, intersected with proper
cyclic boundary colorings. The first boundary color is zero. Keep all six global
palette permutations fixing zero as views of the same theorem. Noncanonical
members of a family remain legitimate labeled colorings; they are not renamed
independently without evidence.

For a chosen color direction `d`, each position of a derived family stays in
one of the complementary pairs `{0,d}` and its complement. Thus every member
has the **same active boundary transitions**, and the same set of noncrossing
matching cases. Within a run of one pair, properness forces alternating colors;
a run has one binary phase. The run containing position zero stays fixed.

The family-level rule requires:

1. The domain masks respect this fixed pair-group pattern.
2. The selected physical flips cover every compatible noncrossing matching.
3. Each selected flip, followed by one fixed palette permutation, maps the
   **entire source family into one earlier proved family**.

Then every source member is good. Different matching cases may use different
flips or predecessor families, but they cannot silently choose a different
proof for each completion of a partially specified coloring. Good here has the
same exterior-repair meaning as in the concrete Kempe experiment.

For this representation, condition 3 has a direct sufficient check: transform
source masks by the flip and palette, then check position-wise inclusion in the
parent masks. This is conservative: the properness guard can make additional
inclusions true, but this prototype does not exploit them.

The eventual theorem should manipulate mask lists and inclusion predicates;
it need not enumerate all their members. The experimental auditor *does*
enumerate members to test this proposed interface independently.

## Seeds compress substantially

cf219 has eight interior vertices. Seven of its fourteen boundary vertices have
just one interior neighbor. Fixing a proper interior coloring therefore often
leaves three allowed colors at such a boundary vertex, before imposing the
boundary cycle's inequalities.

The **768 proper labeled interior assignments** reduce to **74 distinct
boundary-mask families modulo the six palette views**. Their union is exactly
all **15,180 direct-extension boundary palette classes**, including 3,322 of
the targets. The program checks equality with the zero-step seed set computed
by the reference H/Y construction; it does not merely check a few representatives.

This is a substantial representational saving at the seeds. Proving one family
from its fixed interior assignment is a natural reusable interface. It does
not imply that later Kempe closure admits equally large families.

## Whole-consequence experiments

The source order and color direction come from the existing cf219 witness.
The new search can choose different earlier predecessors and flip covers.
Afterward the proof DAG is pruned to the requested targets.

| Strategy | Retained Kempe nodes | Selected flips | Matching cases | Extra union nodes |
|---|---:|---:|---:|---:|
| Original explicit witness | 54,038 | 685,826 | 1,817,801 | 0 |
| Widen families, keeping original covers | 53,451 | 678,579 | 1,795,420 | 0 |
| Reselect covers, singleton conclusions | 50,551 | 250,928 | 1,711,620 | 0 |
| Reselect covers for whole families | 49,166 | 244,012 | 1,650,049 | 0 |
| Also merge compatible families | 50,752 | 252,741 | 1,677,448 | 131,671 |

These counts are mathematical/computational obligations, **not kernel steps**.
All variants have the same target set. New variants initially have all 15,180
seeds available; the original pruned witness contains only 15,096 of them. A
control restricted to those original seed states gives 50,557 Kempe nodes and
250,999 flips, so the additional 84 available seeds explain very little of the
cover-selection saving.

The family-aware search starts with a singleton and tries freeing each
nonanchored alternating run. It keeps the freedom only if all matching cases
still have a flip whose entire image fits one existing family. The final cover
is selected greedily, then redundant choices are removed. At a member coloring,
the lookup retains incomparable parent families rather than only the largest.
The search is deterministic but does not claim optimal cubes, covers, or DAGs.
It currently tries only the original direction and publication order.

There are 47,836 singleton, 1,105 two-member, 217 four-member, and 8 eight-member
Kempe families in the retained family proof. Thus **97.3% of its Kempe nodes are
still singletons**. Relative to reselected singleton covers, abstraction removes
2.74% of nodes and 2.76% of flip branches, before accounting for its extra costs.

One genuine eight-member example is

```
[0, 1, 0, 1, a, 2-a, 3, b, 1, c, 2-c, 3, 1, 3]
a, b, c independently in {0,2}
```

One direction (`d = 2`) and **five fixed flips** prove the entire family, covering
all **42 matching cases**. All five images fit two earlier seed families. The
report includes the actual masks, palette permutations and predecessor domains.
This is a shared argument for eight states, not eight independently checked
arguments hidden behind one name. Such examples exist, but are uncommon in this
particular search.

## Accounting for the abstraction

For the family run, the conservative inclusion interface requires **3,416,168
position checks** (`14 * 244,012`) and **688,324 group-pattern checks**
(`14 * 49,166`), besides flip/cover handling and theorem transport. These are
interface obligations, not measured costs of a kernel implementation. Some can
be fused or shared, but they must not be counted as free.

The extra merge rule is deliberately simple: if two families have identical
masks everywhere except one position, union that position's masks. Their proper
coloring sets have exactly that union, so two established family facts suffice.
Even this inexpensive rule does not pay in the tested greedy closure: the
retained DAG adds **131,671 union proofs**, with up to **1,843,394 position checks**,
and ends with slightly more Kempe branches than singleton reselection.
Exploration constructs 273,191 unions; unused ones are removed from the count
above. This mode remains an experiment, not a recommended default.

Host search costs, including member audits:

| Strategy | Wall seconds | Peak RSS MiB |
|---|---:|---:|
| Original-cover widening | 0.74 | 97.4 |
| Singleton cover reselection | 5.84 | 128.1 |
| Family-aware cover reselection | 9.27 | 125.0 |
| Family-aware plus unions | 26.23 | 1126.1 |

Runs are sequential, capped at 1.5 GiB, 125 seconds externally, and one million
constructed blocks. Measurements include exploratory work, not just the
retained DAG. This is one measured run per mode, not a timing benchmark.

## A separate saving: choose covers before individual predecessors

The original exporter first chose the minimum-depth predecessor for **each
matching**, then compressed flips while preserving those choices. That prevents
a single flip from covering multiple cases when its predecessor was not the
individually preferred one. It also excludes earlier facts with greater depth.

The new singleton search considers all available earlier predecessors when
selecting the cover. Acyclicity still follows from publication order. The
tradeoff is larger maximum derivation depth: **874 versus 462**, but much less
proof work. No family abstraction is needed for this improvement.

The optimized singleton DAG was exported through the unchanged list-flip
kernel experiment and checked by both the main and independent checker:

| Mode | Generated calls | Exported steps | Certificate bytes | Generation seconds | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|
| Previous, no cache/raw | 22,295,076 | 22,295,076 | 336,463,846 | 2.82 | 318.5 |
| Reselected, no cache/raw | 9,177,676 | 9,177,676 | 137,372,716 | 1.07 | 195.5 |
| Previous, 65,536-entry cache/pruned | 15,318,790 | 11,748,706 | 183,925,826 | 8.12 | 1699.3 |
| Reselected, same cache/pruned | 6,716,628 | 5,175,918 | 79,825,656 | 3.39 | 850.0 |

Generation excludes prefix construction and final dependency export. Total
reselected exporter wall times are 1.51 seconds raw and 4.22 seconds pruned;
the latter certificate checks in about 0.29 seconds in each checker. Host cover
search is an additional 5.84 seconds. The assumptions are the same *kind* of
interfaces as before, not a byte-identical admitted prefix: selected cover
schemas change, and the seed hypothesis now uses 15,078 concrete seeds rather
than 15,096. It still implies goodness of all 11,794 targets.

The new assumed prefix has 58,323 equations, including 14,078 cover schemas;
its 807,685 theorem slots occupy 25,846,170 dump bytes. These assumptions have
not been proved in the ordinary theory. The pruned replay uses 1,061,526 slots.
The smaller prefix and proof do not account for future mathematical preparation,
seed certification or the final Four Color Theorem assembly.

## Conclusion and next decision

Constraint families are attractive for the initial colorings and do support
some nontrivial simultaneous Kempe consequences. This experiment does **not**
yet show an essential reduction of the full Kempe closure through abstraction.
In particular, seed compression must not be extrapolated to later rounds.

The useful immediate result is cover reselection, with an independently checked
55.9% reduction in exported singleton steps. Keep that as the stronger baseline
for subsequent investigations. Preserve compact seed predicates. Do not replace
the concrete pipeline with eager family unions on these measurements.

A stronger family language would need to preserve correlations or disjunctions
that the domain-mask representation loses. That would introduce inclusion,
combination, and matching-coverage proofs, and could repeat the expensive
set-tree operations already measured in [Sharing.md](Sharing.md). A worthwhile
next experiment should exhibit a substantial repeated relation in actual later
states and count its shared proof operations, rather than merely compressing
the state table or naming an arbitrary union.

## Reproduction and tests

```
make -j2 check-four-color-families check-four-color-flips
python3 prover/four-color/experiment/family-survey.py --kernel
```

The survey uses the saved cf219 closure table/witness and graph figure data;
paths are configurable with `--table`, `--witness`, `--graph`, and `--output`.
If the witness is missing, recreate it with the `swap-cost --certificate-input`
command in [ListFlips.md](ListFlips.md). It downloads nothing. It leaves small
reports and logs, deleting large experimental dumps/proofs after both checks.
Current complete report: `build/four-color/cf219-family-survey/summary.json`.

`family-blocks.cpp` also supports `--audit` (dump every proof block; use on small
fixtures) and `--export-singletons FILE` (convert a singleton search to the
existing list-flip witness format). `--witness-seeds` is the seed-availability
control, used with `--synthesize --singleton-output` and without unions.

The regression independently constructs small graph closures and enumerates
every reported family member, matching case, parent palette view, and exact
union. It checks seed-set disagreement is rejected, and exports the new
singleton witnesses through both kernel checkers. Full cf219 families also
undergo member and cover audits inside the C++ search. No standard axioms,
kernel, implementations, or Mathematics.md were changed.
