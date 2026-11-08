# SMT proof implementation and measurements

For the end-to-end proving workflow, see [README.md](README.md).
This document covers the congruence backends, proof costs, and optimization history.
Run commands from the repository root.

## November 3 resource reports

The `smallest-input`, `smallest-replay`, and `zero-lemmas` archives report
`Proof export: out of memory` at revision `ac052d9`, with a 3 GiB address-space
limit, a 256 MiB output-file limit, and a 30-second timeout. All three failures
were reproduced on that revision from the checksum-verified saved inputs.

At revision `43d852d`, after the SAT sharing and dependency optimizations,
the first two complete with the default compact exporter under those limits.
Their certificates independently replay successfully:

| Case | Executed steps | Compact exported steps | Compact bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| smallest-input | 18,800,282 | 15,494,592 | 191,787,421 | 1,625 MiB |
| smallest-replay | 12,891,557 | 10,663,810 | 130,345,869 | 1,218 MiB |
| zero-lemmas | incomplete | incomplete | 8 | 2,276 MiB |

The remaining failure is proof-history storage, not live kernel theorems or
congruence closure. Diagnostic instrumentation found 16,777,216 unique facts
when the exporter tried to double its fact array to 33,554,432 entries.
Each `Fact` occupies 88 bytes: the requested array is 2,816 MiB, and the hash
table already occupies another 512 MiB. Together these exceed the 3 GiB
address-space limit even before other allocations. The eight-byte output is
just the header: compact export waits until completion to write instructions.

All three complete using `--raw`, and all three raw certificates were
independently accepted by `check-solution`:

| Case | Raw exported steps | Raw bytes | Peak RSS | Generation time |
| --- | ---: | ---: | ---: | ---: |
| smallest-input | 18,800,282 | 233,535,768 | 57 MiB | 6.0 s |
| smallest-replay | 12,891,557 | 159,485,655 | 50 MiB | 4.5 s |
| zero-lemmas | 50,141,104 | 635,858,872 | 119 MiB | 18.4 s |

These timings use the local default build and include slot-statistics logging;
they are not portable performance guarantees. The zero-lemma raw run needs
a larger file limit: with the original cap it terminates with `SIGXFSZ` at
exactly 268,435,456 bytes. The successful run kept the 3 GiB address-space
limit and raised only the file cap to 1 GiB. `.ump.zst` can also be combined
with `--raw`, though compression adds runtime; it was not timed here.
The zero-lemma run uses at most theorem slot 195,878, despite exporting over
50 million operations.

Thus the recent optimizations resolve two reports under their original limits.
The third still exceeds the default exporter's memory budget; `--raw` avoids
that retained history but trades it for a larger certificate. Bounded-memory
compaction or more compact proof-history storage would require further work.

## Signed SAT propagation: implementation and measurements

The signed absorption approach is now used by both LRAT frontends. The
implementation is in `prover/logic/signed.c`; every template is formally
derived from the Boolean axioms with ordinary kernel equality rules. Difference,
reverse implication, and NAND are definitions. No axioms or checker rules
were added. The traversal retains the existing balanced order rather than
sorting signs.

Facts remain `M = And(M,A)` or `M = Diff(M,A)` from inference to inference.
OR, implication, reverse implication, and NAND templates cover every leaf
polarity. Direct global-clause unit templates consume the global truth without
CNF weakening. Warm joins cost eight kernel operations; warm unit inferences
cost nine, including for global clauses. Splitting a negated clause into both
child assumptions also costs eight. These bounds are asserted by
`tests/sat/test-signed.c`, whose entire recorded derivation is independently
replayed. The original dump encoding is preserved: importing a signed binary
body for an existing clause symbol costs four or five operations, rather than
rebuilding its ancestors. Learned clauses use the signed constructors directly.

The following comparison used the same saved CNF/Primo, challenge dump, and
text LRAT files for the previous executable and the new executable. Every
successful raw and compact certificate was accepted by `check-solution`.
Raw proof bytes and times include preparation and final challenge closure.
MB below means 1,000,000 bytes.

| Problem | Executed steps before → after | Reduction | Raw MB before → after | Raw generation seconds before → after |
| --- | ---: | ---: | ---: | ---: |
| PHP 6/5 | 80,699 → 56,915 | 29.5% | 0.735 → 0.532 | 0.025 → 0.016 |
| PHP 8/7 | 6,428,764 → 4,088,769 | 36.4% | 69.11 → 45.06 | 1.75 → 0.85 |
| smallest-input | 18,800,282 → 12,219,505 | 35.0% | 233.54 → 160.25 | 4.55 → 2.52 |
| smallest-replay | 12,891,557 → 8,310,075 | 35.5% | 159.49 → 108.28 | 3.04 → 1.79 |
| zero-lemmas | 50,141,104 → 31,991,067 | 36.2% | 635.86 → 423.09 | 11.56 → 6.83 |

Raw generation peak RSS for zero-lemmas fell from about 120 MiB to 71 MiB.
Times are local samples, not portable guarantees. Compact export gives:

| Problem | Exported steps before → after | Compact bytes before → after |
| --- | ---: | ---: |
| PHP 8/7 | 5,332,500 → 3,823,362 | 53,042,657 → 38,338,139 |
| smallest-input | 15,494,592 → 11,763,541 | 191,787,421 → 148,880,064 |
| smallest-replay | 10,663,810 → 7,870,825 | 130,345,869 → 97,796,224 |

Zero-lemmas still exceeds the compact exporter's 3 GiB address-space limit
in both versions. Its new raw certificate was verified with a 1 GiB file cap;
it still exceeds the reports' original 256 MiB output cap. The successful
compact runs use less memory: smallest-input fell from about 1,625 to 1,299
MiB, and smallest-replay from 1,219 to 838 MiB.

There is a small-proof tradeoff. Preparing all polarity templates adds roughly
2,500–3,400 library operations, depending on the surrounding recipe library.
For `cejtin`, library/CC/SAT work changes from 7,067/288/233 to 9,547/288/240;
the compact proof grows from 3,511 steps / 31,176 bytes to 3,641 / 32,376.
For `unsat5`, compact size grows from 542 steps / 2,928 bytes to 600 / 3,252.
A 256-literal single-unit fixture executes 13,765 → 17,417 operations despite
its RUP phase improving from 6,173 to 5,424: preparation and imported global
unit certificates dominate that example. Longer chains improve modestly:
the 1,024-unit chain uses 85,585 → 83,690 operations, and the width-256 chain
197,222 → 182,368.

Logs, baseline executables, the measurement script, and JSON tables are under
`build/signed-benchmark/`. Generated large certificates were removed after
verification. The complete test suite passes; SAT regression tests also cover
needed clauses derived after a global contradiction, repeated literals,
deletions, constants, malformed hints, and both raw and compact replay.

## Signed SAT leaf templates: application-cost study

The preliminary calculation below motivated the implementation above; its
tree formulas exclude setup and finishing. Let `D(m,a) = m && !a`. Use the fixed forms
`m = And(m,a)` for a true atom and `m = D(m,a)` for a false atom. Compound
Boolean expressions use the same two forms. The negative form expresses
`m => !a`, just as `false = And(m,a)` does, but leaves `m` available when
consumed inside a substitution.

A small symbolic model checked 39 schedules against the exact operand
conditions of `rule_substitute1/2`, and checked each assumed Boolean identity
on all assignments. The implementation subsequently supplied formal kernel proofs.
The scripts are in `build/sat-representations/count.py` and `leaves.py`.

| Clause node | Facts falsifying its literals | Combine false facts | Infer either remaining literal |
| --- | --- | ---: | ---: |
| `A || B` | `!A`, `!B` | 8 | 9 |
| `A => B` | `A`, `!B` | 8 | 9 |
| `B => A` | `!A`, `B` | 8 | 9 |
| `nand(A,B)` | `A`, `B` | 8 | 9 |

Every inferred literal is already in the fixed form expected by every other
template, including when its polarity changes between occurrences. There is
no conversion between scalar truth and absorption certificates at leaves or
between internal nodes. The counts include four packing operations with a
cached pair and diagonal projection certificates. First preparation of that
pair and its projections adds five operations per node. They exclude library
preparation, obtaining the parent's premise under the current mask, aliases,
and the final contradiction or learned-clause conclusion. Sharing can further
reduce counts; these are explicit schedules, not optimality lower bounds.

Writing `F+(m,a)=And(m,a)` and `F-(m,a)=D(m,a)`, let `G(a,b)` be the disjunction
of literals with signs `s,t`. The two uniform identities are:

```text
D(m,G(a,b)) = F[-t](F[-s](m,a),b)
F[t](F[-s](m,a),b) = F[-s](And(m,G(a,b)),a)
```

The first consumes the two falsifying facts. The second consumes the parent
truth and one falsifying fact, and produces the remaining literal's signed
absorption certificate directly. Swapping the roles of `a,b` covers the other
direction. A family storing positive/negative facts as `false = D(m,a)` /
`false = And(m,a)` instead has 9/10-operation schedules; the family storing
`true = Impl(m,a)` / `true = Nand(m,a)` also has 9/10. The 10-operation
schedules additionally assume cached simple zero/identity instances per atom.

Sorting signs and encoding `(A && B && C) => (D || E || F)` fits the same
scheme. An AND node combines two true children in eight operations and
infers a false child from a false parent and a true sibling in nine. OR nodes
and the implication root use the templates above. For a binary tree with
`n >= 2` literal occurrences and a unique unassigned occurrence at depth `h`,
the unshared warm traversal costs are therefore:

```text
all literals falsified: 8*(n-1)
one literal inferred:  8*(n-1) + h
```

Both formulas exclude the setup and finishing costs noted above. Empty sign
groups should not introduce redundant roots: use OR directly for all-positive
clauses, or NAND over conjunction groups for all-negative clauses. Unit and
empty clauses need their own cases. Repeated unassigned occurrences need
normalization or separate templates, as in the current prover.

Sign grouping alone does not reduce the number of binary nodes. It changes
the inferred literal's depth, which can help the smaller sign group and hurt
the larger one. It could also expose shared antecedents/consequents across
clauses, but that benefit has not been measured. Explicit negation nodes can
already be eliminated from arbitrary balanced clause trees: choose OR,
implication (in either orientation), or NAND according to the signs of the
children. The previous `descend_unit` converted a false-product conclusion
back to absorption with `sat_finish` between levels; the implemented uniform
templates avoid those conversions independently of sign sorting.

## Complete proof measurements

Measured with the bundled CaDiCaL, including all preparation, before the
per-RUP sharing described below:

| Original challenge | Kernel steps | Exported steps | Bytes |
| --- | ---: | ---: | ---: |
| example | 4,079 | 2,063 | 16,640 |
| branching | 7,449 | 3,710 | 33,855 |
| cejtin | 7,599 | 3,511 | 31,176 |

For `cejtin`, the reported executed-work categories are:

| Category | Kernel steps | Contents |
| --- | ---: | --- |
| Library preparation | 7,076 | Equality metadata, SAT helpers, and generic templates derived on first use |
| CC checking | 288 | Source term setup, source-function lemmas, and the two conflict proofs |
| SAT checking | 235 | Atom/clause setup, global-clause registration, five RUP additions, and the final challenge conclusion |

These categories sum to 7,599. Library preparation is classified by what is
being proved, not when it happens: generic templates first derived inside a
CC or SAT operation are charged to the library. Nested template builds are
counted once. A template fixed to a source function is problem-specific and
stays under CC; generic library lemmas it needs are still accounted separately.
Only needed templates are prepared, so library cost can vary between problems.

The counts cover kernel proof generation, not parser or union-find runtime.
The exported total follows certificate slicing; it is not split by category.
The shared LRAT engine returns structured counters to its caller rather than
printing them itself. `smt/prove-lrat` shows the summary above; `sat/prove-lrat`
retains its detailed hint and disjunction counters.

## RUP costs and slot allocation

The November 3 replay reproductions exposed two separate issues:

* Goel's first learned unit was already globally known. Weakening
  `false = M && L` by `L` must return `false = (M && L) && L`, keeping the
  new assumption term explicit. The template evaluator instead used the
  supplied fact again in the conclusion and returned `false = false && L`.
  Supplied facts now simplify inner derivation steps; the outer application
  and conclusion arguments retain their normal shapes. Memo entries track
  dependence on supplied facts, so unaffected evaluations remain shared.
  The analogous absorption case is covered too.
* Some CaDiCaL builds enable bounded variable addition, introducing extension
  variables outside the supported RUP format. `prove-cnf` now explicitly passes
  `--no-factor`. Existing extension traces are rejected with their file/line
  and regeneration instructions; no extension or RAT rule was added.

The original Goel trace independently replays with 602,370 exported steps
(7,910,209 bytes). Regenerating SEQ with the corrected solver invocation gives
782,398 exported steps (10,483,002 bytes). Both raw proofs independently replay
as well. Small regression fixtures cover both unit polarities without needing
the large local reproduction archive; solver tests check the explicit option.

A **RUP clause addition** is a whole learned-clause derivation, potentially
containing many unit hints and one contradiction hint. The hint counters
classify the implementation under its current assumptions, not the high-level
mathematics. In `cejtin`, **four binary clauses derive four learned units**.
The implementation derives those units directly from globally known literals,
without negating the proposed unit first. These are counted as four unit hints.
The last inference uses a ternary theory clause to derive the empty clause,
counted as one contradiction hint. All binary hints use dedicated paths,
including terminal conflicts, global theory clauses, and repeated literals.

The complete cost is 7,076 library steps, 288 CC steps, and 235 SAT steps.
The library includes 2,029 steps preparing equality substitution for `let`,
2,915 for equality transitivity under an assumption, and 2,132 for metadata,
Boolean helpers, conjunction descent and other shared rules. These are generic
proofs prepared once, not costs of repeatedly processing a concrete clause.

The 235 SAT steps break down as follows:

| Work | Kernel steps |
| --- | ---: |
| Original CNF-to-clause absorption theorems | 81 |
| Two initial global unit facts | 26 |
| Four binary-clause inferences | 85 |
| Final ternary-clause contradiction | 37 |
| RUP environment and negated-candidate assumptions | 0 |
| Converting the learned units to their global form | 0 |
| Final challenge conclusion | 6 |

Conjunction descent prepares two generic lemmas once, costing **135 library
steps** in this run. Their concrete instances share `pair(cnf,A)`, its
projection proofs, and the reductions of `A && B` to the actual node and of
`cnf && node` to `cnf`. Two final kernel substitutions yield both child
absorptions. Each conjunction node costs **13 operations**: nine for packing
and projections, two for those reductions, and two for the child conclusions.
For six clauses, the five nodes cost 65; fixed setup costs 16, totalling 81.
Previously separate child instantiations cost 126 per problem.

Packing `(A,B)` and using `cnf` as the other argument was also tested. Its
per-node cost was the same 13, but its generic lemmas were slightly costlier:
`cejtin` used four more library steps, one more instance step, and ten more
exported steps than the retained packing. Sharing the two instantiations is
the saving; changing which pair is packed is not required.

The standalone clause benchmark starts without the SMT prover's already
prepared Boolean helpers. It reports its entire **347-step library** separately
from concrete CNF instances. For at least two clauses in these fixtures, the
instance cost is `20 + 13 * (clauses - 1)`; its fixed setup is four steps higher
than the SMT case because it has no cached X/Y identity proofs.

| Clauses | Library steps | Instance steps |
| --- | ---: | ---: |
| 64 | 347 | 839 |
| 128 | 347 | 1,671 |
| 256 | 347 | 3,335 |
| 1,024 | 347 | 13,319 |

Negated learned clauses use the dual shared descent. Given
`false = environment && (A || B)`, both child facts are obtained by instantiating
the existing identities
`environment && child = (environment && (A || B)) && child` together. The pair
`(environment,A)`, its projections, and the parent-falsity proof are shared.
Each OR node costs **23 executed steps instead of 35**: nine for packing and
projections, two to consume the clause definition and parent fact, eight to
instantiate `false && child = false`, and four for the two conclusions.
An already-defined packing pair saves one step. No new library lemma is needed.
For a fresh clause with k leaves, the splitting traversal is linear, with
`k-1` internal nodes; creating the initial negated-clause environment and
canonicalizing any aliases are separate costs.

In an isolated measurement before making binary propagation the default,
the regression in `tests/sat/test-lrat.py` learns `(x1 || x2)` from
`(x1 || x2 || x3)` and `(x1 || x2 || !x3)`, then refutes the CNF using the
other three binary XOR clauses. The **library remains 1,549 steps** (including
generic templates built lazily); **per-problem work drops from 501 to 489**.
The latter consists of 72 initial clause-proof steps, 409 concrete RUP steps,
and eight conclusion steps. The CLI's chronological RUP count is 555 because
it also includes 146 steps preparing a generic binary-unit template.

| Learned clauses tested | Executed before → after | Exported steps | Bytes before → after |
| --- | ---: | ---: | ---: |
| One binary, then units/empty | 2,050 → 2,038 | 1,233 | 9,321 → 9,345 |
| Widths 4 down to 1, then unit/empty | 2,711 → 2,639 | 1,723 | 13,732 → 13,710 |
| Widths 16 down to 1, then unit/empty | 12,336 → 10,896 | 7,962 | 72,090 → 72,090 |

The exporter already shared these repeated premises, so its step counts stayed
unchanged. Small byte differences come from theorem-slot encodings. Both raw
and compact certificates are independently replayed. The `cejtin` figures
are unaffected by this optimization: it learns only units and the empty clause, bypassing
this splitting traversal entirely.

Initial unit extraction directly consumes `cnf = cnf && L` using one of:

```
false = (X && Y) && !Y
false = (X && !Y) && Y
```

The second form handles negative literals without constructing or eliminating
a double negation. Both follow from the existing complement and associativity
proofs; preparing their final shapes costs eight additional library steps in
this run. A shared proof `false = false(cnf,cnf)` costs four steps once, then
adapts to each instantiation in two steps. With this cache ready, plain positive
and negative literals cost five and six calls respectively. Each named-clause
alias adds five calls. Thus `cejtin`'s two named negative units cost 15 and 11
steps, down from 22 each; the net reduction including preparation is ten steps.
The alias conversions are checked kernel proofs, not unchecked substitutions.

The five RUP additions themselves cost 304 steps:

| Learned clause | Hint clause width | New library template | Concrete inference |
| --- | ---: | ---: | ---: |
| `a != b` | 2 | 97 | 28 |
| `primo_cnf_0` | 2 | 111 | 19 |
| `a = x` | 2 | 112 | 19 |
| `x = c` | 2 | 0 | 19 |
| Empty clause | 3 | 0 | 37 |

The masked binary template consumes `M = M && (A || B)` and
`false = M && A` directly to produce `false = M && !B`. A separate global
template consumes `true = (A || B)` without constructing a masked absorption:
`M && (!B && (A || B)) = (M && A) && !B`. The true clause simplifies its
inner factor to `!B`. Both orientations are prepared lazily. There is also a
two-parameter template for `(A || A)`, requiring no packed triple.

With warmed clause certificates, the measured core costs are:

| Case | Positive inferred literal | Negative inferred literal |
| --- | ---: | ---: |
| Masked binary unit | 14 | 16 |
| Global binary unit | 18 | 20 |
| Repeated-literal binary unit | 7 | 9 |

These exclude obtaining premises and preparing templates. A new binary
packing costs five more operations; global clauses additionally unfold their
truth certificate once for three operations. Thus the first negative global
unit in `cejtin` costs 28, and its other three positive units cost 19 each.
The raw global truth and pair-projection certificates are retained per clause.
Terminal binary conflicts consume both false facts directly: warmed cores
cost 12 steps for an absorption premise, or 16 for a globally true clause.
The final ternary contradiction still costs two distribution nodes (28) and
removal of its globally true clause (9).

`proof_recipe_template` returns the checked generic theorem itself, avoiding
an identity instantiation just to obtain the template for a specialized caller.
Its derivation is charged entirely to library preparation. Reading an already
cached template performs no kernel operation.

The previous 1,090-step SAT path rebuilt global unit facts after deriving them,
unnecessarily weakened by `true` at the final contradiction, processed singleton
aliases through general clause machinery, and finished an empty clause after
already proving the CNF false. It also instantiated conjunction-descent lemmas
before doing extra equality conversions. Now those lemmas consume existing
node definitions and absorption facts during instantiation. Learned units keep
`false = cnf && !literal` directly; future unit hints use that fact, so the
unused absorption conversion and wrapper definitions are omitted.

Direct binary propagation is now the default, including when it increases
one-time preparation. Compared with the earlier contradiction-based `cejtin`
path, library work rises from 6,752 to 7,072, while problem-specific SAT work
falls from 417 to 235. Total generation rises by 138 steps; export rises from
3,479 to 3,503 steps (30,915 to 31,351 bytes on the measured dumps). Generic
preparation is amortized across further uses of these templates. Every hint ID
is still validated, including hints following a directly established unit.

The original binary unit path cost 81–84 kernel operations on the chain
fixtures. A representative 81 consisted of 1 for the extra mask, 16 for its
complement contradiction, 18 for weakening the known literal, 14 for
fused distribution, 26 for two absorption weakenings, and 6 for closing and
unfolding the result. A later conflicting binary hint cost 30 separately.

The specialized path proves the generic identity

```
((M && (A || B)) && !B) = ((M && A) && !B)
```

once, with its symmetric counterpart when needed. Given `M = M && (A || B)`
and `false = M && A`, its instantiation directly produces
`false = M && !B`. It costs 32–35 operations for a new binary clause on those
fixtures, excluding the one-time lemma preparation. Of these, 13 extend the
clause absorption to the RUP environment; the remainder applies the combined
lemma. Once the clause's pair/projection certificates are cached, that
application costs 14 operations (16 for an inferred negative literal, including
double-negation elimination). No equality predicate or modus ponens is used.
Global theory clauses supply their truth directly rather than a CNF premise.
The general distributive path remains for longer clauses and duplicate units.

Both paths have linear kernel-operation counts in the processed clause size.
The C traversal visits the balanced tree once, not once per leaf. Global facts
are weakened at most once per literal per RUP derivation, and duplicate leaf
facts at most once per hint. Term and clause lookup use hash tables.

The theorem allocator formerly used a logarithmic free-range tree. It now
uses segregated free lists, boundary lengths for merging adjacent ranges, and
fixed-size bitmaps. Selection and coalescing take constant time; marking and
releasing a block take linear time in its size, with amortized table growth.
Scratch slots also record their owning frame, avoiding a frame search when
returning a result. Allocation need not choose the lowest free address; large
size bins may skip a fitting range behind a shorter head rather than scan it.
All live and reserved slots remain protected.

Earlier measurements on the same 4,096-variable chain (8,190 unit hints),
before the subsequent learned-unit and conjunction-descent improvements above,
with the default build and local median elapsed times:

| Version | Time | Executed steps | Exported steps | Proof bytes |
| --- | ---: | ---: | ---: | ---: |
| Before | 1.03 s | 1,254,912 | 729,390 | 9,298,818 |
| Free-list allocator only | 0.45 s | 1,254,912 | 729,390 | 9,298,818 |
| Allocator and binary lemma | 0.30 s | 853,741 | 434,634 | 5,631,210 |

The RUP portion alone falls from 671,938 to 270,767 executed steps, including
lazy lemma preparation. All exported certificates were independently replayed.
Before the default-path change above, the binary unit helper alone did not
change `cejtin`: it was used only when a hint
infers an additional unit within the current environment. The separate
round-trip removal and descent improvements above reduce its SAT work.

## Recursive binary propagation through wider clauses

For a unit hint with one occurrence of the remaining literal, propagation now
walks the balanced OR tree toward that literal. At each fork it:

1. Proves `false = M && sibling` by distributing **M itself** over the other
   subtree and consuming its false leaf facts.
2. Uses the binary unit template to prove `false = M && !selected`.
3. If the selected subtree is not a literal, converts this to
   `M = M && selected` and descends again under the same M.

A globally true theory clause uses the global binary template at the root;
subsequent levels use masked absorption. Sibling subtrees are disjoint, so
every false leaf and every node in those subtrees is visited once. Finding
the selected leaf is also linear, using the existing postorder node array;
there are no repeated subtree searches. Only the logarithmic selected path
needs binary instantiations and absorption conversions. The old method
weakened all false facts by the extra assumption `!unit` and distributed
`M && !unit` through the entire clause.

The intermediate conversion has a specialized instantiator for
`and = X && !(X && !Y)`. One reusable slot holds `M = M && true`.
With that identity cached and an existing complement definition, a conversion
costs six kernel calls, or eight for double-negation elimination. It introduces
no new axioms, equality predicates or modus-ponens steps.

If the remaining literal occurs more than once, it can occur in both children,
so neither child is necessarily false under M. Those clauses retain the general
masked propagation path. Binary duplicate-literal and terminal contradiction
shortcuts remain unchanged.

Measured against the preceding implementation, with identical input dumps and
LRAT files; counts include all library and problem preparation:

| Workload | Executed steps, before → after | Exported steps, before → after | Proof bytes, before → after |
| --- | ---: | ---: | ---: |
| Pigeonhole 6/5 | 142,591 → 97,852 | 88,248 → 65,951 | 824,555 → 623,814 |
| Pigeonhole 7/6 | 1,227,761 → 826,447 | 776,297 → 579,748 | 7,392,358 → 5,536,297 |
| Pigeonhole 8/7 | 11,019,253 → 7,285,172 | 7,158,701 → 5,333,111 | 70,162,589 → 53,039,125 |
| Goel reproduction | 1,268,391 → 1,185,070 | 602,370 → 578,964 | 7,910,209 → 7,608,781 |
| SEQ reproduction, `--no-factor` trace | 1,240,003 → 1,090,339 | 782,398 → 705,151 | 10,483,002 → 9,471,832 |
| 32 wide unit hints, width 4 | 10,215 → 8,206 | 7,168 → 6,032 | 64,859 → 54,858 |
| 32 wide unit hints, width 16 | 28,750 → 20,981 | 18,049 → 14,609 | 166,457 → 135,376 |
| 32 wide unit hints, width 64 | 102,886 → 69,773 | 61,559 → 46,599 | 574,081 → 437,132 |
| 32 wide unit hints, width 256 | 399,430 → 262,637 | 235,609 → 172,265 | 2,223,701 → 1,632,864 |

Preparation is not free: one cold width-4 unit hint raises total execution from
1,815 to 1,883 steps and export from 640 to 776. At width 16, execution already
falls (2,679 to 2,567), but export still rises slightly (1,288 to 1,352).
Both improve at widths 64 and 256. The chain workloads retain all 32 hints in
the final proof and amortize preparation. Binary-only examples, including
`cejtin`, have identical step counts and proof bytes.

`tests/measure-theorem-slots.py` now includes both single wide hints and these
32-hint chains, alongside the other stress workloads. Small regression tests
exercise left/interior/right leaves of odd and even trees, both polarities,
repeated false leaves, repeated inferred literals, and globally true theory
clauses. They explicitly check that a hint actually infers a unit: directly
learning the last literal of a wide clause would instead make that clause a
terminal conflicting hint under the RUP assumption.

## Sharing application certificates within one RUP derivation

The SAT engine now opens a copy-free theorem-sharing scope for each RUP
addition, including when called by the SMT prover. Projections, reflexivity,
constant applications (including their diagonal instances), and ordinary unary
applications reuse existing theorem handles. Ordinary term definitions already
have their own interning table. Template callbacks that supply different proved
outputs retain their behavior; they do not inherit ordinary unary normalization
from this cache.

The sharing table owns scratch results in place. Nested scratch resets leave
them valid; finishing the RUP releases the table and its temporary reservations.
`theory_keep` / `theory_retain` preserve results needed by a learned clause or a
library lemma. Hits and ownership transfers emit no kernel instructions, and
the table stores no derivation history. This works with direct `--raw` export.

Compared with recursive binary propagation without this sharing:

| Workload | Executed before | Executed after | Raw bytes before | Raw bytes after |
| --- | ---: | ---: | ---: | ---: |
| Pigeonhole 8/7 | 7,285,172 | 6,675,014 | 78,125,806 | 72,005,061 |
| 32 wide hints, width 256 | 262,637 | 197,222 | 2,659,658 | 2,218,087 |
| Binary chain, length 4,096 | 378,450 | 337,489 | 4,785,802 | 4,331,150 |

Compact export changes little because it already removed most repeated
equations: pigeonhole goes from 5,333,111 to 5,332,930 exported steps, and from
53,039,125 to 53,036,665 bytes. The remaining repeated work can cross RUP
boundaries or use proof paths outside the shared application builder. This is
not a global deduplicator or a backwards slice of the unit-propagation hints.

There is a memory tradeoff within a derivation. Peak live theorem slots change
from 40,026 to 39,171 for pigeonhole, from 31,644 to 33,760 for the wide chain,
and from 65,629 to 114,805 for the binary chain. Final retained counts are
unchanged. Hashing also costs CPU time; fewer kernel calls do not guarantee a
wall-clock speedup. Retaining every SAT substitution result was tested and
discarded: it saved only another 56,880 calls on pigeonhole and none on these
two chains, while increasing the binary chain's peak to 163,965 slots.

The small complete SMT examples now take 4,079 (`example`), 7,422 (`branching`),
and 7,588 (`cejtin`) executed steps. Cejtin divides into 7,067 library, 288 CC,
and 233 SAT steps; its compact certificate remains 3,511 steps / 31,176 bytes.
Goel takes 1,125,742 executed / 578,958 exported steps, and regenerated SEQ
takes 1,018,215 / 705,151.

Verification covers `make check`, all 26 allocator workloads, raw replay of
the three stress cases above, and both raw and compact replay of Goel and SEQ.
The cache regression checks table growth, nested scratch resets, zero-call
hits, ownership transfer, scope cleanup, supplied callback equations, and
independent raw replay. Measurements are in `build/rup-sharing-verified`,
`build/rup-sharing-raw`, and `build/rup-sharing-repros`.

## LRAT clause dependency detection

Before kernel replay, the shared SAT engine scans seekable LRAT input, validates
IDs, deletions, vocabulary and supported hint syntax, and records each addition's
hint offset. A reverse traversal marks ancestors of the first empty clause.
Hints are reread from the file; there is no retained hint DAG or kernel proof
history in this pass. Addition IDs use the existing hash table, including sparse
IDs. Only needed additions build clause terms and kernel certificates. Deletion
timing is preserved. The output distinguishes generated additions from skipped
additions, in both raw and compact modes.

The first learned unit of each polarity is a conservative additional root:
the prover can consume its global certificate without an explicit LRAT hint,
even after deleting its clause. Nonseekable streams and traces without an
explicit empty clause retain the previous behavior. RAT hints still fail during
the scan, including on discarded additions; extending the dependency analysis
for RAT remains separate from kernel proof generation.

On pigeonhole 8/7, 337 of 6,928 additions are skipped. The exact final kernel
dependency graph would also drop 13 of the retained global units. Compared
with per-RUP sharing alone:

| Measurement | Before | After |
| --- | ---: | ---: |
| Executed kernel steps | 6,675,014 | 6,428,764 |
| Compact exported steps | 5,332,930 | 5,332,500 |
| Raw proof bytes | 72,005,061 | 69,107,039 |
| Compact proof bytes | 53,036,665 | 53,042,657 |
| Peak live theorem slots | 39,171 | 37,268 |
| Unique derived equations unused by final proof | 203,385 | 175 |

The 175 unused derivations are 130 operations for the 13 conservative unit
roots, 44 library operations, and one setup operation. All propagation results
and extracted assumptions inside the retained nonredundant RUP proofs are used.
Another 1,096,089 executed operations repeat already derived equations; clause
trimming does not address that separate source of overhead. Compact bytes may
move slightly in either direction as symbol/slot numbering and first derivations
change, even when the operation count decreases.

Goel falls from 1,125,742 to 774,751 executed steps (3,592 additions skipped),
and regenerated SEQ from 1,018,215 to 1,014,519 (four skipped). These SMT runs
still have 108,844 and 131,953 unique unused derivations respectively. Most are
eager initial-clause preparation/import (87,070 and 125,514); conservative unit
roots and their ancestors account for another 21,121 and 4,860. Moving dependency
analysis ahead of initial-clause preparation is a separate remaining opportunity.

Validation includes `make check`, 26 allocator workloads, raw and compact
PHP/Goel/SEQ replay, dead dependency chains, wrapped hint lists, sparse IDs,
deleting implicitly used global units, invalid discarded rows, and FIFO fallback.
The dead-chain fixture also checks that skipping the additions produces exactly
the same raw and compact proof bytes as removing them from the input. Measurements
are in `build/lrat-trimming`, `build/lrat-trimming-raw`, and
`build/lrat-trimming-repros`.

## bv_decide stress test: bounded translation estimate

The supplied `sat/examples/bv_decide.cnf` has 8,554 declared variables and
13,770 clauses. Its 62 MiB proof is **binary LRAT**, whereas Micromath currently
reads text LRAT. Decoding it yields 248,371 additions, 20,576,528 positive hints,
no negative RAT hints, and no extension variables (maximum variable 8,553).
The bundled independent LRAT checker verified the complete original binary
proof in about 2.2 seconds. All additions survive dependency trimming, so no
alternative CaDiCaL proof was needed for compatibility.

Temporary sampling drivers used the production proof routines and dependency
pass, stopping at a RUP boundary and closing a **partial** certificate without
a challenge conclusion. The raw prefixes independently replay through the
kernel; they are not complete proofs of the challenge.

| Raw prefix | Kernel steps | Certificate bytes |
| --- | ---: | ---: |
| 2,000 additions | 990,314 | 12,911,510 |
| 20,000 additions | 9,171,046 | 119,726,291 |
| 60,000 additions | 125,464,177 | 1,668,695,875 |

The largest sample took about 58 seconds, including dependency planning, and
peaked at 331 MiB RSS. It covers 24.2% of the additions but only 11.2% of the
hints: the early preprocessing clauses are much cheaper. Later sampled blocks
cost about 53–54 kernel operations per hint. Models using hint counts, hinted
clause widths, binary-hint counts and candidate sizes predict about 1.09 billion
operations; simple width-scaled estimates give 1.14–1.16 billion. A cautious
full-run budget is **1.1–1.3 billion steps and 15–18 GB uncompressed raw output**.
Generation would likely take roughly ten minutes, with additional allowance for
later memory/allocator costs. A few GiB of generator memory is plausible but
was not established by a full run.

Compact export is substantially more memory-intensive. A smaller run stopped
at 19,000 additions and 796 MiB RSS: 7,107,182 executed operations became
6,036,253 exported steps / 80,783,351 bytes. This diagnostic kept all currently
reserved certificates as roots, so it did not incorrectly slice the prefix to
only its last theorem. The complete compact certificate might be around
0.9–1.1 billion steps / 13–16 GB, but that estimate is less representative than
the raw sample. Retaining the complete export DAG would plausibly require memory
on the order of 100 GB, making raw streaming the practical current option on
this machine.

No complete Micromath translation was attempted. The converted input, logs,
sampling sources and extrapolation script are in `build/bv-decide-stress`;
`estimate.json` records the measurements and models. The large partial
certificates were deleted after independent replay, freeing 1.88 GB.

## Theorem-slot residency (SAT and SMT)

Reproduce the measurements with:

```sh
python3 tests/measure-theorem-slots.py          # examples and stress tests
python3 tests/measure-theorem-slots.py --quick  # bundled examples only
MICROMATH_SLOT_STATS=1 ./smt/prove-lrat challenge.umd input.primo input.lrat solution.ump
```

The benchmark leaves CSV/JSON results, phase logs, inputs and independently
checked certificates in `build/theorem-slots` (or `--output DIR`). It uses the
local CaDiCaL for the named SMT examples and pigeonhole instances; chain
stresses have explicit LRAT traces. Profiling performs no kernel operations.
Results include executed/exported steps, proof bytes and generation time.

**Generator peak** counts simultaneously protected theorem slots, including
reserved facts, definitions, populated caches and scratch work. **Retained**
is the number of reserved slots after session cleanup. **Replay extent** is
one plus the largest theorem index needed by the certificate or its snapshot.
Input/replay extents include slot zero; generator counts exclude that unusable
handle. All counts include the input theory. Each theorem body occupies 32 bytes.

The following compares the previous permanent-retention implementation with
reclamation enabled. The last column is the new end-of-session residency.

| Workload | Input slots | Generator peak, before → after | Replay extent, before → after | Retained |
| --- | ---: | ---: | ---: | ---: |
| SAT `unsat5` | 45 | 420 → 365 | 137 → 103 | 75 |
| SAT `sat5` model | 47 | 150 → 150 | 86 → 74 | 76 |
| SMT `example` | 91 | 4,926 → 614 | 483 → 251 | 127 |
| SMT `branching` | 125 | 5,210 → 865 | 749 → 356 | 166 |
| SMT `cejtin` | 114 | 5,180 → 886 | 723 → 336 | 159 |
| SAT chain, 128 | 919 | 2,574 → 2,141 | 1,520 → 1,230 | 948 |
| SAT chain, 1024 | 7,191 | 18,702 → 16,477 | 11,376 → 9,292 | 7,220 |
| SAT chain, 4096 | 28,695 | 73,998 → 65,629 | 45,168 → 36,940 | 28,724 |
| Pigeonhole 6-5 | 293 | 4,493 → 2,666 | 3,113 → 936 | 325 |
| Pigeonhole 7-6 | 443 | 35,853 → 7,798 | 24,170 → 2,131 | 475 |
| Pigeonhole 8-7 | 639 | 313,133 → 40,360 | 204,567 → 8,903 | 671 |
| SMT conflicts, 32 | 432 | 5,898 → 1,293 | 1,185 → 640 | 474 |
| SMT conflicts, 256 | 2,896 | 12,842 → 6,342 | 6,113 → 4,224 | 2,938 |
| SMT conflicts, 1024 | 11,344 | 36,650 → 24,774 | 23,009 → 16,512 | 11,386 |
| SMT arity, 64 | 658 | 6,703 → 2,408 | 2,000 → 1,358 | 694 |
| SMT transitivity, 64 | 403 | 6,390 → 2,096 | 1,693 → 1,091 | 439 |
| SMT arity, 256 | 2,386 | 11,791 → 7,496 | 6,512 → 4,622 | 2,422 |
| SMT transitivity, 256 | 1,363 | 10,518 → 6,224 | 5,245 → 3,587 | 1,399 |

For the 8/7 pigeonhole case, peak generator residency falls 87% and replay
extent falls 96%. Kernel capacity is rounded up geometrically and does not
shrink: the generator now allocates 57,654 bodies (1.76 MiB), versus 437,806
(13.36 MiB); replay allocates 11,389 (0.35 MiB), versus 291,871 (8.91 MiB).
These figures exclude allocator metadata, symbol tables, solver data and the
exporter's proof DAG, which still retains derivation history independently of
the reusable theorem slots. This is not a bound on total process memory.

### Lifetimes and ownership

* Helper scratch is released on return, and UP facts are released when their
  learned clause is complete. CC scratch is released after each conflict.
* Clause absorption theorems, global clause proofs and cached OR projection
  certificates have explicit shared ownership. LRAT deletion releases those
  owners; the final owner releases the slot. Global unit facts stay available
  independently of their original clause. Session cleanup releases the rest.
* Proof-cache and recipe entries allocate theorem slots only when populated.
  Ending a cache releases its slots; explicitly retained templates survive.
  Between CC and SAT, the prover clears guarded memo entries and removes
  non-Boolean recipes, retaining Boolean lemmas needed by SAT. It does not
  rebuild the shared Boolean library or retain a 4,096-slot empty pool.
* Definition collection traces the imported snapshot, live theorem bodies,
  explicit theorem owners and registered C symbol arrays (including future
  CC terms and SAT atoms). Definitions only refer to earlier symbols, so a
  reverse scan closes their dependency graph without recursion. Unreachable
  definitions lose their slots and their entries in the interning table.
  If the same body is needed later, a fresh kernel definition proves it;
  no saved theorem body is asserted back into the kernel.
* Collection is batched: at propagation/conflict boundaries after roughly
  1,024 new symbols plus one quarter of the retained definition count, and
  unconditionally when leaving CC and at final cleanup. This bounds temporary
  accumulation without rescanning the graph after every elementary operation.
* Export interleaves definitions with inference steps in their original
  order. Last-use reference counting can therefore recycle a definition
  before the next batch is introduced. Opaque declarations still precede any
  definition that needs them; ordinary rules may mention future symbols.

The remaining peak on the long SAT chain is mostly its input, live clause
certificates, projection caches and facts needed within its two long RUP
rounds. On larger SMT workloads the input and globally proved conflict clauses
remain live for SAT. This change does not pre-scan LRAT to release clauses
before an explicit deletion or impose a bounded clause-cache eviction policy.

### Proof-work tradeoff and verification

Reclaiming definitions can forgo later sharing of their exact symbol IDs.
On `cejtin`, four temporary Boolean definitions are recreated during SAT
library preparation: execution rises from 7,595 to 7,599 steps and export
from 3,503 to 3,511; concrete CC/SAT costs remain 288/235. Proof bytes fall
from 31,351 to 31,176 because smaller slot indices use fewer bytes.
On the 8/7 pigeonhole proof, executed steps rise by 2,457 (0.022%) and exported
steps by 7,230 (0.101%), while bytes fall from 90,253,816 to 70,162,589.
The chain stresses add one executed step; the wide-arity and transitivity
stresses add none. Generation of the largest pigeonhole sample took about
6.4 seconds here, including export; timings are machine-dependent.

All 18 benchmark certificates were independently replayed. Raw certificates
were also checked for the 4,096-variable chain, 7/6 pigeonhole and 256-conflict
SMT workload. Regression tests cover shared ownership, cache handoff, graph
roots and reclaimed interning entries, plus a 2,000-definition proof whose
export uses fewer than 16 theorem slots. `make check` also covers the existing
Cantor–Bernstein and SAT/SMT raw and compact proof workflows.

## Congruence backends

`smt/prove-conflicts AXIOMS.umd INPUT.primo CONFLICTS.umd PROOF.ump` builds
and proves a separate challenge containing only the global conflict clauses.
It is useful for comparing congruence methods independently of LRAT replay.
For example:

```sh
./smt/prove-conflicts build/smt-example/axioms.umd smt/branching.primo build/smt-example/conflicts.umd build/smt-example/conflicts.ump
./check-solution build/smt-example/conflicts.umd build/smt-example/conflicts.ump
```

The four modes separate the representation of Boolean implication from the
method used for congruence propagation:

- `--eq-meet` (default): `guard = and(guard,eq(a,b))` throughout equality reasoning.
- `--eq`: the equivalent `true = implies(guard,eq(a,b))` representation.
- `--ite-meet`: meet-form assumptions and final Boolean result, with
  `ite(guard,a,b)=b` throughout the congruence explanation.
- `--ite`: the same ite explanation, with implication-form boundaries.

The meet form is the Boolean order `A <= B`, encoded directly as the kernel
triple `A = and A B`. It is equivalent to `true = implies A B` for arbitrary
Boolean values, without requiring either operand to be rounded. Its native
composition follows `A = A & B = A & (B & C) = (A & B) & C = A & C`.
Reusable equality laws are converted during preparation, not at every edge.

Both ite modes import each assumption once and retain their selection
equations through symmetry, transitivity, tuple construction and function
application. Only the final contradiction needs an equality predicate.
The ite boundary still needs a rounded guard: the SMT guards are conjunctions
of equality/disequality propositions. A meet encoding alone would not justify
silently replacing an arbitrary guard by its rounded value. Neither
congruence method assumes propagation in the body argument of `let`.

Union-find and its explanation forest are separate. Congruence edges record
proofs of their argument equalities before merging the applications; this
prevents a cyclic equality from justifying itself. Unused explanation nodes
are pruned, repeated explanations are shared, and unchanged tuple branches
need no reflexivity derivation. Shared kernel proof recipes prepare general
lemmas once. Each used source function has its own equality-congruence or
ite-propagation lemma: its definition is unfolded during preparation only,
while subsequent instances keep the function named. Assumption extraction
uses conjunction projection immediately and shares prefixes for wider guards.
A reversed chain is composed in the cheaper direction before reversing the
whole result. `--no-recipes` disables those recipes for comparisons; `--raw`
disables final certificate slicing. Output paths are ordinary files.

[`cyclic.primo`](cyclic.primo) tests `c=f(c)` together with `f(f(f(c)))!=c`.
The proof uses successive congruences and transitivity, not just a single
function-congruence step. Regression tests replay all four modes with the
independent `check-solution`, including reversed equalities, repeated
assumptions, wide tuples, cycles, and stronger foundations.

## Measurements

Run `python3 tests/smt/benchmark-proofs.py --large` after `make`. Every measured
certificate is independently replayed. Counts below include setup and the
first derivation of shared lemmas; bytes are uncompressed `.ump` sizes.
The workloads use distinct terms/guards for independent conflicts.

| Workload | Backend | Executed kernel steps | Exported steps | Bytes |
| --- | --- | ---: | ---: | ---: |
| 1,000 small conflicts | eq | 129,295 | 86,934 | 984,824 |
| 1,000 small conflicts | eq-meet | 72,088 | 59,794 | 703,947 |
| 1,000 small conflicts | ite | 235,258 | 178,071 | 2,219,463 |
| 1,000 small conflicts | ite-meet | 198,350 | 159,081 | 1,957,519 |
| 128 arguments, all changed | eq | 30,907 | 19,089 | 176,626 |
| 128 arguments, all changed | eq-meet | 14,790 | 11,154 | 104,462 |
| 128 arguments, all changed | ite | 30,159 | 19,787 | 186,453 |
| 128 arguments, all changed | ite-meet | 19,984 | 15,535 | 147,013 |
| Cyclic chain, depth 128 | eq | 26,225 | 15,832 | 147,145 |
| Cyclic chain, depth 128 | eq-meet | 12,094 | 8,259 | 76,675 |
| Cyclic chain, depth 128 | ite | 14,306 | 10,063 | 93,876 |
| Cyclic chain, depth 128 | ite-meet | 14,361 | 10,054 | 93,792 |

A small conflict is exactly `a_i=b_i, f(a_i)!=f(b_i)`, with distinct `a_i,b_i`
and a shared unary `f`. It has one congruence edge and no transitivity.
The following changes were measured successively on 1,000 such conflicts:

| Change | Eq exported steps | Ite exported steps |
| --- | ---: | ---: |
| Initial implementation | 244,910 | 470,194 |
| Instantiate immediate conjunction projections | 170,922 | 423,206 |
| Prepare congruence for each named function | 146,936 | 402,259 |
| Close complementary implications directly | 84,921 | 342,047 |
| Share ite boundary laws and consume them with native substitution | 79,924 | 170,068 |
| Native implication composition | 74,934 | 170,068 |
| Meet representation (`eq-meet` / `ite-meet`) | 63,747 | 153,075 |
| Consume premises during shared-lemma instantiation (meet modes) | 45,794 | 146,081 |
| Export balanced disjunction clauses for RUP (meet modes) | 59,794 | 159,081 |

The direct refutation uses `(C -> P) && (C -> !P) = !C`, avoiding an
intermediate `C -> false`. Its theorem is stored with the conjunction as the
outer application, so the two proved premises can feed a single kernel
substitution. Conjoining implications uses the same technique. Ite entry
and exit also use shared schemas, without changing representations during
congruence propagation.

Sharing extraction paths and reversing complete chains improve the other
workloads: arity 128 originally needed 32,546 / 31,794 exported steps
(eq / ite), and the cyclic depth-128 case needed 25,624 / 16,922.

Shared recipes now accept proved applications `out=f(x,y)` as substitutions
while instantiating their template subterms. Each use is checked by ordinary
kernel substitution; no new rule or axiom is introduced. For example, the
shared function lemma is prepared in the form

```
H = H && eq(f(a,data), f(b,data)), where H = C && eq(a,b).
```

Supplying `C = C && eq(a,b)` reduces both occurrences of `H` to `C` during
instantiation. This avoids building the instantiated universal congruence and
then composing it with the premise. Symmetry uses the same pattern;
transitivity and binary congruence use `H = (C && E1) && E2` and consume both
premises. Associativity and the refutation theorem
`true = !((C && P) && !P)` also consume their premises this way. Ite function
propagation benefits from supplying the selected-branch equality directly.

These changes were measured separately on the default `eq-meet` backend:

| Change | Small 1,000: executed / exported | Arity 128: executed / exported | Cyclic 128: executed / exported |
| --- | ---: | ---: | ---: |
| Previous meet implementation | 79,048 / 63,747 | 21,422 / 15,643 | 19,402 / 13,146 |
| Consume premises in meet chain/conjunction | 66,069 / 55,751 | 15,351 / 12,103 | 15,046 / 10,862 |
| Prepare guarded function congruence | 61,087 / 50,791 | 15,364 / 12,138 | 14,493 / 10,909 |
| Also guard symmetry, transitivity, pair congruence | 61,087 / 50,791 | 12,999 / 9,806 | 12,082 / 8,247 |
| Consume refutation premises during instantiation | 55,088 / 45,794 | 12,994 / 9,804 | 12,077 / 8,245 |

The optimization table above measures the former `!guard` result. Exporting
the balanced clause additionally costs 17 executed operations per small
conflict, proving De Morgan and eliminating double negation at the leaves.
The current single small conflict costs 3,156 executed / 1,846 exported steps.
After preparation, each further small conflict costs:

| Mode | Executed steps | Exported steps |
| --- | ---: | ---: |
| eq | 126 | 85 |
| eq-meet | 69 | 58 |
| ite | 231 | 176 |
| ite-meet | 194 | 157 |

The warmed `eq-meet` breakdown is 4 operations for both assumption
projections, 22 for named-function propagation, 35 for closing and exporting
the conflict clause, and 8 for joining it into the challenge. The independent checker replays every benchmark;
recipe tests also cover supplied facts without sharing, a full recipe cache,
coinciding arguments, and the identity substitution `(X,Y)`.

The tool separately reports basic metadata preparation (304 steps), the
first conflict, and operation categories. `function_lemmas` counts function
lemma derivation, including shared lemmas first needed inside it. Other
shared preparation is charged to the category of its first use, **not** to
the 304-step setup. Unused functions do not cause lemma derivations.
The `--no-recipes` fallback is also independently replayed: it derives a
fresh generic theorem when supplied facts need template normalization, then
instantiates it without retaining a shared lemma.

`python3 tests/smt/benchmark-proofs.py --closure 10000` compares the standalone
C checker with the test-only Python reference. On this machine, these conflicts took about 19 ms to
parse and 3 ms to check in C; building explanations raised closure to 6 ms.
The test-only Python reference took about 683 ms and 72 ms respectively.
The default build optimizes the parser and closure with `-O2`. These are
CPU-time samples, not portable performance guarantees. Proof derivation
and export for 1,000 conflicts took about 0.07 s with eq-meet and 0.19 s with ite-meet;
the kernel proof work dominates closure.
