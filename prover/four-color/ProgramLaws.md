# Ordinary proofs for the flip-program interface

M1 completed, 2026-11-26. Empty, cons and identity execution equations are
proved from finitary axioms. The compiled exporter obtains them through cached
ordinary theorem getters; neither program equation is admitted anymore.

## Exact consumer and argument

The compiler keeps its original equations:

```
run(0,p) = 0
run(cons(a,l),p) = cons(emit(p,a),run(l,advance(p,a)))
run(l,identity) = toList(l)
```

Arguments are arbitrary objects. Invalid lists normalize to empty; letters need
not be among the four colors. These statements do not assume a well-typed program.
`program-laws.c` contains the shared proofs, while `flips.c` specializes them
using the existing direct compiler. No per-state induction was introduced.

The table returned by `four_color_identity_program` is the same closed tuple as
`four_color_flip_identity_program`. Rows for letters 1, 2, 3 emit that letter;
the default row emits zero, which means **copy the input**, including non-colors.
Every row has its self bit set. Distributing through the four-way selection
proves `emit(identity,x)=x` and `advance(identity,x)=identity`.

The generic arithmetic lemma `nat-recursion-fixed-point` has X=(seed,n), Y=F:

```
(all k. let((k,seed),F) = seed)
  => naturalRecursion((seed,toNat(n)),F) = seed.
```

It gives the identity state invariant. Function extensionality then identifies
the output graph with `toList(l)`, using the existing domain and value laws.
The arithmetic library also exposes the constant-step special case as
`nat-recursion-constant`; the identity proof needs the more general fixed point.

For cons, first prove the bounded shift, X=(a,l), Y=(p,n):

```
natural(n) && subset(n,listLength(l))
  => state((cons(a,l),p),ordSucc(n)) = state((l,advance(p,a)),n).
```

Existing bounded induction proves this from the zero/successor recursion
formulas and cons head/tail indexing. The bound matters: no off-domain indexing
law is assumed. Next prove once that execution returns a list of the input's
normalized length. List extensionality finishes the cons equation: zero uses
the initial state and head, successor indices use the shift and tail laws.

Named getters retain these universal facts. The compiler validates the exact
factory endpoints; legacy unary aliases are aligned by kernel equalities, not
by host-side symbol identification.

## Verification and cost

`build/proof-dev/four-color-m1-final/report.json` records continuation, fresh
construction and saved-result reuse, with independent checking. Fresh costs
include shared set, list, function and recursion prerequisites. They overlap:
**do not sum fresh rows as the cost of one shared theory**.

| Result | Generated calls | Exported steps | Bytes |
| --- | ---: | ---: | ---: |
| Identity emit, fresh | 11,222 | 7,342 | 68,566 |
| Identity advance, fresh | 1,506 | 1,068 | 9,771 |
| Identity run, fresh | 202,725 | 142,760 | 1,370,650 |
| Bounded state shift, fresh | 324,930 | 223,544 | 2,187,848 |
| Cons, fresh | 342,041 | 235,075 | 2,304,280 |
| Cons, continuing after state shift | 23,911 | 17,449 | 222,614 |
| Each saved state-shift/cons result, reuse | 6 | 4 | 40 |

Fresh cons generation took 0.161 CPU seconds; continuation took 0.050 seconds.
Earlier identity and generic recursion verification is recorded in
`four-color-program-identity3`, `four-color-program-identity5` and
`four-color-recursion-fixed` under `build/proof-dev`. Managed retention may
retire old artifacts; use the runner's latest/report commands.

`make check-four-color-flip-schemas` checks arbitrary-list transition schemas
for all four rows, six palettes, inactive/self transitions, masks of widths
0, 3 and 8, and selected fourteen-port masks. The standalone certificates now
have **no extra assumptions**. The width-8 case contains 4,614 states and 23,070
schemas: 1,197,051 generated calls, 895,483 exported steps, 12,274,991 bytes,
289,654 used slots and 0.417 CPU seconds. Repeated requests cost zero calls.
The former identity-proved/cons-admitted control had 1,145,558 calls, 809,675
steps and 11,128,234 bytes: the extra shared mathematical background costs
51,493 generated calls and 85,808 exported steps in this fixture. Exported and
generated differences need not agree because dependencies/pruning differ.
The test also checks the compiled and explicit legacy-admission wheel modes.

Integration checks cover 86 ordinary finitary challenges (fresh and reused),
shared graph batches, exact prefix reload, rejected incompatible prefixes,
selected versus opaque diagram input, and interrupted/resumed proof journals
with three fact-cache sizes. Structural/coloring assembly also passes on two
fixtures, including semantic/reflected exclusions, live bound closure and
negative input checks. Both unchanged checkers are used.
The shared-batch regression requires zero flip-library calls on the second
graph. No full 633-graph certificate was regenerated for this milestone.

## Inventory and restart consequences

Core coloring admissions are now 403, down from 405. The usual sparse semantic
prefix has 413, down from 415. On the full previously reported server inventory,
removing precisely these two equations would change 613 to 611; the full new
inventory has not been regenerated locally. Other mathematical assumptions
remain, so this is not an ordinary-axiom proof of the four-color theorem.

Rebuild experimental prefixes and start new proof journals for the new inventory.
Prepared host inputs remain reusable. Existing certificates/checkpoints retain
their original assumptions and must not be presented as using the new prefix.

## Workflow observations

The existing bounded-induction, list-extensionality and recursion interfaces
avoided introducing a second graph/list theory. Bounded diagnostics exposed
natural-predicate unfolding and early unary aliases; explicit folds and checked
conversions fixed them. Prerequisites must be prepared before fold scopes, and
specialized interface instances must be created with those scopes active.
Fresh/reuse tests and shared-prefix tests exercise these different preparation
orders. Batch count assertions also needed updating when the two admissions
were removed. The concrete transition algorithm and its cached shapes remain
unchanged.
