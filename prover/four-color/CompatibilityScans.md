# Proved compatibility scans

2026-11-20. Stage 4's generated compatibility equations are now ordinary
finitary proofs. **All 23,730 cf219 compatibility admissions are removed,
without adding any replacement assumption.** The existing fixed-graph
extension-to-goodness interface remains explicitly admitted, as planned.

## Mathematical definition and exact interfaces

[The definition factory](../../definitions/four-color/compatibility.c) takes
a sequence of allowed-color masks and a current reconstructed color. Masks are
finite construction parameters selecting branches, not trusted propositions or
opaque kernel constants. Suffixes are interned by `(headMask, tailSuffix)`;
states are indexed by `(suffix, color)`. Graph names do not enter these keys.

For masks M and current color c, the predicate `C(M,c)` checks the remaining
edge-difference list. Its definition has the following interpretation:

* With no masks, accept precisely an empty normalized list and c=0.
* With a nonempty mask sequence, reject if its first mask excludes c.
* Otherwise require a nonempty normalized list whose head is one of 1,2,3,
  and apply the successor for the remaining masks and color `c XOR head` to
  `listTail`.

This enforces the exact length and final return to color zero, as well as the
allowed vertex colors and nonzero edge differences. Full-ring checking starts
at color zero. Partial suffixes need not be closed traces. All input handling
uses `toList`; there are no list-typing assumptions. Empty-mask acceptance also
has the usual empty-list behavior on a non-list input.

The factory constructs the predicate from the existing empty/head/label/tail
vocabulary. Identically false branches disappear, and structurally identical
predicates share their actual kernel node. It calls only definition operations.

[The proof provider](compatibility.c) reuses the [count scan compiler](scans.c)
to establish exactly:

```
True/False = C(M,c)(0,0)
C(tail(M), c XOR edge) = C(M,c)(consEdge,consEdge)
False = C(M,c)(consEdge,consEdge)             # rejected transition
C(M,c) = C(M,c)(toList,toList)
```

The terminal result and next-state endpoints are checked. Invalid edge zero,
exhausted masks, forbidden colors and nonclosing final colors all have proved
rejection equations. No successor body is unfolded at a cons transition;
its already cached normalization equation is used instead.

## Integration and sharing

The complete diagram exporter uses these definitions and proved laws by
default whenever the proved-count/list foundation is enabled. The comparison
switch `--admitted-compatibility` retains the old opaque state assumptions.
The Boolean-only legacy experiment remains explicitly admitted as before.

Preparation of all four outgoing transitions was unnecessarily eager. The
exporter now requests a law only when a seed evaluation needs it. The common
scan compiler caches partial expressions and complete equations by kernel node
and input mode. Its public getters return cache-owned handles even on the first
request, so a caller can keep them across scratch resets without retaining
an expiring temporary result.

Concrete compatibility evaluations now use `(predicateNode, inputList)` as
the cache key. Thus different parameter tuples with the same defined predicate
share applications too. Cf219's 4,746 parameter states have **2,718 distinct
predicate nodes** and **1,374 mask suffixes**, including the empty suffix.

The existing seed recipe is retained: the proper-interior check is proved once
per interior family and removed from its extension interface once. Every
subsequent seed uses the same three-call closure recipe. Its 1,882 preparation
calls are unchanged; no interior reasoning is repeated for each boundary.

Definitions and proofs are graph-independent. The regression explicitly creates
a second, independent definition arena for the same parameters: it creates no
new kernel nodes and retrieves the same proof handles with zero kernel calls.
This is sharing within one prover/definition state, not persistent theorem
loading across separate exporter processes.

## Complete cf219 measurement

Same witness and block layout `5,3,2,1,1,1,1`, selected seeds and SAT input;
all earlier proved count and compiled flip interfaces enabled in both runs.
Both kernel and independent C checking pass.

| Measure | Admitted compatibility control | Proved, demand-driven compatibility |
|---|---:|---:|
| Experimental assumptions | 52,163 | **28,433** |
| Generated kernel calls | 4,765,771 | **4,832,310** |
| Exported steps | 3,814,874 | **3,862,326** |
| Certificate bytes | 57,081,923 | **57,729,060** |
| Peak theorem slots | 1,133,026 | **1,137,255** |
| Generation/export seconds, serial runs | 3.57 | **3.63** |
| Peak RSS, KiB | 882,160 | **883,568** |

Replacing this entire family adds about **1.24% exported steps** and **1.13%
certificate bytes**. The compatibility-specific derivations take **67,937
calls**; there is no new independent library-preparation phase, since the
counter compiler already prepares the shared list and finite-color interfaces.
These lazy derivations happen during seed processing but are reported separately
from concrete seed replay. The top-level phase counters partition generated
calls exactly; the regression checks that sum.

The two measured improvements were:

| Change | Effect |
|---|---:|
| Share concrete applications by predicate node | 84,299 → 82,717 evaluations; 1,582 fewer calls |
| Prepare only requested laws | 228,738 → 67,937 compatibility derivation calls |

The first change also reduces retained application facts. Neither improvement
changes the final exported step/byte count: export already pruned/deduplicated
that work. Demand-driven generation reduces the complete run from 4,993,818
to 4,832,310 calls and from 1,171,093 to 1,137,255 peak slots. No extra conversion
is introduced in concrete list replay. Repeated schema requests cost zero calls.

The admitted control still produces exactly the same challenge and certificate
hashes as the previous flip milestone. The eager and lazy proved variants have
identical challenge hashes and exported sizes, though their certificate hashes
differ due to generation order.

Reports: `build/four-color/compatibility-serial-control-cf219/summary.json` and
`build/four-color/compatibility-lazy-cf219/summary.json`. Large generated artifacts
are deleted after checking; only current reports and small logs are retained.

## Tests and reproduction

```
make check-four-color-compatibility
make check-four-color-scans check-four-color-flip-schemas \
     check-four-color-flips check-four-color-finitary check-four-color-assembly

python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/scans-current/cf219.witness \
  --block-layout 5,3,2,1,1,1,1 \
  --output build/four-color/NEW-RUN
```

Add `--admitted-compatibility` for a control. Output directories must be fresh.
See [CountScans.md](CountScans.md) for regenerating the witness.

The standalone test enumerates every mask sequence of lengths 0, 1 and 2,
all four current colors, plus 32 fourteen-position patterns. It tests every
empty/cons/normalization equation and independently computes its expected
transition from the masks, rather than using the factory's successor table.
It also checks zero-call reuse, survival of borrowed handles across scratch
resets, and sharing across the two independent definition arenas.

The largest run has **2,144 states / 12,864 equations**. Shared preparation is
305,232 calls; state equations 49,099 calls; explicit equality-test wrapping
148,698 calls. Including the final conjunction it generates 515,960 calls,
exports 264,165 steps / 2,625,947 bytes, and takes about 0.16 seconds. The equality
wrappers are test assertions, not part of production seed replay. Its axiom
set is unchanged from the finitary input dump, and both checkers pass.

All existing count, flip, finitary-foundation and combined-diagram regressions
also pass, including raw/pruned modes and corruption rejection.

## Remaining obligations

The generated compatibility equations and normalization are proved. A general
published theorem connecting their finite mask descriptions to the separate
semantic boundary/diagram definitions is still to be supplied when replacing
the fixed-graph extension interfaces. Those interfaces are not discharged by
this scan proof.

The next generated family is stage 5: native observation filters, whose second
argument is the Boolean accumulator. Preserve that binary filter interface;
do not convert it to ordinary clauses and back. The two generic flip induction
laws and the whole-trace/cover bridges remain explicit outstanding obligations.

Workflow lesson: reuse the existing primitive scan proofs, and keep lazy schema
derivation separate from concrete replay in the accounting. The cache-lifetime
regression makes on-demand preparation safe without additional theorem copies.
