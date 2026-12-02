# M8 continuation

[M8-Sol.md](M8-Sol.md) states the implementation and release gates.
[m8-plan.json](m8-plan.json) tracks the integration obligations. The full
combinatorial theorem requires a full server replay.

## Checked mathematics and base

The builder emits the existing `four-color-combinatorial` challenge from bare
finitary axioms. The audit reconstructs the exact axiom and definition inventory
and compares theorem bodies, semantic roles, and stable identifiers. The producer
copies the audited snapshot byte for byte and records startup and proof preparation.
The canonical snapshot SHA-256 is
`7b516361baaea3c3ab7b4a5fbf1540b3b51a6b9a1e1567e98c955d5443564b49`.
The regression rejects universe-bearing, theorem-augmented and body-mutated bases.

The four assembly laws, finite-sum reindexing and disjoint partitions, arbitrary
transfer conservation, actual face total, Euler baseline and `minimal-positive-charge`
were checked in fresh, continuation and saved-result reuse modes. See the
[positive-charge report](../../build/proof-dev/m8-positive-final/report.json) and
[independent replays](../../build/four-color/m8-library-independent.log).
`minimal-positive-charge` freshly generated 2,774,771 calls and exported 1,528,488
steps in 15,460,287 bytes. The arithmetic uses canonical finite enumerations, with
a weight body binding one position and a `toInt` totalization at its output.
The face sum uses one live representative per orbit.

Both C checkers accepted the existing `uniform-charge-range` dependency in all
three modes after moving integer order translation to a shared checked recipe.
Fresh construction generated 12,732,250 calls and exported 5,856,706 steps in
65,332,242 bytes. The cap remains the theorem's explicit hypothesis.
[Uniform range report](../../build/proof-dev/m8-uniform-range-checked/report.json).

Both C checkers accepted the seven-degree conditional assembly using the proved
positive-charge theorem. Its guard contains the outside bound and seven degree
exclusions. The finitary fixture generated 5,101,115 calls, exported 2,617,741
steps and 26,537,682 bytes, and left 430,044 theorem slots.
[Assembly report](../../build/four-color/final-assembly-results.json).

## Production integration

Both C checkers accepted the live `cf001` coloring and reflection continuously
and with restarts from stages 0, 1, and 2. The stage-2 restart replayed
386,616,460 prefix bytes and stored 269,280,451 compressed bytes. The integrity
checks rejected missing, reordered and truncated chunks, a changed challenge,
a stale proof offset, corrupt state, and a mismatched producer. The missing-source
mutation reached the catalog's proof lookup.

Both C checkers also accepted the live guarded source and the actual degree-5
exclusion using `cf001`, `cf002` and `cf005`, with `cf003` also streamed for
the bulk-lookup regression. The five native fixture runs had zero admissions.
The degree-5 fixture generated 55,847,277 calls and exported 25,688,147 steps
in 363,491,268 bytes. Generation took 29.9 s with 2,877,518 theorem slots and
474,636 KiB peak RSS. The assembly report separates
2,633,513 early proof-preparation calls from 13,054,015 calls in the presentation
phase. A prior profiled replay attributed 12,445,287 presentation calls to
schema preparation out of 13,056,222 total.
[Native fixture report](../../build/four-color/m8-exclusion-checks.json).

Both C checkers accepted the bounded signed hubcap, typed split, rotation and
mirror consumers with their explicit hypotheses and zero native admissions.
[Typed consumer report](../../build/four-color/semantic-integration-regression.json).

The production dry run inventoried 633 original configurations, 538 required
reflections, seven hashed presentation archives and four uniform-source cases.
The complete prepared-input cache is external. Cache preflight also passed a
633-entry synthetic inventory and rejected same-size cache corruption.
[Production input inventory](../../build/four-color/m8-production-inputs/inputs.json).
[Dry inventory](../../build/four-color/m8-dry-input-layouts.log).
[Cache preflight log](../../build/four-color/m8-preflight-regression.log).
The server tools also built from a clean copy of the bundled sources. That
build produced identical challenge bytes and passed the dry server preflight.
[Clean rebuild log](../../build/four-color/m8-fresh-build.log).

Fresh `proof-dev` checks exposed mismatched unary and binder views that loaded
states could hide. Scoped proof diagnostics identified the first failing
conversion. The native fixtures exposed shared graph interfaces discarded
during LRAT retirement and verify that the retained proofs survive restart.

The first server attempt stopped at `cf003` while compiling a 68-entry bulk
lookup. The compiler now applies the proved unary law when a fork's mixed
arguments call for a child fact already proved on the diagonal. The bounded
regression streams `cf003` after `cf002` before closing degree 5. A replay of
`cf001` through `cf012` closed the same degree-5 challenge in both C checkers
with zero admissions. It generated 60,653,387 calls and exported 28,791,657
steps in 414,015,240 bytes, with 44.3 s of producer wall time and 499,752 KiB
peak RSS. [Replay report](../../build/four-color/m8-first-twelve/checked.json).

The server's second run committed stage 2 at 35,553,412,564 proof bytes before
the uniform cap hit a shared `checker-soundness` cache key from reflection.
The key now includes the provider identity. A bounded reproduction used seven
real configurations and the `cf006` reflection, failed on the old producer,
then resumed on the patched producer. Both C checkers accepted the complete
470,129,462-byte certificate with zero admissions. The stage-2 prefix contained
401,837,360 bytes, and the resumed uniform phase generated 10,076,172 calls in
11.6 s of producer wall time with 480,776 KiB peak RSS.
[Cross-build resume report](../../build/four-color/m8-uniform-reproduction/checked.json).

The next unchecked endpoint is the unconditional server replay with the full
prepared cache and all seven degree roots. Rebuild the producer and use
`--resume-stage2-provider-fix` on the saved stage-2 journal. The
[server runbook](ServerRun.md) gives the commands and required evidence.
The resume preflight also checks the saved prefix hash and proof-window settings
before it opens a replay. The full prepared cache and production journal are
server inputs.

A clean build at `061e943` reproduced the canonical challenge hash and
audited 39 reference files, seven degree archives, 633 configurations and
538 required reflections. The live `cf001` smoke replay passed both C
checkers with zero admissions, 41,819,878 generated calls, 28,286,751 exported
steps and 381,840,865 streamed bytes. The local run took 12.5 seconds.
[Readiness report](../../build/four-color/m8-server-readiness/summary.json)
[Bounded replay](../../build/four-color/m8-server-readiness/bounded-replay.json)

```sh
python3 tools/proof-dev.py four-color-finitary map-discharge-face-total \
  minimal-positive-charge uniform-charge-range --fragment finitary --mode verify --profile
make check-four-color-clean-challenge check-four-color-final-assembly
make check-four-color-finitary-export
```
