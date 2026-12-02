# Complete non-colouring measurements

The measurement units are separate obligations:

- **Configuration structure and encoding:** all 633 source configurations,
  including the concrete encoding used by the colouring exporter. No colouring
  search runs. `structure-survey.py` invokes the indexed-orbit/sparse certificate
  builder and both checkers, then deletes each dump and certificate.
- **Source quizzes:** all 633 original source quizzes, with their source-map
  structure proofs. Reflected/rotated quizzes selected by a presentation are
  additionally checked by that presentation's certificate.
- **Reducible terminals:** all 480 explicit Reducible leaves of `present7.v`,
  grouped to share source facts. This validates their matching witnesses, under
  source exclusions; it does not prove those exclusions.
- **Hubcap terminals:** all 1,989 Hubcap leaves, with their local bounds, source
  matches, weighted arithmetic and terminal assembly. Eight terminals normally
  share a recording. Resource-failing batches can split into smaller recordings;
  failed attempts remain separately recorded and are not counted as certificates.

These rows overlap: quiz validation includes structural validation, and both
kinds of terminal certificate include the source facts they consume. Adding the
rows measures these separate recordings, **not** a deduplicated final proof.
Weighted hubcap arithmetic is already included in the complete terminal check;
its earlier standalone measurement must not be added again.

All certificates are checked by the kernel checker and the independent checker.
The fixed mathematical schemas remain admitted. Full presentation composition
(including all Similar dependencies), other degree cases and the global
unavoidability argument remain separate unfinished obligations. Therefore even
complete tables here do not measure a finished four-colour theorem.

## Computational structural admissions eliminated, 2026-11-22

All 633 structures and their actual coloring-export encodings pass both
checkers with **182 ordinary interfaces and only two admitted global
soundness statements**. No computational structural equation remains admitted.

This closure audit rebuilds the mathematical library independently for every
graph. It therefore has a different preparation boundary from the historical
algorithm-only experiments below:

| Complete 633-graph audit | Count |
|---|---:|
| Generated calls, cold recordings | 1,938,070,386 |
| Repeated schema preparation calls | 1,842,381,408 |
| Other generated calls | 95,688,978 |
| Of those: structural evaluation | 68,110,873 |
| Of those: encoding | 18,106,716 |
| Exported steps, cold recordings | 1,105,313,892 |
| Cumulative certificate bytes, cold recordings | 11,205,691,633 |

**The exported total repeats shared mathematical proofs; it is not a combined
certificate size.** Generated non-preparation calls are a measured work count,
not an inferred exported-step count. The matched cf219 comparison shows that
removing the final readback admission adds 96,955 fixed preparation calls and
53,932 exported steps / 548,130 bytes; per-graph evaluation/encoding counts
and every direct runtime recipe counter are unchanged.

Maximum slots: 545,691. Maximum generator RSS: 319,632 KiB. CPU seconds:
generation/export 3,112.85; kernel checker 102.30; independent checker 105.64.
The four-worker audit took 874.99 wall seconds alongside regression testing.
Report: `build/four-color/readback-final633/{summary,costs}.json`.
All dump/proof artifacts were deleted after checking; workspace stays 2.2 GB.

## Shared application facts

Native primitive application now supplies `proof_app_with` with the native
application cache. Its internally requested projection and constant facts reuse
actual retained kernel theorems, instead of rebuilding them through a separate
application path. Cache lifetimes and endpoint validation are unchanged. No new
schema is introduced. `UM4CT_LEGACY_APPLICATIONS=1` selects the comparison path.

On identical first-eight-terminal inputs, schema dump and prover binary:

| | Generated calls | Exported steps | Bytes | Maximum slots |
|---|---:|---:|---:|---:|
| Separate application path | 12,882,297 | 12,882,303 | 196,719,429 | 4,395,004 |
| Shared application path | 10,941,163 | 10,941,169 | 174,364,584 | 4,595,286 |

This saves 15.1% of calls and 11.4% of certificate bytes. The extra retained
intermediate facts increase peak slots by 4.6% and peak RSS from about 679 to
691 MiB. This is a local comparison only; full-catalog results below must be
measured rather than inferred from it. Timing measurements made during other
running surveys are not an isolated performance benchmark.

Reports: `build/four-color/shared-app-comparison.json`. Malformed structure,
encoding, quiz and scoped-presentation regression suites pass; the optimization
changes neither input validation nor admitted mathematical statements.

## Complete measurements, 2026-11-21

All rows below cover their entire stated input set and passed both checkers.
Bytes are cumulative uncompressed certificate bytes, not retained disk usage.
Structure and quiz recordings use dependency-pruned export; Reducible and Hubcap
recordings use the raw streaming export. Keep this difference when comparing rows.

| Workload | Cases | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|---:|
| Original structure + encoding | 633 | 218,614,352 | 212,545,011 | 2,346,023,203 |
| Block/count optimization, structure + encoding | 633 | 147,189,290 | 140,422,158 | 1,432,771,150 |
| Pair-view lookup, structure + encoding | 633 | 127,071,226 | 120,344,514 | 1,225,090,785 |
| Source quizzes, earlier backend | 633 | 186,516,553 | 180,709,172 | 1,973,249,008 |
| Reducible terminals, earlier backend | 480 | 45,030,935 | 45,031,295 | 628,173,913 |
| Hubcap terminals, earlier backend | 1,989 | 3,230,171,663 | 3,230,173,445 | 50,343,280,830 |

The first structural comparison uses identical input hashes for all 633 graphs. It
saves **33.93% of exported steps and 38.93% of bytes**. Generation CPU was
329.72 -> 160.50 seconds; maximum generator slots 473,812 -> 312,615; peak RSS
133,676 -> 98,500 KiB. The final two checkers took 7.33 and 7.26 CPU seconds.
These CPU measurements were made alongside other work, not in isolation.

The subsequent [pair-view lookup](BalancedLookup.md) comparison uses the same
inputs and admission inventory, saving a further 14.30% of steps / 14.50% of bytes.
It includes all view/adapter preparation. Its generation CPU is 116.22 seconds,
maximum slots 270,394 and peak RSS 86,188 KiB. Reports are
`pair-lookup-comparison.json`, `full-structure-pair-final/summary.json` and
`full-noncolour-pair-costs.json`. The lower-level profile below is the preceding
block/count implementation; see BalancedLookup.md for the new cost decomposition.

The later arithmetic/Boolean changes were deliberately not installed into a
running terminal survey. Consequently the terminal rows are an earlier backend,
not a claimed cost for the latest implementation. On identical line-32 input,
rebuilding that consumer saves 5,782,129 -> 4,566,397 raw steps and
87,719,800 -> 72,142,203 bytes. Both use the same 196 fixed schemas. Do not scale
that single-terminal saving to the full catalog.

The complete hubcap measurement comprises 297 separate recordings, normally
eight terminals each. Eighteen terminals needed singleton recovery with a
2,560 MiB address-space limit after exhausting the 1,536 MiB limit. All recovered
terminals passed; the coverage aggregator rejects missing or duplicate reference
lines. Successful generation took 4,023.08 CPU seconds and checking took 360.05 /
317.48 CPU seconds. Failed attempts and untrusted proposal search are not included
in those successful-generation numbers. No 50 GB artifact is kept on disk.

Reports: `full-noncolour-costs.json`, `full-structure-comparison.json`,
`full-structure-measured/summary.json`, `full-source-quizzes/summary.json`,
`full-reducible/summary.json`, `full-hubcaps-{a,b,c,d}/summary.json` and
`hubcap-recovered-*/summary.json`, all under `build/four-color/`.

## Changes to the certificate path

- Derive and cache power-of-two successor cancellation for equality, ordering
  and subtraction, and block addition. Their proofs use the existing successor
  equations. This avoids stepping through every unary successor on each use.
- Compose non-short-circuit Boolean applications directly with the known result
  of the right operand. Keep the selector path for short-circuit cases.
- Count occurrences over the whole cons/concat tree, rather than proving every
  indexed access in an occurrence scan. Convert a full prefix count only after
  obtaining its length theorem; partial prefixes retain their original path.
- For right-hand concatenation lookup, prove the index as `length(left) + j`
  and directly reuse `at(right,j)`. Avoid a separate comparison, subtraction
  and conditional selection.
- Compare aligned list constructors directly. Concat decomposition requires
  proved equality of left lengths; other layouts keep extensional comparison.
- Derive shared-Boolean-head pair/list equality recipes once, dropping an equal
  head before comparing the remainder.

There are **six additional fixed mathematical schemas** in the structural and
encoding experiment: three whole-list count laws, constructive right lookup,
and two constructor equality laws. None depends on a graph, length or table.
The indexed inventory is now 62 for structure / 94 with encoding. Their
mathematical proofs remain deferred. Block arithmetic, Boolean composition and
shared-head cancellation introduce no assumptions. Ordinary axioms are unchanged.

An additional experiment preparing lookup templates separately for each index
was rejected: cf219 grew from 280,366 to 294,364 exported steps. Saving a few
application wrappers did not repay template preparation. That path was removed.

## What still costs most

The **complete 633-graph profile** partitions generated calls, not exported steps:

| Operation | Exclusive calls |
|---|---:|
| Indexed table lookup | 31,044,203 |
| Equality | 18,004,050 |
| Whole-list occurrence counts | 14,671,942 |
| X/Y application facts | 20,721,154 |
| p0/p1/pair application facts | 17,448,963 |
| Other operations and preparation | 45,298,978 |

Lookup has 5,485,849 cache misses. These include different indices and internal
subtables, not just top-level graph entries. A balanced lookup still needs proved
index movement at each branch and endpoint transport through the prepared row
formula. Exact application facts are already shared. Different environments and
different subtables require different facts, so enlarging a cache alone does not
remove this cost. Remaining occurrence scans also compare many list/target pairs.

The terminal cost is larger for a different reason. Its `local-bound-induction`
component contains 3.172 billion calls (inclusive of source checks). Across the
297 recordings it performs 7,852 source checks; source structure alone accounts
for 1.097 billion calls, with another 80.67 million for quiz-local validation.
These repeat between recordings and can be shared in a future combined proof;
rotated/reflected source variants still need justified transport. Do not subtract
all of this as waste: some source checks are distinct, and shared-state lifetime
and certificate loading have not yet been measured for the complete workload.

On the current line-32 implementation, the five local-bound derivations take
4.486M of 4.566M calls; source structure contributes 1.904M within them.
Exclusive lookup costs 1.204M calls (165,229 misses), X/Y/p0/p1/pair transport
1.240M, and exclusion-index counting 316,174. Weighted terminal aggregation is
only 5,518 calls. The main problem is certifying repeated table relationships
and local-bound row scans, not summing the final hubcap weights.

Further large reductions need a better certificate interface: shared source
proofs across terminals, simultaneous validation of table relationships, or
inverse-position witnesses replacing remaining quadratic uniqueness scans.
Such a change must keep the exact consumer predicate and validate every witness.
This is not a lower bound or a claim that the present checker is optimal.

## Reproduction

Build only the certificate binaries and checkers needed by these scripts.
Use fresh output directories. The scripts remove large artifacts after checking;
small reports remain. Do not run enough simultaneous large batches to threaten
the workspace's 5 GB limit.

```sh
python3 prover/four-color/experiment/structure-survey.py --output build/four-color/STRUCTURES
python3 prover/four-color/experiment/quiz-replay.py --all --output build/four-color/QUIZZES
python3 prover/four-color/experiment/reducible-survey.py --output build/four-color/REDUCIBLE
python3 prover/four-color/experiment/hubcap-survey.py --limit 1989 --output build/four-color/HUBCAPS
```

`hubcap-survey.py --resume` resumes successful batches only if the reference,
catalog, options and prover binary agree. A failed batch is never counted as
proved, and a complete report requires every selected terminal. Per-case
proposal progress is printed to distinguish host search from kernel generation.
