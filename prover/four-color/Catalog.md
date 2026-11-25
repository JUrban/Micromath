# Bounded catalog measurements

The local reference catalog has **633 configurations**: 513 select one
contraction edge, 15 select two, 61 select three, and 44 select four.
Ring sizes range from 6 to 14. The offline driver handles all four cases.

Each case runs the complete bulk Kempe computation, generates and minimizes
boundary blocks, audits those blocks, refutes the full vertex-color CNF with
CaDiCaL, audits its LRAT, exports a Micromath certificate from fresh Boolean
axioms, and independently checks that certificate. Vertex colors are one-hot;
palette symmetry uses only lex clauses, with order v0, boundary, remaining
interior vertices. Every selected edge equates its endpoints; no component's
color is separately assigned. See [FullDiagram.md](FullDiagram.md).

**Scope:** these are certificates for the final Boolean layers. The graph/Kempe
meaning of the supplied clauses and the bulk pruning computation still need
formal mathematical proofs. Summing the certificates does not measure a
complete four-color proof, and does not credit sharing across configurations.

## Run and limits

```
make check-four-color-enumerated check-four-color-catalog
python3 prover/four-color/experiment/catalog-survey.py \
  build/four-color/reference/configurations.v \
  --output build/four-color/catalog-lex-onehot.json
```

The runner defaults to one worker; `--jobs N` runs separate worker-controller
processes in parallel. CPU accounting and child-process limits stay local to
each controller (no threaded `preexec_fn`). Default limits:

| Resource | Limit |
|---|---:|
| Entire case, including descendants and independent checks | 30 wall seconds |
| Batch invocation | 1,800 wall seconds |
| Address space of each process | 1,536 MiB |
| Sum of resident memory in the worker process group | 2,048 MiB |
| Each generated file | 128 MiB |
| Temporary directory for one case | 512 MiB |
| Shared temporary space across all workers | 1,024 MiB |
| Required free filesystem space | 1,024 MiB |
| Workspace ceiling | 4,608 MiB |
| Bulk nodes / distinct operations | 8,000,000 each |

Address-space and file limits are inherited OS limits. The parent monitors
wall time, aggregate resident memory and directory bytes every 0.1 seconds;
these sampled limits may overshoot briefly. Before starting a batch it reserves
the shared temporary allowance plus one file allowance per worker below the
workspace ceiling. Core dumps are disabled. A resource failure kills the whole
worker process group, then removes its temporary directory. Individual cases
cannot accumulate CNFs, theory tables, LRATs or Micromath dumps/certificates.

The persistent JSON report is updated after every case. It retains costs,
hashes, bounded diagnostics and the last completed phase, not generated proofs.
`checked`, `limited`, `failed`, and `not_attempted` are distinct. Failed checks
are never reported as proofs. Built-in bulk node/operation exhaustion is also
a resource limit. The checker accepts an empty LRAT only when the CNF already
contains an empty clause; tests also reject an empty proof of satisfiable input.

`--names cf001 cf110` selects a subset. `--seconds`, `--total-seconds`,
`--address-mib`, `--rss-mib`, `--file-mib`, `--temp-mib`, and
`--shared-temp-mib` change the limits. `--bulk-limit 0` removes the experimental
operation budget (the C node-ID representation still supplies a remote ceiling);
the externally enforced time/memory limits remain active.
`--help` lists the remaining options.

To stop cleanly after the active case, create the report's `.stop` file:

```
touch build/four-color/catalog-lex-onehot.stop
```

Remove that marker and pass `--resume` to retain checked and limited results,
continue unattempted cases, and retry failed checks. Use `--retry-limited` too
only after a relevant improvement or deliberate limit change; resumption does
not repeatedly spend the same budget on already capped cases. Resumption
requires the same catalog hash, selection and
encoding tag. Prior failed attempts are retained separately for honest cost
accounting. The overall wall limit applies to each invocation.
If that batch deadline truncates a case before its full per-case allowance,
the report calls it `batch wall time`; resuming automatically retries it.

## Interpretation and reproducibility

Every completed case starts from fresh Boolean axioms. Generated calls include
library preparation and export discards unused work. Summed exported steps and
bytes are the sum of separate certificates, not the size of an assembled proof.
Temporary certificates are removed after checking. Peak resident memory is the
sampled sum across the worker group, distinct from the child-specific RSS
numbers in individual proof reports.

The first trial exposed repeated set intersections in the independent block
audit. Reusing explicit prefix/suffix intersections reduced cf073's audit from
13.20 to 3.93 seconds with identical CNF/challenge/proof hashes. This remains a
separate explicit-set audit of the bitmap producer. Eight cases nevertheless
reached the 30-second limit in the first 196 lex-only attempts.

The resumed run uses a bit-parallel audit with independently constructed
indexes and reversed row numbering. It tracks rows violating zero or at most
one cube condition: zero violations must be impossible, and each retained
condition must have a one-violation witness. Target coverage is checked too.
The explicit-set implementation remains a regression oracle; randomized tests
compare both implementations with a direct row-by-row specification. This
checks the same validity, inclusion-minimality and coverage obligations.
On cf073, the audit fell further to 0.51 seconds; cf095 completed the whole
pipeline in 8.86 seconds instead of timing out. The cf073 and cf110 CNF,
challenge and certificate hashes are unchanged by the audit change. Each case records its audit method;
the combined catalog timings include both implementations.

Resource-control regressions exercise wall time, address space, aggregate RSS,
file size, temporary-directory size, and termination of a spawned descendant.
Encoding regressions include multiple independent contracted components and a
first selected edge whose color is necessarily nonzero under the lex order.

## Complete bounded survey (2026-11-19)

All **633 configurations were attempted**: **557 completed all checks**,
**76 were limited**, and **none failed a completed check**. All configurations
with ring sizes 6–13 completed (496 cases). Of the 137 ring-size-14 cases,
61 completed and 76 were limited.

| Selected contraction edges | Cases | Completed | Limited |
|---|---:|---:|---:|
| 1 | 513 | 461 | 52 |
| 2 | 15 | 13 | 2 |
| 3 | 61 | 46 | 15 |
| 4 | 44 | 37 | 7 |

For the **557 normally completed cases**, summed as separate certificates:

| Measurement | Total |
|---|---:|
| Generated kernel calls | 66,143,264 |
| Exported kernel steps | 46,472,811 |
| Certificate bytes | 553,994,156 |
| Generated library-preparation calls | 2,084,294 |
| Generated problem-setup calls | 5,948,150 |
| Generated RUP calls | 58,107,478 |
| SAT solving time | 2.07 s |
| Micromath proof-generation time | 31.55 s |
| Independent Micromath checking time | 3.08 s |

The generation categories omit 3,342 outside calls. Library preparation repeats
for each fresh certificate. The largest certificate is **cf182: 607,556 steps /
8,478,660 bytes**. In 88 completed cases the bulk computation leaves no surviving
boundary states, so the generalized CNF already contains an empty clause; the
Boolean certificate is correspondingly small. These cases still require the
bulk theory argument to be formalized.

The resource limits separate as follows:

| Reason / last phase | Cases |
|---|---:|
| Bulk computation: 8,000,000 distinct-operation cap | 50 |
| 30 s wall limit: block minimization/encoding | 15 |
| 30 s wall limit: block audit | 10 |
| 30 s wall limit: after completed checks, during teardown | 1 |

The last case is **cf615**: its atomic final report records a successful LRAT
audit and `challenge proven`, but its worker was killed before returning. It
remains classified as limited and is excluded from the totals above. Its
certificate was 140,588 steps / 1,690,257 bytes. No case was capped during SAT
solving or Micromath proof generation/checking.

The sampled peak process-group RSS was **720.92 MiB**, peak case temporary
files **12.64 MiB**, peak live proof theorems **133,537**, and largest exported
theorem-slot index **69,262**. The workspace finished at **1.83 GiB**. All
temporary CNFs, LRATs, dumps and certificates were removed after measurement.

The recorded case wall times total 3,507.27 s, plus 241.43 s for superseded
limited/batch-interrupted attempts (about 62.5 minutes together). This excludes
separate development comparisons and regression tests. Two bounded continuation
passes completed the catalog after the initial audit improvement; successful
cases were retained. Timings therefore mix the audit versions described above.
On completed cases, bulk computation took 335.45 s and block encoding took
1,839.98 s (including minimization and its audit). Host-side theory/block
processing dominates; the Boolean proof pipeline is much cheaper.

The full report is `build/four-color/catalog-lex-onehot.json`, with the bounded
progress log beside it. Earlier `catalog-onehot.json` is an interrupted
explicit-color-assignment comparison and must not be combined with this run.
To retry the 76 capped cases after a relevant improvement, use the command
above with `--resume --retry-limited`. There are no unattempted cases left.

These results do **not** provide a full-theory kernel-step estimate for the
four-color theorem: the 76 capped cases and the proofs of the Kempe/block
semantics are missing from the summed certificate cost.

## Two-minute, four-worker retry

The follow-up preserves the baseline report and retries only its 76 capped
cases. Memory limits are **per job** (address space per process plus aggregate
RSS for that job's process group); temporary disk has a stricter **shared**
1 GiB cap across the four jobs. The workspace still reserves file-write
headroom below 4.5 GiB. The experimental 8-million-operation budget is removed.

```
cp build/four-color/catalog-lex-onehot.json build/four-color/catalog-120s-4jobs.json
python3 prover/four-color/experiment/catalog-survey.py \
  build/four-color/reference/configurations.v \
  --output build/four-color/catalog-120s-4jobs.json --resume --retry-limited \
  --jobs 4 --seconds 120 --total-seconds 2700 \
  --address-mib 1024 --rss-mib 1024 --temp-mib 1024 --shared-temp-mib 1024 \
  --file-mib 128 --bulk-limit 0
```

Copy the baseline only when starting a new comparison. Subsequent invocations
resume the existing retry report. New rows record their limits individually;
retained baseline rows keep their original costs. Wall times now include CPU
contention between four workers, so they are not directly comparable to the
sequential baseline. The per-worker CPU measurements remain separately counted.
This still exports boundary blocks and final Boolean certificates, not kernel
certificates of the Kempe chains themselves.

The 1 GiB retry completed in **602.07 s elapsed**, with four workers actually
overlapping. Of 76 retries, **39 completed** and **37 hit the address-space
limit**; no timeout, disk-limit event or validation failure occurred. New
certificates contributed 15,772,144 steps / 216,032,979 bytes (22,831,321
generated calls). Combining retained successes gives **596/633 checked**,
**62,244,955 steps / 770,027,135 bytes** and 88,974,585 generated calls.
The largest certificate is now **cf630: 1,138,309 steps / 15,888,316 bytes**.
Sampled per-job RSS peaked at 720.98 MiB, case files at 27.25 MiB; peak live
theorems were 227,825 and the largest exported slot index was 130,127.

Every memory failure was at **8,388,607 memoized operations**. Growing the
memo table holds both 320 MiB of old entries and 640 MiB of new entries, plus
node tables and other allocations. Thus the failure is an address-space
allocation peak, not evidence of 1 GiB resident usage. Roughly 1.25 GiB clears
this particular resize; 1.5 GiB is the next measured allowance. A later resize
would need 1,920 MiB just for old/new memo tables, so larger cases may still
require a more economical table layout or a higher limit with fewer workers.

The 1.5 GiB follow-up uses `catalog-120s-4jobs-1536.json`, copied from the
completed 1 GiB report, with the same command except `--address-mib 1536
--rss-mib 1536`. It retries the 37 failures. Higher limits must reduce the
worker count to keep the combined allowance at or below 6 GiB.

### Completed 1.5 GiB follow-up

**35 of the 37 retries completed**, with **two timeouts and no memory or
validation failures remaining**. The original run also exposed a legacy
100-round stop on cf613. That experimental cap was removed; the descent audit
and fixed-point checks remain. cf613 then completed in 37.70 s with **115
rounds**, zero uncovered contraction states, and a checked 97,424-step Boolean
certificate. The small explicit-enumeration regressions still pass.

The 35 new certificates contribute 8,010,040 steps / 105,226,274 bytes
(10,770,022 generated calls). The combined catalog results are:

| Setting | Checked | Remaining limited | Exported steps | Certificate bytes |
|---|---:|---:|---:|---:|
| Original bounded pass | 557 | 76 | 46,472,811 | 553,994,156 |
| 120 s, four workers, 1 GiB per job | 596 | 37 | 62,244,955 | 770,027,135 |
| 120 s, four workers, 1.5 GiB per job | 631 | 2 | 70,254,995 | 875,253,409 |
| 600 s, two workers, 1.5 GiB per job (last two cases) | **633** | **0** | **72,419,292** | **905,482,087** |

The generated-call total at the 1.5 GiB/four-worker stage is 99,744,607; after
the final two retries it is **103,166,100**. These rows retain earlier
successes; they are not full reruns. At the four-worker stage the largest
certificate was cf630: 1,138,309 steps / 15,888,316 bytes. No temporary
certificates accumulate.

The 1.5 GiB attempts, including the cf613 cap-fix retry, span about 516.73 s
from first worker start to last finish (including the intervening rebuild and
regressions), with 1,605.95 recorded worker CPU seconds. Sampled per-job RSS
peaked at **1,089.79 MiB**, per-case files at **21.95 MiB**, and shared temporary
disk at **38.77 MiB**. The workspace finished at about **1.84 GiB**. No larger
memory allowance was needed.

At that stage the remaining cases were **cf219** and **cf562**, interrupted during the
block audit at 120 seconds. Their bulk computations completed. Minimization
alone took 102.44 / 99.62 seconds and produced 12,848 / 9,868 blocks respectively.
More memory alone was not the indicated remedy: these needed cheaper block
processing or a deliberately longer time allowance. Their successful retries
are recorded below. Kernel certificates of the Kempe reasoning are still a
separate unfinished task.

### Final two cases: all 633 checked

The final retry keeps the memory/disk limits and raises the per-case wall
allowance to 600 seconds, with two workers:

```
cp build/four-color/catalog-120s-4jobs-1536.json build/four-color/catalog-600s-2jobs-1536.json
python3 prover/four-color/experiment/catalog-survey.py \
  build/four-color/reference/configurations.v \
  --output build/four-color/catalog-600s-2jobs-1536.json --resume --retry-limited \
  --jobs 2 --seconds 600 --total-seconds 900 \
  --address-mib 1536 --rss-mib 1536 --temp-mib 1024 --shared-temp-mib 1024 \
  --file-mib 128 --bulk-limit 0
```

Both completed and independently checked, with no proof-code changes:

| Case | Wall seconds | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|---:|
| cf219 | 116.71 | 2,089,166 | 1,315,258 | 18,375,935 |
| cf562 | 124.48 | 1,332,327 | 849,039 | 11,852,743 |

The batch took 124.67 seconds. Concurrency also changed, so the faster
minimization compared with the earlier four-worker attempt is not evidence of
a code optimization. For cf219/cf562 respectively, minimization took
72.26/76.53 seconds, the block audit 35.89/37.27 seconds, SAT 0.053/0.022 seconds,
Micromath proof generation 1.103/0.548 seconds and independent checking
0.082/0.040 seconds. Encoding time includes minimization and auditing; these
are not additive categories.

Per-job RSS peaked at 1,041.57 MiB, case temporary files at 30.46 MiB and shared
temporary space at 39.79 MiB. Peak live proof theorems for these cases were
299,218/214,752; highest exported slot indices were 163,991/123,909. All
temporary artifacts were removed; the workspace finished at about 1.84 GiB.

The combined report now contains **633 checked cases, zero limited/failed
cases and no unattempted cases**. Their separate Boolean certificates total
**72,419,292 steps / 905,482,087 bytes**, generated with **103,166,100 calls**.
cf219 is the largest individual certificate. This completes the bounded
catalog measurement of the Boolean layer; it does not yet provide kernel
certificates of the Kempe/block semantics or an end-to-end four-color proof.
