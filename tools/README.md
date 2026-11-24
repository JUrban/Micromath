# Proof development tools

Run `python3 tools/proof-dev.py --help` for the supported library families and
options. The [proof-writing guide](../prover/ProofDevelopment.md) describes the
workflow and conventions. `make check-proof-dev` exercises source search,
incremental builds, run comparisons, named cost accounting, diagnostics, checked
views, scoped proof budgets, integration plans, fresh/continuation/reuse verification, and failure reporting.

```sh
python3 tools/proof-search.py finite minimum --family topology
python3 tools/proof-search.py --show finite-sequence-minimum --kind theorem
python3 tools/proof-dev.py compare build/before build/after
python3 tools/proof-dev.py compare build/before build/after --json
```

Search reads current source without a build. Comparison matches challenge/mode
pairs and reports costs and changed profile phases, with warnings for mismatched
inputs, options, or compiler configurations. Both commands provide `--help`.

Routine runs independently check certificates, then remove their challenge
files, proofs and intermediate snapshots. **Use the default output directory or
`--output build/proof-dev/NAME` to get automatic cross-run retention**, on both
success and failure:

- Keep the **two latest successful checkpoints per proof family**.
- Keep **one latest failed run per family**, with its artifacts for diagnosis.
- Keep detailed profiles and gzip-compressed logs for **five recent runs per
  family**, plus that retained failure. Older runs retain compact JSON summaries:
  verdicts, hashes, step/byte counts, timings, aggregate named costs and commands.
- Keep base axioms. Protect active runs and their inputs with process locks.
  Never traverse symlink directories or delete files outside recognized run
  directories. Supplied inputs outside this managed tree are never pruned.
- `--keep-artifacts` places a `.keep-artifacts` marker in the run directory and
  pins the entire run. Remove the marker when inspection/export is finished.
  You can also create this marker manually to pin a comparison baseline.

The current run's supplied inputs are protected during its automatic sweep.
An input inside the managed tree can be retired by later runs; pin its directory
if it must remain available. Custom output directories outside `build/proof-dev`
only get within-run cleanup unless you explicitly prune their parent.
Reports with attached token counters are not compacted, preserving the telemetry
hash. Legacy `running` reports without a process lock are left alone; inspect
these interrupted historical runs manually.

```sh
python3 tools/proof-dev.py latest topology  # Current retained checkpoint path
python3 tools/proof-dev.py prune --dry-run
python3 tools/proof-dev.py prune           # Default: build/proof-dev
# Optional budget overrides and protection for one sweep:
python3 tools/proof-dev.py prune --checkpoints 2 --diagnostics 5 --failures 1 --keep FILE
```

`report` and `compare` still read retired runs' summaries and indicate when
checkpoints or detailed profiles are gone. Failure excerpts transparently read
compressed logs; use `gzip -cd RUN/NNN-step.log.gz` for a full recent log.
Cleanup does not change theorem slots or mathematical evidence. Historical
reports describe the checks performed at the time, not retained certificates.


## Compact workflow and token measurements

```sh
python3 tools/proof-search.py --card next-coordinate-interior-overlap --kind theorem
# Optional: render the statement with the existing definition-only builder.
python3 tools/proof-search.py --card next-coordinate-interior-overlap --kind theorem --state axioms.umd
python3 tools/proof-dev.py report build/proof-dev/MILESTONE --limit 5
```

Cards show the argument layout in the statement-builder source, direct named
prerequisites, and one source application when found. This is heuristic source
retrieval, not an exhaustive dependency analysis or proof-status check. `--state`
adds a prefix-notation rendering of the challenge using the family's existing
builder and `print-dump`; it neither builds binaries nor invokes the prover.
Prefer a small axiom dump for rendering: printing a developed theory also scans
its stored proofs. Rendering is capped at 60 seconds per command and 6,000 output
characters, with explicit truncation; use the builder and printer directly for
larger statements. Source-only cards need no built binaries.

Proof runs print one checked-cost line per result and a report path. Full command
output remains in numbered logs; `--verbose` restores command labels and detailed
named costs. Failures display the last 12 log lines within a 4,000-byte tail.
The `report` command summarizes saved evidence, including generated preparation
versus target cost. Continuation totals exclude the additional fresh/reuse checks.
They sum certificate sizes/steps per run, not a deduplicated library certificate.

To measure a milestone's agent tokens, obtain cumulative counters from the same
**active local goal or telemetry scope** before and after the work. Include
discovery, failed attempts, and validation; keep unrelated work out of the scope.
After the proof run finishes, attach those external measurements:

```sh
python3 tools/proof-dev.py tokens build/proof-dev/MILESTONE \
  --scope LOCAL_GOAL_ID --source 'goal tokensUsed' --start START --end END
python3 tools/proof-dev.py report build/proof-dev/MILESTONE
```

Replace the uppercase placeholders with the actual ID and integer counters.
The command writes a separate `tokens.json` with scope, source, counters, delta,
and the report hash. It refuses overwriting, decreasing counters, and unfinished
runs. It does not read account/session logs or change goals. Attribution is
supplied by the caller; the tool cannot verify that both counters cover the same
work. A changed report invalidates attribution until a matching record is supplied.
Without telemetry, reports say **unmeasured**. The paused broad-goal counter is
not a baseline for current JCT work. No token reduction has yet been measured.

The active Jordan handoff is [Current.md](../prover/jordan/Current.md). It links
to checked artifacts and the next consumer obligation rather than reproducing
the complete history. Keep it short and update it at milestones.

## Integration plans

`python3 tools/proof-plan.py prover/jordan/grid-plan.json` displays the current
integration obligations. Use `--report DIR` (repeatable) to attach passed
`proof-dev` observations, or `--json` for structured output. The schema is
`{family, target, nodes}`; each node has `contract`, `requires`, and optional
`theorem`. Contract links are relative to the repository. The tool checks links,
cycles and orphan nodes, and queries the current prover's `--list` for actual
availability. It never admits facts or treats a callback as a checked proof.
Reported verification is historical evidence, not a substitute for replay;
different prover hashes are marked. Run `make check-proof-plan` for its tests.

Optional `MICROMATH_FOL_STEP_LIMIT` and `MICROMATH_FOL_UNFOLD_LIMIT` environment
variables bound each FOL comparison/evaluation's inclusive kernel calls and
definition expansions. Zero/unset disables each limit; no budgets apply by
default. The runner records supplied values in `proof_options`, and exhaustion
is a failed run with bounded diagnostics. See the proof-writing guide for the
C scope API, counting details, and fresh-build caveats. Run
`make check-proof-budget` for focused budget tests.

Each run writes a new artifact directory. Keep `report.json` with its logs and
certificates when comparing costs. New reports use JSON schema version 2;
comparison also accepts version 1 with warnings about missing option records:

- `status`: running, passed, or failed; failed runs include `error`.
- `base`, `initial_state`: paths and SHA-256 hashes of inputs.
- `binaries`: SHA-256 hashes of the builder, prover, and independent checker.
- `proof_options`, `compile_configuration`: proof options and compiler flags;
  compilation configuration is unknown with `--no-build`.
- `commands`: exact argument arrays, log names, return codes when available,
  elapsed wall time, and child user+system CPU time. The active command is
  saved before it starts, so the report is available during long builds.
- `results`: per-challenge continuation, and optionally fresh/reuse records,
  with exported/generated kernel steps, bytes, hashes, checker status, and prover
  wall/CPU time. With `--profile`, also includes `profile` phase/operation rows and
  `named_costs`: preparation, target, outside, and per-lemma build/load/reuse
  counts and inclusive/own generated-call costs.
- `final_state`: saved theory from the last successfully completed run, present
  on an overall passing report.

Continuation results include whatever prerequisites were missing from the input.
Named cost accounting partitions work at actual builder boundaries; unnamed lazy
preparation remains with the enclosing builder. Inclusive counts overlap and
must not be summed. See the proof-writing guide for precise attribution limits.
Do not add fresh and continuation costs as if they were disjoint work.

## Initial workflow validation

The runner was exercised on `sequence-changes-bounds`, extending the saved
`sequence-changes-step` state, in both debug and optimized selected-unit modes.
All three certificates (continuation, fresh, reuse) were byte-identical across
those two runs and independently checked.

| Run | Exported | Generated | Bytes |
|---|---:|---:|---:|
| Continuation | 3,119 | 4,548 | 38,312 |
| Fresh finitary theory | 340,344 | 488,070 | 3,372,454 |
| Saved-result reuse | 4 | 6 | 40 |

On this workspace, the selected-unit debug build took 1.37 seconds versus 3.63
seconds for the optimized build. Continuation generation took 0.62 versus 0.37
seconds. These are single-run observations, not stable performance guarantees;
the tradeoff is faster compilation and slower proof generation. The exact logs
and hashes are in `build/proof-dev/tooling-{debug,optimized}/report.json` when
those local artifacts are retained. They are not required repository fixtures.

Regression verification also passed 180 FOL checks and the graph-function/binder
suite, including read-only diagnostic output over a deeply shared term DAG.
No full topology or cardinal proof-suite pass is claimed by these tooling tests.


## Trial on vertical polygon motion

The cyclic-parity work exercised failed builds, shape diagnostics, profiled
continuation, fresh-axiom reconstruction and saved-result reuse. Fresh checking
found a dependency that unnecessarily unfolded an already named polygon edge;
saved-result checks alone could not expose it. Active proof scopes now accompany
failure diagnostics under `--profile`, with bounded escaped output. Regression
tests cover deep scope stacks and verify that diagnostic calls change neither
kernel state nor profiling counters.

The fresh vertical-motion chain used over 1,024 distinct profiling labels,
including the real arithmetic library. The profiler now permits 4,096 and gives
an explicit capacity diagnostic. Measurements are in
`build/proof-dev/vertical-motion-checked/report.json` and the preceding
`build/proof-dev/cycle-checked-folded/report.json` when retained locally.

A remaining development cost is recompiling the older aggregate topology
translation unit. Active Jordan proof modules and the Jordan statement modules
now compile separately, with private shared interfaces. Automatic fold
changes are intentionally avoided: a mismatch can signal a wrong theorem shape,
so diagnostics should expose it rather than silently expand more mathematics.
