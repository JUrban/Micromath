# Computational coverage and remaining replay gates

Updated 2026-11-24. The target is the original four-color challenge, relative
only to fixed mathematical interfaces. No configuration exclusion, degree
exclusion, or concrete search result may be admitted.

The full driver exists, but **there is no checked end-to-end certificate yet**.
Constructor coverage, a complete presentation with hypotheses, and a closed
degree theorem are different milestones.

The server setup is now in [ServerRun.md](ServerRun.md), including a portable
source/input bundle, complete archive preflight, cached preparation, and
bounded-memory proof slicing. All 34,060 archived bounds passed the host
capability audit; actual whole-instance kernel verification remains the server
run's responsibility, not a result inferred from that audit.

## Optimized bound compiler integration

Use `--signed-bounds` with `diagram-batch.py`, `presentation-replay.py`, or
`full-replay.py`. It selects the same explicit profile in `bound-options.py`
at prefix preparation and replay. This profile uses native source facts,
sparse interval observations, one signed scalar count, and guarded Boolean
proofs. Unsupported obligations fail; it does not fall back to the older
bound compiler. Resource limits remain in force.

The enclosing hubcap consumer previously omitted `native_bound_recipes`.
Consequently its run-box constructors failed before the scalar proof began,
although the standalone bound compiler worked. The consumer now installs the
same recipes as the standalone and presentation consumers.

An impossible root is closed before constructing a natural-number scalar
allowance. In particular, a root contained in a proved excluded configuration
can satisfy a negative charge bound. The compiler applies the existing
`semantic-charge-excluded` theorem with its actual containment evidence.
Removing the exclusion is rejected; no new mathematical assumption was added.

## Checked tests

Every positive entry below passed both `check-solution` and the independent C
checker. Tests retain reports, not dumps or certificates. These are bounded
coverage tests, not a full-catalog cost measurement.

| Check | Coverage | Exported steps |
|---|---|---:|
| First hubcap's individual bounds, degrees 7–9 | All 19 bounds; archived node kinds 0–4 | at most 2.03M per bound |
| First complete hubcap, degree 7 | All local bounds and weighted assembly | 2,883,799 |
| First complete hubcap, degree 8 | All local bounds and weighted assembly | 2,680,265 |
| First complete hubcap, degree 9 | All local bounds and weighted assembly | 2,802,829 |
| Complete degree-5 presentation | All commands; configuration exclusions remain hypotheses | 2,347,109 |
| Live cf001 exclusion into a charge bound | Actual coloring evidence; no repeated source-graph validation | 1,327,794 |
| Separate prefix reload | Two actual coloring exclusions; fresh/reloaded proof bytes identical | 2,524,484 |

The scoped integration regression additionally checks direct reducible matches,
both split orders, broader-base label reuse, rotation, reflection, closed
labels, four typed-fan/base-fallback combinations, and reuse across distinct
label contexts. Its 13 positive cases pass; missing bound/source, self-label,
and treating an open label as closed are rejected.

The signed-count regression checks a real branch-dependent source-credit
obligation, saved recipe reuse, empty targets with root credit, and the excluded
root with a negative allowance. It also rejects an unjustified stronger bound.

Reproduction (build prerequisites through the Make targets):

```sh
make check-four-color-semantic-integration
make check-four-color-signed-live
make check-four-color-signed-prefix
make check-four-color-signed-counts
python3 prover/four-color/experiment/semantic-coverage.py \
  --degrees 7 8 9 --cap 0 --hubcap --output build/four-color/coverage-NEW
```

`semantic-coverage.py` reports every selected case, including failures, and
defaults to 20 seconds, 1 GiB per child and 6M generated calls. Standalone
certificates have a 32 MiB file limit; hubcaps stream through both checkers.
Its `complete` field means *all requested cases passed*, not a complete degree.
`--select-only` is an untrusted inventory and proves nothing.

Reports from this milestone:

- `build/four-color/semantic-coverage-first-caps/summary.json`
- `build/four-color/semantic-coverage-hubcaps-native/summary.json`
- `build/four-color/semantic-integration-regression.json`
- `build/four-color/degree5-signed-coverage/summary.json`
- `build/four-color/signed-source-integration.json`
- `build/four-color/signed-prefix-results.json`
- `build/four-color/signed-coverage-edge-cases.json`

## What remains

The existing consumers implement the reference's command families: hubcaps,
explicit reducible matches, Similar labels including reflections, and ordinary
and typed fan splits. The reference census covers all seven presentations:
14,421 commands and 34,060 local bounds. A syntax census is not kernel evidence
for those instances.

The remaining large verification gates are:

1. Replay all required configuration exclusions with the integrated coloring
   producer (all 633 structure/encoding checks alone are already checked).
2. Replay complete closed roots 7, 8 and 9. Earlier complete roots 5, 6, 10,
   11 and the uniform outside-degree bound passed, but not all with this new
   profile. Small optimized tests cannot replace those full-run gates.
3. Run the full driver with one exact fixed prefix, discharge every remaining
   hypothesis, and check the final original challenge in both kernels.

`full-replay.py --signed-bounds --prefix-only` and then the same command with
`--load-prefix FILE` provide the separate construction/replay route. See
[FinalAssembly.md](FinalAssembly.md) for its seven archive arguments and
streaming/resource controls. Do not launch the large run under the current
bounded-work policy; the driver is ready for a separately provisioned run.

The H/Y construction-invariant pilot is an optional replacement for a working
graph validator, not a missing correctness prerequisite of this route.

## Size estimate

The recent **27.39–28.55 GB** forecast is for coloring, extrapolated from ten
samples. It is not a measured complete coloring certificate or the full 4CT
certificate. The all-633 structure/encoding survey measured **2.537 GB** in
106 fresh batches, with shared preparation repeated between batches.
Those costs are not simply additive to the integrated coloring forecast.

There is not yet a defensible total for the optimized unavoidability replay.
The historical 19.99 GB degree-10 and 6.13 GB degree-11 streams include coloring
and older implementations; adding them would double-count work and mix
backends. **“Around 30 GB for the full proof” is therefore not established.**
The full stream's byte counter is the eventual measurement; a pipe avoids
occupying that much disk without omitting any checked proof steps.
