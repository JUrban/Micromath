# First finitary semantic definitions and checked laws

2026-11-20. Definitions and examples: [Finitary.md](../../definitions/four-color/Finitary.md).
There are no new axioms, opaque symbols, changes to the kernel, or changes to
`implementations/`. This starts, but does not complete, gate A of
[AdmissionPlan.md](AdmissionPlan.md).

All nine laws pass fresh construction, continuation, and saved-result reuse.
The separate C implementation also checks every fresh certificate. Figures
below include preparation from finitary axioms with the selected definitions:

| Challenge | Generated | Exported | Bytes |
|---|---:|---:|---:|
| minimal-map-noncolorable | 14,367 | 11,206 | 104,412 |
| minimal-map-eligible | 14,328 | 11,169 | 104,078 |
| to-finite-map-identity | 6,742 | 4,291 | 39,673 |
| to-color-word-identity | 6,526 | 4,090 | 37,810 |
| to-color-identity | 6,050 | 3,652 | 33,835 |
| to-color-word-idempotent | 12,517 | 8,804 | 81,563 |
| to-trace-idempotent | 17,424 | 11,990 | 111,790 |
| matching-involution | 3,648 | 2,611 | 23,994 |
| diagram-extension-good | 34,142 | 22,524 | 210,400 |

The continuation batch totals **64,602 generated calls / 44,949 exported
steps / 417,742 bytes**, with about 0.115 seconds of proof generation/export.
This is a sum of separate certificates relative to successive states, not the
size of one combined certificate from axioms. Separate fresh runs total 80,337
exported steps and 747,555 bytes, with about 0.123 seconds of generation/export.
Reuse exports four steps per result. These are initial correctness checks,
not optimized per-coloring scan costs.

Report: `build/proof-dev/four-color-finitary-foundations/report.json` (managed
retention). Reproduce with:

```sh
python3 tools/proof-dev.py four-color-finitary \
  minimal-map-noncolorable minimal-map-eligible to-finite-map-identity \
  to-color-word-identity to-color-identity to-color-word-idempotent \
  to-trace-idempotent matching-involution diagram-extension-good \
  --fragment finitary --mode verify --profile
make check-four-color-finitary
```

The seed theorem found a shared prover issue: automatic named context
dependencies did not first derive their metadata-requested arity laws. A named
constant could retain spurious substituted X/Y arguments, blocking binder
comparison. `definition_context` now proves/caches those laws just as explicit
operator groups do; metadata supplies no theorem. The seed regression passes
with caching and recipes disabled too. The existing 194 first-order tests and
36 planned-equality/replay checks pass after this fix.

The scoped folder, matching diagnostics and small independent compiler targets
were useful. A failed quantified proof also caught a source-vs-target witness
mixup in the new matching proof. Both issues were fixed without increasing
normalization budgets or weakening any statement. The next mathematical work
is output-validity/trace algebra and the exact patch/contraction interfaces,
followed by the ordinary-theory matching-cover rule. The experiment remains
unchanged and still depends on its listed admissions.
