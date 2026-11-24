# JCT completion record

Updated 2026-11-19. **Steps 0–5 are complete. The unchanged `jordan-curve`
challenge is proved**, without additional axioms. Fresh one-universe construction,
continuation from 4.16, saved-result reuse and independent checking all pass.

## Final result

For a continuous simple closed real-parameterized curve in the complex plane,
its complement is the disjoint union of two nonempty connected open sets.
The exact original statement is in `definitions/jordan/concepts.c`.

Step 5 applies `jordan-two-path-components`, conjoins the witness with simplicity,
and applies `jordan-from-path-components`. It needs no further mathematical
decomposition. See the [final interface](Interfaces.md#final-jordan-assembly-step-5).

| Scope | Exported steps | Generated calls | Certificate bytes |
|---|---:|---:|---:|
| Beyond the 4.16 checkpoint | 7,350 | 10,137 | 92,503 |
| Full fresh proof | 8,044,027 | 16,126,023 | 92,745,243 |
| Saved-result reuse | 4 | 6 | 40 |

Continuation generation took 0.92 s including theory loading; the full fresh
proof took 8.84 s wall / 8.78 s CPU. Of the incremental calls, 10,069 prepare
named component-conversion lemmas, 62 belong to the final assembly, and 6 are
outside named builders. The assembly's fresh own cost is 332 calls, including
lazy initialization. There is no new geometric argument in step 5.

Verification report: `build/proof-dev/jordan-final-verify2/report.json`.

## Retained standalone certificate

The following pair starts from bare one-universe axioms, not a developed theory:

- `build/proof-dev/jordan-final-certificate/jordan-curve.umd`
- `build/proof-dev/jordan-final-certificate/jordan-curve.ump`

```sh
./check-solution \
  build/proof-dev/jordan-final-certificate/jordan-curve.umd \
  build/proof-dev/jordan-final-certificate/jordan-curve.ump
```

The retained certificate is byte-identical to the fresh verification certificate
(SHA-256 `ca06fe741c13798d50e028e8edb673de6e36c4a62312936bee227d332ea4c2a6`).
This export run also saved a reusable theory; its 35.36 s timing includes that
work and should not be compared to the 8.84 s certificate-only generation.
Its generated-call count is 15,921,376: state-saving mode changes preparation,
while producing the same certificate. The export directory is deliberately
pinned for the final deliverable; ordinary trial retention remains enabled.
Workspace: 1.8 GB, below the 5 GB cap.

The continuation retaining earlier JCT work is
`build/proof-dev/jordan-final-verify2/jordan-curve-theory.umd`;
`proof-dev.py latest topology` locates the latest successful state if retired.

## Reproduce and regress

```sh
make -j2 check-jordan
# Or run with compact cost reporting:
python3 tools/proof-dev.py topology jordan-curve --mode verify --profile
python3 tests/test-jordan-arcs.py --package jordan \
  --report build/proof-dev/jordan-final-verify2
python3 tools/proof-plan.py prover/jordan/separation-plan.json \
  --report build/proof-dev/jordan-final-verify2
```

All 1,172 definition checks, registry tests (1,169 proof builders), module tests,
proof-plan validation and the final theorem package pass. Old negative tests
now use the still-unimplemented alternative `polygon-crossing-obstruction`.
That route, `arc-grid-enclosure` and `arc-point-accessible` remain deferred;
none is a prerequisite of the completed proof.

## Workflow notes

The only implementation friction was a unary alias in the existing converter's
simplicity predicate. Using `fol_rewrite` instead of exact `logic_rewrite`
adds the necessary checked alignment without unfolding the geometry.
Continuation, fresh and reuse checking caught and verified that repair.
The final consumer contracts were sufficient; no new lemmas or tooling were
needed. Kernel, axioms, implementations and Mathematics.md were not changed.
