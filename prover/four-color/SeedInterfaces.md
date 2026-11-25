# Generated seed interfaces: Boolean inclusion instead of admissions

2026-11-20. This resumes **exporter migration**, not the unfinished Catalan
mathematics. It removes one generated admission family. At this milestone the
21,516 sufficient-flips admissions were still pending; the subsequent
[uniform compiler](SufficientFlips.md) replaces them with fixed global schemas.
Neither milestone is a standard-axiom reducibility proof.

## Representation and global laws

For each selected interior witness, keep the existing predicate

```
P_i(W) = interiorCheck_i && boundaryCompatibility_i(W)
E(W)   = balancedOr(P_0(W), ..., P_n(W))
good   = E || residualGood
```

`residualGood` is the previous opaque predicate. The last equation is a kernel
definition in the isolated experiment. Neither interiorCheck nor a compatibility
fact is admitted. The checks remain leaves of E even when the host believes
that the interior is proper.

Previously, every family supplied a separate assumption
`P_i = good && P_i`. Now two generic Boolean inclusion templates,
`A = A && (A || B)` and `B = B && (A || B)`, together with order transitivity,
prove it. Start from `E <= good`, descend the balanced union, and retain exactly
the consumer-oriented family equations. Intermediate applications use scratch
slots. All families are prepared once; repeated preparation has zero kernel
calls. The templates are shared within the run, not persisted across separate
experiment processes.

No new global admission is needed for this family. This is a change of the
experimental goodness interface, **not** a proof of graph-extension semantics:
that interpretation still belongs to the remaining semantic interfaces. The
ordinary `diagramGood` definition and its proved theory are unchanged.

The change preserves the previous interface's strength. Given an old goodness
predicate G satisfying every old inclusion, interpret residualGood as G. Then
E <= G, so the newly defined goodness E || G equals G. Conversely, the new
proved family inclusions recover all the old family contracts for the new
predicate. The SAT challenge is still exclusion of the same counterexample
occurrence and contracted-coloring premise; it receives no new hypothesis.

## Integration and cost

The default diagram exporter uses the new interface. `--admitted-seeds` on
`diagram-replay.py` selects the old per-family assumptions for comparison
(the executable-level setting is `MICROMATH_DIAGRAM_ADMITTED_SEEDS=1`).
Standalone flip experiments keep their existing conditional seed premise.

Cf219, identical witness, SAT inputs, LRAT, trimming and block layout
`5,3,2,1,1,1,1`, optimized build:

| Measurement | Old family admissions | Derived family interfaces |
|---|---:|---:|
| Experimental admissions | 21,713 | 21,543 |
| Generated calls | 7,217,359 | 7,230,282 |
| Exported steps | 5,640,621 | 5,652,556 |
| Certificate bytes | 82,115,773 | 82,270,665 |
| Snapshot bytes | 16,373,645 | 16,373,680 |
| Prefix theorem slots | 511,539 | 511,539 |
| Peak theorem slots | 1,493,752 | 1,495,317 |
| Generation seconds | 4.146 | 4.187 |
| Process CPU seconds | 5.021 | 5.107 |
| Peak RSS, KiB | 1,074,884 | 1,078,300 |

These are single-run timings, not a speed benchmark. Certificate growth is
11,935 steps / 154,892 bytes (about 0.21% / 0.19%). New family preparation
performs 13,744 calls, including 1,194 calls preparing the inclusion templates;
the remainder includes shared order-recipe preparation and its applications.
It is a subcategory of seed_calls, already included in the top-level seed_steps:
do not add it again to the total. Net generated growth is slightly smaller
because other recipe/cache costs change. Repeated preparation costs zero.

Reports: `build/four-color/seed-inclusion-final-control-cf219/summary.json` and
`build/four-color/seed-inclusion-final-cf219/summary.json`. The later
`seed-inclusion-checked-cf219` run verifies the final constructor-scope fix;
its snapshot and certificate hashes are identical to the measured run. Both kernel and independent C checker accept the
full certificates relative to their explicitly listed experimental assumptions.
The runner deletes large snapshots/proofs after checking.

The remaining admissions are 21,516 sufficient-flips rules, 24 native
observation laws, one fixed-graph arbitrary-interior exclusion schema, and two
generic transducer induction laws. Eliminating a generated family does not
mean its eventual graph interpretation has been proved.

## Tests and workflow

`make check-four-color-covers` includes:

- existing checked-cover and missing-mask tests;
- a two-interior graph requiring multiple seed families, with and without the
  generated admissions, checking the inventory difference and both checkers;
- zero-call reuse of prepared family equations;
- a corrupt interior coloring supplied directly in a diagram bundle, bypassing
  the host audit: compatibility accepts its boundary but the kernel-evaluated
  interior check rejects the seed;
- raw export, the legacy seed-closing path and clause-input observations.

The compatibility suite also passes. Testing the legacy observation path found
one integration issue: after goodness became defined, recipe instantiation
unfolded it rather than consuming the supplied goodness fact. Registering good
as a folded constructor after the Boolean-only recipe reset fixes that path.
The regression exercises this explicitly.

An initial implementation allocated both residual-good and final-good atoms for
every boundary. Those unused prefix definitions have been removed: diagram
atoms are built only after final goodness is known. This avoids roughly 59,000
unnecessary slots on cf219. The prefix slot count now matches the control.

Next is the sufficient-flips compiler/global-interface migration. Do not use
this seed milestone as a reason to resume proving interval/Catalan semantics
before replacing that generated interface.
