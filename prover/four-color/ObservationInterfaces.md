# Global interfaces: no generated admissions on the default diagram path

Current mathematical replacements: see [InterpreterLaws.md](InterpreterLaws.md).
M1 and partial M2 reduce the core inventory below from 405 to 176. The tables
and measurements in this document retain the historical computational baseline.

The default integrated exporter now derives the remaining 24 graph-specific
observation equations. Its **405 experimental admissions are fixed mathematical
schemas**, independent of the diagram, seed witnesses, boundary length and
SAT color data. This does not prove those schemas from ordinary axioms.

The graph-extension compiler and the observation compiler share
`experiment/extension-interface.{h,cpp}`. Their data construction uses
`definitions/four-color/extension-code.{h,cpp}`. See
[ExtensionInterfaces.md](ExtensionInterfaces.md) for the graph representation.

## Uniform mathematical interface

The model is `(graph, seedWitnessTree)`. Each seed is its actual interior bit
tuple, not an asserted compatibility mask. The seed tree uses balanced
concatenations of singleton lists, matching the existing balanced seed union.
The interpretation equations express:

```
Seed(G,W,T) = InteriorCheck(G,W) && Compatibility(G,W,T)
Good((G,S),T) = UnionOfSeeds(G,S,T) || ResidualGood(G,T)
```

Compatibility reconstructs colors by XOR along the three-letter edge trace.
At each boundary vertex it checks that no adjacent interior vertex has that
color. It accepts only a correctly closed trace of the required length.
The original seed checks remain part of goodness; their truth is still proved
by kernel Boolean evaluation. The symmetric two-bit equality representation
of interior checks now matches the uniform graph interpreter directly.

`ResidualGood` is a graph-indexed semantic operation, replacing the old
unparameterized residual predicate. A proposed mathematical interpretation is
the full graph-specific Kempe-good predicate, with seed inclusion showing that
the displayed union has the same meaning. This interpretation and its proofs
remain mathematical obligations, not compiler checks.

For each of the fixed 24 color permutations p, the global exclusion schema is:

```
false = Good((G,S),T)
          && (Observe_p(G,B,Occurrence(G,B) && Q,T) && M)
```

Here G, S, B, Q, T and M are parameters. The observation scan tests successive
boundary colors under p, retaining the guard `Occurrence(G,B) && Q` in its
weights. Q becomes the contracted-coloring premise; M remains the arbitrary
SAT filter accumulator. The concrete result is exactly the existing consumer:

```
false = good(X,X) && nativeBoundaryState(X,Y)
```

There is no intermediate OR clause, changed SAT task, or added challenge
hypothesis. Native LRAT filtering and its literal-order optimizations remain
in use. Palette and scan equations refer only to the fixed four-color alphabet,
not to a particular graph.

The audit also exposed a dependency in the sufficient-flips compiler: its old
"global" predecessor and closure schemas embedded the concrete `good`
definition. These now take the model explicitly. Generic predecessor and
matching-witness operations are specialized to the model, and the original
consumer forms are recovered by kernel substitutions. Their number remains
152, but their bodies are now independent of graph data as well.

## Compilation and retention

The interpreter compiles goodness once, then each used palette observation
once. It validates the exact resulting symbols against the separately built
seed union and native scan. Recursive scan outputs stay folded when replacing
the trace argument. Repeated requests use retained theorems, not admissions.

Repeated closed neighbor groups have shared partially instantiated templates.
When compatibility's weight is proved false, the compiler closes the conjunction
without interpreting the recursive alternatives. Both optimizations use kernel
equalities; no host coloring test discharges an obligation. Native observer
outputs preserve their existing constructor shape, even when that shape has a
redundant Boolean conjunction, to avoid conversions in LRAT consumers.

Temporary applications and the partial templates are released after theory
input preparation. A lifetime bug exposed by this work is fixed in
`prover/core/theory.c`: registered unary/constant evidence now owns a reference,
so destroying an unrelated application cache cannot free it. A targeted recipe
test checks unary registration under slot reuse; constant and recipe suites
also independently replay their proofs.

## Admission inventory and audit

| Fixed family | Schemas |
|---|---:|
| Sufficient-flips/compiler interfaces | 152 |
| Graph extension and data interpretation | 22 |
| Seed compatibility recurrence | 8 |
| Seed-tree and goodness interpretation | 5 |
| Native boundary recurrence: 24 palettes × 4 states × 2 cases | 192 |
| Generic observation exclusion, one per palette | 24 |
| Flip induction | 2 |
| **Total** | **405** |

The extension family gained one singleton rule to preserve the exact raw
interior-check expression. The 229 observation/seed schemas replace 24 concrete
observation admissions. There are **zero graph-, state-, cover-, seed-family-,
or rule-generated admissions on the default integrated path**.

Before dumping, the exporter traverses every admission's defining DAG and
rejects dependencies on the concrete graph, model, seed root, goodness, guard,
or color primitives. The inventory and report record `global_admission_audit`.
A diagnostic fingerprint unfolds definitions and renumbers opaque primitives
by first occurrence, ignoring symbol IDs and names. Tests compare it across
different diagrams. It is a regression aid, not logical evidence or a
cryptographic certificate; the kernel and independent checker remain the
proof validators. Cf219's fingerprint is `10671264498816872520`.

Explicit legacy comparison options, such as `--admitted-observations`,
`--admitted-rules`, `--admitted-extension`, and `--clause-inputs`, deliberately
retain their old admissions. They do not receive the global-only audit marker.
The admitted-seed and admitted-compatibility controls also use the old
observation interface. These are measurement controls, not the default result.

## Cf219 measurements

Same witness, layout `5,3,2,1,1,1,1`, contracted-coloring clauses, LRAT and
optimized build. The control uses `--admitted-observations`; it retains the
previous local sufficient-flips interface as well.

| Measurement | Admitted observation control | Global interfaces |
|---|---:|---:|
| Generated calls | 8,544,254 | 9,208,275 |
| Exported steps | 6,513,357 | 6,847,122 |
| Certificate bytes | 94,876,556 | 99,775,586 |
| Peak theorem slots | 1,619,851 | 1,709,307 |
| Generation seconds | 5.343 | 5.620 |
| Experimental admissions | 200 | 405 |

Net overhead is **333,765 steps / 4,899,030 bytes** (5.12% / 5.16%). These
are single-run timings, not a timing benchmark. Peak exporter RSS is about
1.15 GiB. Both checkers pass. No across-process sharing is included.

`diagram.goodness_compile_calls` is **660,675** calls, currently charged within
sufficient-flips preparation (`cover_steps`). The later palette interpretation
cost, `diagram.observation_compile_calls`, is **11,931**, charged within native
observation/SAT-input preparation (`final_steps`). These are subcategories,
not additional top-level costs. Repeated observation requests take zero calls.

Current counter convention (M3.11): `native_eval_calls` and `native_good_calls`
exclude lazy `observation_compile_calls`, just as native schema preparation is
excluded. The preparation is still counted in total generated calls and in its
own counter. This makes comparisons of concrete observation applications
independent of which earlier theorem prepared a shared prerequisite. The
historical figures above predate this attribution change.

The first implementation exported 6,877,052 steps / 100,224,309 bytes. Explicit
model specialization, shared neighbor templates and false-guard short-circuiting
reduce it to the final figures above. Further savings in model compilation are
possible; this work does not establish a new full-catalog size estimate.

Reports:

- `build/four-color/global-interfaces-cf219/summary.json`
- `build/four-color/observation-control-final-cf219/summary.json`

Reproduce with the command in [Current.md](Current.md); add
`--admitted-observations` for the control. The runner removes large proof/dump
artifacts after both checks.

## Remaining work

For this computational pipeline, the remaining admissions need **mathematical
definitions and global proofs**, rather than further graph-specific admission
compilers. The existing abstract closure, scans and matching theory are useful
inputs. The 405 schemas include easy interpreter equations as well as the
difficult graph/Kempe soundness statements; they are not 405 independent hard
theorems.

The full four-color theorem still needs the per-configuration shape/contraction
certificates, minimal-counterexample and planar-map theory, and catalog
unavoidability/discharging. These are separate mathematical branches; proving
the global computational schemas alone does not finish four-color.
