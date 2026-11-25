# Structural and coloring certificate assembly

`flip-certificate --structure INPUT` now proves the structural, encoding and
coloring conclusions in **one kernel state and one proof recording**. The
standard and independent checkers accept the combined certificates. No new
admitted schema is needed for assembly.

This is still an experiment under fixed global mathematical schemas, not a
minimal-counterexample exclusion theorem from ordinary axioms.

## Exact result and correspondence

For structural data D, adapter data P, actual coloring code K, boundary bits B
and the reconstructed contracted-coloring/lex premise Q, the challenge is:

```
(structureConclusion(D) && encodingConclusion(P)) &&
    !(diagramCodeBad(K,B) && Q)
```

The two components share the **actual K node**. The adapter receives K directly
from the coloring context, rather than comparing graph names or using an
independently rebuilt code as its conclusion. It checks every entry against the
numbered structural layout. The contracted edges are likewise read from the
coloring context, encoded using its actual vertex paths, and checked against
the structural contract. A change in either object must be justified by the
encoding proof; it cannot pass through host-side identity assertions.

`encodingConclusion` supplies the injective vertex renaming, equality of the
decoded graph, ordered ring correspondence and contracted-edge correspondence.
See [EncodingCertificates.md](EncodingCertificates.md) for its exact statement.
The final conjunction uses the existing prepared conjunction theorem and
**one kernel operation**.

`diagramCodeBad` still means failure of the defined combinatorial Kempe-goodness
predicate at a valid boundary. It is not the definition of occurrence in a
minimal counterexample. Q is the explicit Boolean conjunction generated from
vertex, edge, contraction and lex clauses. The mathematical connection from a
minimal counterexample and its contracted coloring to these predicates remains
open, including the color-encoding and palette-normalization interfaces. The
combined challenge does not silently replace that obligation with a stronger
assumption or claim that unavoidability has been proved.

## Implementation and theorem lifetimes

- [`structure-proof.cpp`](experiment/structure-proof.cpp) holds the reusable
  structural evaluator. Its small header separates preparation, proof and
  reporting. It borrows the caller's definition state, metadata, recipe scope
  and proof recording; it does not initialize or reset the kernel.
- [`structure-certificate.cpp`](experiment/structure-certificate.cpp) remains
  the standalone CLI wrapper.
- The coloring context exposes its actual code and encoded contracts through
  two constructor-only accessors. The verifier checks those objects directly.
- All 86 structural/encoding schemas are prepared before the combined snapshot
  and recording. The coloring inventory remains 405 global schemas. Thus the
  combined inventory has **491 fixed schemas and zero generated admissions**.
- The structural proof retains its final fact and releases its evaluation cache
  and temporary Boolean facts before Kempe/SAT replay. An explicit root protects
  the combined target while the SAT pipeline prunes unused prover state.
- Structural calls are reported separately from coloring preparation. Assembly
  calls belong to the final phase. A component's exported cost is `null` in a
  shared recording: only the combined certificate has a measured exported size.

The existing coloring-only and coloring-batch modes are unchanged. The new
structural option currently handles **one diagram per run**, not the coloring
batch manifest; sharing structural preparation across a future catalog batch
remains a scaling task. This restriction is explicit and checked.

## Checked measurements

Same optimized binary and cf219 inputs, positional blocks `5,3,2,1,1,1,1`:

| Certificate | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|
| Coloring only | 9,211,176 | 6,847,076 | 99,775,036 |
| Structure + encoding only | 2,186,890 | 1,474,678 | 17,381,358 |
| Combined | 11,539,405 | 8,321,221 | 120,970,957 |

The structural phase inside the combined run uses 2,186,509 calls; assembly
uses one. The combined recording exports **533 fewer steps** than the two
standalone certificates summed. Bytes are not additive: the combined encoding
uses a different symbol/theorem index space and variable-width operands. It is
3,814,563 bytes larger than the sum of the separate files despite fewer steps.

Generation performs 141,720 more calls than coloring alone plus its measured
structural phase; these do not survive into extra exported steps. Most of the
extra work is in cover preparation (103,858 calls) and count-library preparation
(34,155), with smaller cache/recipe differences elsewhere. Inclusive cover
subcategories overlap and must not be added again. This small generation
regression is recorded, not claimed as a saving.

Combined export-process wall time was 7.91 s, peak RSS about 1.46 GiB; the main
checker took 0.37 s and the independent checker 0.36 s. The prover reported
1,981,658 used theorem slots. Coloring alone took 7.02 s and about 1.14 GiB.
These are individual measurements, not timing guarantees or a catalog forecast.

Two offline fixtures also pass both checkers:

| Input | Combined generated | Combined exported | Bytes |
|---|---:|---:|---:|
| cf001 | 954,689 | 620,489 | 7,578,740 |
| cf004 | 1,218,762 | 794,510 | 10,911,719 |

Each fixture additionally rejects a changed actual coloring contract and a
missing actual coloring edge while the structural witness is kept unchanged.
The pre-existing structural mutation, encoding mutation, coloring integration
and shared-batch tests pass. The coloring-only cf219 dump and certificate remain
byte-identical to the preceding `defined-witnesses-cf219` run; the standalone
encoding certificate also retains its checked hash.

Reports: `build/four-color/assembly-cf219-v2/summary.json`,
`assembly-baseline-cf219/summary.json`, `assembly-standalone-cf219/summary.json`.
Small-case costs and regression results are in `assembly-tests.log` and
`assembly-regressions.log`. Each driver removes large temporary dumps/proofs;
the retained reports include hashes and both checker results. Workspace remains
about 2.2 GB.

## Reproduction and next obligation

```
make -j2 check-four-color-structure-assembly
python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/scans-current/cf219.witness \
  --block-layout 5,3,2,1,1,1,1 \
  --structure build/four-color/encoding-cf219/structure.input \
  --memory-mib 2304 --output build/four-color/NEW-ASSEMBLY
```

Generate `structure.input` with the structural witness producer if its saved
report directory is absent. The fixtures in the regression need no downloaded
catalog. Both the solver and the certificate generators are untrusted.

The useful workflow features were independent replay, exact phase counts,
byte-hash comparisons and mutations of the actual consumer inputs. Extraction
initially exposed duplicate recipe-scope initialization; the module now borrows
one caller-owned scope. No new generic proof machinery was necessary.

The next algorithmic branch is unavoidability/discharging certificates: inspect
`discharge.v`, `hubcap.v` and the associated rule/search data, then define the
finite search/check language and generate its local certificates under fixed
global soundness lemmas. The existing general plan's phase 6 requires coverage
of every branch, exact configuration matches, charge bounds and symbolic
unbounded-degree cases. Hard graph/occurrence/contraction mathematics remains
separate; a conjunction of the present conclusions is not itself that theorem.
