# Uniform graph-extension compilation

This records the extension-only milestone. The later
[global observation migration](ObservationInterfaces.md) removes the remaining
24 concrete observer admissions and adds one extension singleton equation
(22 extension schemas now). Measurements below are historical matched controls.

The integrated exporter now derives its graph-specific extension equation from
**21 graph-independent experimental schemas**. It no longer admits that
equation separately for each graph. This is a compiler milestone, not a proof
of extension soundness from ordinary axioms.

## Data and consumer contract

`definitions/four-color/extension-code.{h,cpp}` constructs finite data using
the existing `listCons`, `listConcat`, Boolean constants and pairs. It imports
no prover code and introduces no assumptions:

```
graph = (interiorEdges, (boundaryGroups, interiorVertices))
endpoint = (pathToLowBit, pathToHighBit)
boundaryGroup = (boundaryEndpoint, interiorNeighborTree)
```

Paths are lists of 0/1 projection choices. Interior bits and boundary bits use
balanced tuples; interior vertices follow their original increasing labels,
and boundary vertices follow the supplied ring order. Edge and neighbor lists
are balanced concatenation trees. Boundary groups form a list in ring order.
Isolated interior vertices and empty boundary-neighbor groups are retained.
The ring cycle is implicit; the existing input restriction rejects additional
boundary chords or missing cycle edges. This does not certify a planar patch
or a valid contraction.

The previous opaque occurrence constant is now the application
`counterexampleAtDiagram(graph, boundaryBits)`. Its intended interpretation is
an exterior obstruction with this diagram and boundary coloring. The connection
to a minimal map counterexample remains a mathematical obligation. Both the
compiled and comparison paths use this same application. In particular, the
descriptor is not unrelated data supplied beside an opaque proposition.

For arbitrary interior bit data I, boundary bits B and an extra premise Q,
the admitted global soundness interface is:

```
InteriorCheck(interiorEdges(G), I)
  -> ((counterexampleAtDiagram(G,B) && Q)
        -> BoundaryCollision(boundaryGroups(G), (I,B)))
```

The compiler specializes G and B, with Q the existing contracted-coloring
premise. It proves exactly the existing SAT consumer equation:

```
true = check(I) -> (bad -> collision(I))
bad = counterexampleAtDiagram(G,B) && contractedProperColoring
```

`check` is the balanced conjunction of interior-edge inequalities. `collision`
is ordered by boundary vertex, then color. Each leaf is
`anyInteriorNeighborHasColor(c) && boundaryVertexHasColor(c)`; neighbor unions
are balanced. Color tests and bit inequality are Boolean definitions. There
is no admitted per-edge or per-coloring truth. Concrete witness evaluation
still proves interior properness and eliminates the corresponding bit tests.

## Fixed interfaces and proof construction

| Global schema family | Count |
|---|---:|
| Path selection: empty, zero head, one head | 3 |
| Interior check: empty, cons, concatenation | 3 |
| Neighbor color: empty, cons, concatenation, for four colors | 12 |
| Boundary collision: empty, group | 2 |
| Extension exclusion for arbitrary diagram and coloring | 1 |
| Total | 21 |

`experiment/extension-interface.{h,cpp}` declares these before recording, then
derives the concrete interface during recording. Native kernel substitutions
evaluate paths and list folds, sharing applications. Boolean unit templates
are proved, not admitted. Endpoint validation requires the compiled result to
be the **exact independently constructed SAT formula**, including its ordering
and balanced subtrees. The result is cached once per diagram. Temporary
applications are released after the family clauses are established, before
SAT replay. Repeated lookup generates zero calls.

The schema equations do not mention a particular diagram, boundary length,
contraction or coloring. Their mathematical definitions/proofs are still
pending; the opaque operations live only in the isolated experiment.
Cross-process sharing is not implemented or included in the savings.

## Measured cost

Cf219, same witness, `5,3,2,1,1,1,1` layout, SAT inputs, LRAT and options:

| Measurement | Admitted extension control | Compiled extension |
|---|---:|---:|
| Generated calls | 8,496,268 | 8,501,362 |
| Exported steps | 6,514,185 | 6,518,124 |
| Certificate bytes | 94,884,244 | 94,937,958 |
| Peak theorem slots | 1,617,220 | 1,617,311 |
| Generation seconds | 5.582 | 5.558 |
| Experimental admissions | 179 | 199 |

The extension compiler itself costs **5,477 calls**, shared across 148 used
broad-family proofs. This is included in `diagram.family_calls`, not additional
to it. The net overhead is **3,939 exported steps / 53,714 bytes** (about 0.057%
of certificate bytes). Timing differences in these single runs are noise.
The 199 admissions replace one concrete equation with 21 fixed schemas.
The compiled run peaks at 1,164,332 KiB RSS.

Small-diagram matched overheads:

| Graph | Compiler calls | Extra exported steps | Extra bytes |
|---|---:|---:|---:|
| Wheel | 905 | 563 | 5,845 |
| Two interior vertices | 1,256 | 748 | 7,139 |
| Uneven tuple, isolated vertex, empty neighbor group | 1,614 | 809 | 7,674 |

Both the kernel checker and independent checker accept these experiments.
`make check-four-color-extension` tests these shapes, fixed admission counts,
zero-call reuse, the admitted control and legacy count-admission mode.
`check-four-color-covers` additionally tests corrupted interior witnesses and
incomplete matching covers, which must still fail.

Reproduce cf219:

```
make -j2 build/four-color/flip-certificate
python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/scans-current/cf219.witness \
  --block-layout 5,3,2,1,1,1,1 \
  --output build/four-color/extension-cf219
```

Add `--admitted-extension` for the matched control (comparison only).
Reports are in `build/four-color/extension{,-control}-cf219/summary.json`;
the driver discards large dumps/certificates after checking.

## What remains admitted

There are **199 admissions** in this run:

- 152 global sufficient-flips/compiler schemas;
- 21 global extension/compiler schemas;
- 2 global flip-induction interfaces;
- **24 boundary-observation interfaces containing the concrete graph's filters**.

The last family has a fixed count but is not yet a collection of genuinely
graph-independent equations. It needs its own uniform specialization compiler.
Thus it is too early to say only global theorem proofs remain. After that
compiler migration, the computational interfaces still need mathematical
definitions and global proofs. Per-configuration shape/contraction certificates,
minimal-counterexample theory and catalog unavoidability/discharging are
separate remaining obligations for the complete four-color theorem.
