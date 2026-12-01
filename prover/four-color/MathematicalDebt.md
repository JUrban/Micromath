# Mathematics remaining after the full computational replay

Development order and acceptance gates: [MathematicalPlan.md](MathematicalPlan.md).

2026-11-26: the user reports completion of the server run, extraction of its
journal, and successful checking against the experimental prefix. The reported
stage-10 boundary is 46,511,528,712 uncompressed bytes, before final assembly.
The server's `fixed.assumptions` has **613 distinct equations**. The artifacts
remain on the server; this workspace has not independently rerun that full
proof. This reported milestone supersedes older pending full-replay gates.

The exercised path covers all 633 configuration exclusions, reflection, the
uniform charge bound, presentations for degrees 5..11 and the original
geometric challenge. No unimplemented input-dependent check is currently known
in that path. This remains a proof relative to fixed mathematical assumptions.

M1 update: the two program-induction equations now have ordinary proofs and
are removed from the compiled exporter. Bounded audits show core 403 and sparse
semantic prefix 413. The old full server inventory below remains historical;
its corresponding count would now be 611, pending a full new inventory/export.
See [ProgramLaws.md](ProgramLaws.md).

M2 update: all 251 color/trace/extension equations now have ordinary proofs.
The current core count is 152 and the sparse prefix count is 162; the full
projected count is 360. See [InterpreterLaws.md](InterpreterLaws.md). Before
proving the remaining interfaces, consult the
[semantic/computational interface review](SemanticInterfaceReview.md); a proof
program validator is not automatically the best mathematical interface.

Interface redesign update: current core **153**, sparse semantic prefix **163**.
One global polynomial-to-semantic-cover rule replaces witness-dependent use of
coverage; presentation claims compose directly through fixed local/root rules.
M3/M7 proofs remain open. No full current inventory has been generated, so the
360 projection above is historical, not a current measured total. See the
[implemented redesign](SemanticInterfaceReview.md#implemented-redesign-and-measured-gate).

## Counts in the reported server run

These count unique admitted kernel equations, not independent mathematical
ideas or a minimal dependency closure. Unused fixed preparation may remain.
Ordinary base axioms are not included.

| Interface block | Assumptions |
| --- | ---: |
| Core coloring interfaces | 405 |
| Additional structural/encoding, boundary/candidate, occurrence and sparse-color interfaces | 10 |
| Additional shared reflection, bounds/presentations and final assembly | 198 |
| Total | 613 |

The core 405 comprises 152 sufficient-flip compiler equations, 229
observation/seed interpretation equations, 22 extension equations, and two
flip-program induction interfaces. These mix small constructor equations and
palette/direction specializations with semantic soundness. They are not 405
separate difficult graph-theoretic theorems.

Standalone inventories overlap: the current local integration report has 186
admissions in its presentation component, 19 in its uniform-bound component,
and one in reflection. Do not add these to 415 plus the seven final laws:
shared bodies are deduplicated. The seven laws below are already in 613.

## Difficulty and theorem families

These are planning judgments, not measured implementation costs. The number
of supporting ordinary library theorems is not yet known.

* **Constructor equations and finite scans: routine to moderate.** Lists,
  balanced-tree folds, mask/trace observations, small color tables and recursive
  program evaluation. Prove common principles using the existing list and
  natural-recursion library, then specialize palettes and directions.
* **Matching and Kempe-goodness semantics: substantial.** Noncrossing matching
  decomposition, coverage interpretation, palette invariance, and deriving a
  good source boundary from covered good predecessors. Separate matching
  algebra from the planar theorem supplying exterior Kempe closure.
* **Map structure, occurrence and contraction: major.** Validator soundness,
  minimal-counterexample properties, cut/glue/separation, safe contraction to
  a smaller eligible map, and transport of its coloring back to the patch and
  exterior. This is a central difficult dependency chain.
* **Discharging and presentation soundness: substantial.** Universal semantics
  of rule matching, occurrences, degree refinements, charge bounds and scoped
  presentation constructors. Concrete tables and degree cases are already
  certified relative to these laws. Euler/cubicity and transfer cancellation
  supply positive charge.
* **Minimality and final logical assembly: mostly moderate or routine.** Use
  least natural-number size and interval logic; no new catalog computation.
* **Geometric transport: major, separate from the finitary core.** Turn finite
  planar drawings into suitable maps, including dualization, bridges, isolated
  vertices and disconnected graphs; transport face colors to vertex colors.
  Existing Jordan/topology results are tools, not a proof of this interface.

## The seven final-assembly interfaces

| Name in `final.assumptions` | Expected difficulty |
| --- | --- |
| `empty-interval` | Routine unfolding/order |
| `extend-interval` | Routine interval decomposition |
| `degree-cover` | Routine inside/outside case split |
| `positive-hub-elimination` | Routine logic once positive charge and degree exclusions are supplied |
| `minimality-reduction` | Moderate: least finite size via natural minimum |
| `Euler-positive-charge` | Substantial: finite-map structure, Euler/cubicity, cancellation |
| `drawing-color-transport` | Major geometric/combinatorial bridge |

## Completion criterion

Replace each needed experimental assumption with a kernel proof of its exact
formula from ordinary axioms. Check hypotheses and totalization conventions:
the computational certificate does not establish truth of admitted formulas.
A faulty interface would require repairing its consumers. Integrate the proved
theorem getters and re-export/recheck from ordinary axioms; this is additional
engineering work, even though no new catalog search is currently indicated.

Start with constructor/scan families and shared induction interfaces, while
preparing the map/occurrence argument. Preserve efficient generated consumers;
do not replace fixed mathematical debt by graph-specific admissions. See
[AdmissionPlan.md](AdmissionPlan.md) for contracts and
[FinalAssembly.md](FinalAssembly.md) for the final consumer.
