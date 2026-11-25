# Four-color proof research

Reviewed 2026-11-19. This is a reference review and design recommendation,
not a proof or a kernel cost estimate. The local target is the finite
vertex-coloring statement in [the definitions](../../definitions/four-color/README.md).

The selected-source [computation pilot](Pilot.md) is now implemented; its
measured conditional obligations do not yet include kernel proofs of map
construction or Kempe/discharging soundness. Reference excerpts, license and
source-content hashes are in [data/NOTICE.md](data/NOTICE.md). No bulk download
is needed to reproduce it.

## Reference routes

### RSST: compact mathematical and computational specification

Robertson, Sanders, Seymour and Thomas's proof excludes a minimal counterexample
using an unavoidable collection of 633 reducible configurations and 32 discharge
rules. Their public outline describes internally 6-connected triangulations,
configuration occurrences and charge redistribution. It is a useful mathematical
specification for the two computational branches. [Authors' overview](https://thomas.math.gatech.edu/FC/fourcolor.html),
[original paper](https://doi.org/10.1006/jctb.1997.1750).

Their archive guide identifies `unavoidable.conf`, `reduce.c`, `discharge.c`,
`rules`, `present7` through `present11`, and explanatory TeX files. These are
better starting artifacts than a large collection of planar graph instances.
The guide documents the configuration format, including ring order and
contraction data. [Artifact guide](https://thomas.math.gatech.edu/FC/ftpinfo.html),
[reducibility archive paper](https://arxiv.org/abs/1401.6481),
[discharging archive paper](https://arxiv.org/abs/1401.6485).

### Gonthier: strongest guide for the formal architecture

Gonthier separates a finite combinatorial hypermap theorem from the geometric
translation. His account explains computational reflection, Kempe structures,
configuration constructions and their geometric side conditions. This is a
strong reason to reuse the architecture, rather than formalizing the outputs
of the original C programs in isolation. The report also warns that adjacency
data alone were inadequate for some configuration-side proofs. [Technical report](https://www.microsoft.com/en-us/research/wp-content/uploads/2012/10/4colproof.pdf).

The maintained source repository has a finite-map theorem and a separate
compactness extension. Our explicitly finite target does **not** need that
extension. Its top-level finite theorem applies a discretization result and
then the combinatorial theorem. [Top-level source](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/fourcolor.v).

The combinatorial source proves `planar_bridgeless G -> four_colorable G`,
passes through a cubic construction, and invokes unavoidability together with
reducibility. This is face coloring of a map, not immediately our abstract
vertex-coloring predicate: a duality/transport theorem is required.
[Combinatorial theorem](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/combinatorial4ct.v).

The reducibility implementation uses a uniform C-reducibility interface,
checks construction/contract data, and proves the checker sound. A sample job
invokes computational reflection for a range of configurations. Thus the small
script size does not predict a small Micromath certificate: our kernel does not
execute the same reductions natively. [Reducibility checker and soundness](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/cfreducible.v),
[sample batch](https://github.com/rocq-community/fourcolor/blob/master/theories/proof/job001to106.v).

## Recommendation for Micromath

Use the **Gonthier-style finite combinatorial route**, with RSST as the parallel
mathematical explanation and data cross-check. Do not develop two complete
backends. Retain our independently meaningful plane-graph target and prove the
connection to the finite core. Our JCT, grid/list and finite-cardinality libraries
can support that connection, but none currently supplies a general plane graph
rotation system or face theory automatically.

A dart/permutation representation is a plausible fit: lists and set-functions
already have reusable evaluation, restriction, extensionality and finite
cardinality lemmas. Represent mathematical objects abstractly, then normalize
concrete certificate instances to indexed lists. Avoid forcing symbolic proofs
to unfold large adjacency tables.

The serious implementation uncertainty is the cost of the computational branch.
Coq's computational reflection cannot be copied as a trusted evaluator. We need
Micromath proofs of the checking algorithms' soundness and of their acceptance
of the actual data, or explicit mathematical proof traces. Evaluate these
options on a small representative sample **before** scaling to the catalog.

SAT/LRAT is a possible subsidiary tool for finite Boolean obligations, not a
replacement for the graph theory. A proof that one configuration is four-colorable
is insufficient: reducibility concerns admissible boundary colorings, Kempe
changes, contractions and compatibility with an arbitrary exterior. Likewise,
no list of successfully colored finite graphs proves the universal theorem.

The main target deliberately excludes the additional tasks of arbitrary-region
map coloring and infinite-graph compactness. A future region formulation should
specify adjacency and prove its graph translation, not identify touching at a
single corner with adjacency.

## Source map and bounded acquisition

The [maintained repository](https://github.com/rocq-community/fourcolor) is under
CeCILL-B; retain its notices if incorporating code/data. The source paths below
are under `theories/proof/`, not directly under `theories/`.

| Obligation | Reference modules to inspect first |
|---|---|
| Finite map conventions and topology | `hypermap.v`, `geometry.v`, `gridmap.v`, `discretize.v` |
| Coloring, dual/edge color relationships, Kempe reasoning | `color.v`, `coloring.v`, `kempe.v`, `cube.v` |
| Configurations and occurrences | `cfmap.v`, `cfcontract.v`, `cfquiz.v`, `embed.v`, `birkhoff.v` |
| Computational soundness | `cfreducible.v`, `ctree.v`, `kempetree.v`, `hubcap.v`, `discharge.v` |
| Finite data and top-level assembly | `configurations.v`, `job*.v`, `present.v`, `reducibility.v`, `unavoidability.v`, `combinatorial4ct.v` |

These are a reading map, not a claim that each module has been translated or
fully audited here. Top-level theorem and reducibility sources were inspected;
the detailed port must audit the auxiliary modules' exact contracts. The
[repository file listing](https://github.com/rocq-community/fourcolor/tree/master/theories/proof)
provides the source inventory.

When beginning the computational pilot, obtain only the required source/data
files and one representative job subset. Pin a commit, record file hashes and
licensing, and identify the exact matching configuration/discharge versions.
No whole proof-assistant installation or bulk graph corpus is needed now.
Do not mix RSST numbering/contracts with altered formalization data without
checking the translation. Search order and successful external runs are not
mathematical evidence; replay the certificates through the unchanged kernel.
