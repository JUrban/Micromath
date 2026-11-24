# Jordan curve theorem development

For continuing development, start with the short [handoff](Current.md): next
consumer obligation, checked state, representation pitfalls, and reproduction.

The [walk/edge-set bridge](EdgeSets.md) describes the geometric representation,
its checked support and incidence laws, and the scope of traversal recovery.

Jordan's theorem is **proved**: the unchanged `jordan-curve` challenge passes
independent checking, including a fresh build from one-universe axioms. The challenge describes a continuous
simple closed real-parameterized curve in the complex plane whose complement
has exactly two nonempty connected open pieces. Definitions require one universe.
The grid-polygon target **`grid-polygon-jordan` is proved**, including the global
upper bound. Fresh, continuation and reuse certificates passed independent
checking with bare vertex lists in `build/proof-dev/list-grid-verify3/report.json`. See the [current plan](Plan.md) for the completed proof route and
[Current.md](Current.md) for the full theorem’s certificate and costs.

The [complete grid argument](GridArgument.md) specifies the interfaces through
the global upper bound; the [interface table](Interfaces.md#finite-to-topological-interfaces)
lists reusable theorems, their hypotheses, and the missing conversions.
The [integration builder](grid-integration.c) already
connects the proved upper bound to the unchanged target. Inspect the obligations:

```sh
python3 tools/proof-plan.py prover/jordan/grid-plan.json
make -j2 check-jordan-integration
```

The focused test independently checks the component helper, shared-frame cover,
upper bound and full grid target in all three modes. It also verifies that an unused alternative crossing route remains
unavailable; the full continuous-curve theorem is checked separately.

The grid **`grid-k33-obstruction` is also proved** in its original six-cycle
and opposite-crosscuts formulation. The proof constructs three arms and uses
their separating-cycle theorem; all boundary-slice and closing-edge contacts
are checked. See [Current.md](Current.md) for the completed argument and costs.
The alternative [polygon crossing obstruction](Crossing.md) remains unproved;
it is not a prerequisite of this K3,3 proof. The [arc work](ArcComplement.md) now proves simple-arc nonseparation: a common
open connected avoiding set, complement path-joining and complement connectedness
are checked through milestone 2.10. Subarc reparametrization and the wrapped
parameter-arc constructor are checked through 2.11, and the complementary arc
of an arbitrary supplied boundary subarc is checked in 2.12. First-contact
restriction is checked in 2.13, and reference accessibility in 2.14. See
[Accessibility.md](Accessibility.md) for the unchanged statement and construction.
Step 3 transfers continuous K3,3 embeddings to the grid. Its first milestone
(3.1) is checked: labelled embedding contracts and the grid-family obstruction.
Vertex collars and the nine trimmed arcs between them are constructed and
checked in 3.2–3.3. Square-boundary coverage, unique half-open coordinates,
constant radius and axial ports are checked in 3.4. Ordered square-annulus
connectors, including full trace disjointness, are checked in 3.5. The local
three-arm fan for arbitrary labelled boundary contacts is checked in 3.6.
The six fans and nine retained middles form a checked straight-ended network
in 3.7, with all simultaneous incidence and avoidance facts. Disjoint open
corridors around the middles are checked in 3.8. Joining their ports and attaching
the spokes gives the checked rectilinear realization in 3.9. Common-grid
refinement and loop removal are checked in 3.10. Applying the grid-family
obstruction in 3.11 completes continuous K3,3 nonplanarity.
[EmbeddingMilestones.md](EmbeddingMilestones.md) splits it into 3.1–3.11, with
explicit witness contracts and completion checks. Step 4 (arbitrary-curve
separation) and step 5 (exact challenge assembly) are complete. Step 4 has
[16 concrete milestones](SeparationMilestones.md). Closed-target arc restriction
and two-arc joining are checked in 4.1. The protected-arm construction is
checked in 4.2, and extraction of a fully disjoint three-arm star in 4.3.
The six-star assembly into a labelled K3,3 embedding is checked in 4.4.
The boundary cuts and three separated access windows are checked in 4.5.
The nine access arcs and their intersection classification are checked in 4.6.
Private terminal tails in all nine arcs are checked in 4.7.
Private junctions and the complete six-star construction are checked in 4.8.
Milestone 4.9 proves that every simple closed curve has at most two
complementary path components. Milestone 4.10 proves attained coordinate
extrema for the independent lower-bound branch, for any continuous curve.
Milestone 4.11 proves positive coordinate spans using connected-set coordinate
IVT and complementary-arc nonflatness. Milestone 4.12 constructs an outer
crosscut with exact endpoint contacts and coordinate bounds. Milestone 4.13
adds the disjoint middle crosscut and retains the complementary boundary arcs
with all endpoint/contact data. Milestone 4.14 joins the crosscuts inside the
complement under its explicit connectedness assumption, preserving all five
arcs and their exact contacts. Milestone 4.15 constructs all nine K3,3 edges
and proves the complement is disconnected by nonplanarity. Milestone 4.16
combines this with the upper bound into the checked exact two-component witness.
Step 5 applies `jordan-from-path-components` to finish the full Jordan theorem.

```sh
python3 tests/test-jordan-crosscuts.py --package theta-k33 \
  --report build/proof-dev/k33-verified
```

## Prove and check the full theorem

```sh
# Builds the needed binaries, proves from one-universe axioms, and checks.
python3 tools/proof-dev.py topology jordan-curve --mode verify --profile
# Equivalent focused test, including fresh construction and saved-result reuse:
make -j2 check-jordan
```

To retain a standalone challenge and certificate for export, add
`--keep-artifacts --output build/proof-dev/jordan-export` to the runner command
(use a new directory). The `jordan-curve-fresh.umd` / `.ump` pair from verify
mode starts with bare axioms. Check it with `./check-solution CHALLENGE PROOF`.
The recorded full certificate has 8,044,027 steps and 92,745,243 bytes;
proof generation took about 8.8 seconds on this machine. Generated kernel calls
are 16,126,023; these are distinct from exported certificate steps.

## Build and inspect the challenge

```sh
make -j2 build-axioms print-dump definitions/build-jordan-challenge
./build-axioms --universes 1 build/jordan-axioms.umd
./definitions/build-jordan-challenge jordan-curve build/jordan-axioms.umd build/jordan.umd
./print-dump --math build/jordan.umd
```

Only print definition-only dumps when inspecting statements. A developed theory
can contain hundreds of thousands of theorems.

## Find statements and reusable helpers

```sh
python3 tools/proof-search.py finite minimum --family topology --kind theorem
python3 tools/proof-search.py --show finite-sequence-minimum --kind theorem
python3 tools/proof-search.py --show topology_finite_label_value
```

Search reads the current source without compiling. Results distinguish public,
internal, and local helpers and point to statements and registered proof builders.
A registered builder is not evidence of a checked proof. See the
[statement-module guide](../../definitions/jordan/README.md) when adding a challenge.

## Develop a lemma

From the repository root:

```sh
python3 tools/proof-dev.py topology distance-symmetric --mode verify
python3 tools/proof-dev.py cardinals sequence-changes-zero --mode verify
```

For continuation, pass `--state path/to/theory.umd`. The runner always checks
new certificates independently. `verify` also checks construction from fresh
axioms and reuse from the saved result. Each run has a new artifact directory
under `build/proof-dev/`, with logs and `report.json`; no prior state is overwritten.
Use `--debug` for an unoptimized build of the selected proof family
(the kernel and general proving libraries stay optimized),
`--profile` for existing proof profiling, and `--help` for all options.
Unchanged runs reuse the compiled programs;
compiler-flag changes are tracked automatically. With `--profile`, reports separate
named prerequisite preparation from the selected theorem's own generated calls.
Compare two runs from the same starting theory with:

```sh
python3 tools/proof-dev.py compare build/before build/after
```

The comparison warns about mismatched inputs/options and reports step, byte,
time, prerequisite, and profile-phase changes. See the proof-writing guide for
what each cost includes.

The current catalogs come from the binaries, rather than a hand-maintained count:

```sh
make -j2 prover/prove-topology
./definitions/build-jordan-challenge --list
./prover/prove-topology --list
```

“Implemented” means a proof builder exists. It does not mean the full current
suite has been rerun. A runner report records exactly which checks were performed.

The local boundary batch has a targeted regression command:

```sh
make -j2 check-jordan-boundary
```

It checks all 18 boundary/vertex-side and finite-label lemmas in fresh, continuation, and reuse
modes. The current grid target is proved; these checks cover its boundary prerequisites. For a supplied checkpoint, run
`python3 tests/test-jordan-boundary.py --state path/to/theory.umd` after building.

## Documents

- [Current plan](Plan.md): major obligations and the next proof boundary.
- [Grid argument and contracts](GridArgument.md): complete upper-bound route,
  final consumer, and the executable [obligation ledger](grid-plan.json).
- [Proof-writing guide](../ProofDevelopment.md): theorem shapes, binders, folding,
  diagnostics, scratch lifetimes, and verification workflow.
- [Research](Research.md): sources and the motivation for the proof route.
- [Finite-path interfaces](Interfaces.md): reusable sequence, walk, and parity
  lemmas, with their premises and representation pitfalls.
- [History](History.md): archived experiments and milestone measurements.

Reusable topology is in `prover/topology/`; Jordan-specific geometry is in this
directory. Definitions remain in `definitions/`, independent of the prover.
The kernel, axioms, and independent checker are not extended for this development.
