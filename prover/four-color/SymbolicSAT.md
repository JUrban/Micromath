# Symbolic graph coloring and Kempe coverage

Status: **symbolic SAT experiments with host-checked witnesses and kernel-checked
Boolean coverage refutations**. Generic encoding/Kempe soundness and complete
cf110 reducibility remain unproved. No new axioms, kernel changes, or boundary-state table in the
producer. This corrects the scope of the earlier [bad-state SAT trial](LazySAT.md):
that trial placed a solver above an explicit state enumeration and does not
establish a limitation of SAT on the actual coloring problem.

## Vertex colors, projection, and symmetry

`color-cubes.cpp` uses two bits per graph vertex. For each edge and each of the
four colors, one clause forbids both endpoints having that color. cf110 has 23
vertices and 52 edges: 46 color bits and 208 edge clauses. Four equality indicators
per vertex support projection and symmetry, bringing the implemented formula to
138 variables. The interior is existential, not a precomputed extension table.

Full palette symmetry is broken by requiring the color word to be lexicographically
smallest among its 24 color permutations. Vertex order is boundary `b0,...,b13`,
then interior vertices in increasing map ID. Equivalently, color `c>0` may first
appear only after `c-1` appeared. This is encoded directly with the color-equality
indicators. It is not merely a preference given to the solver.

For each satisfying model, keep its interior colors and project out the exact
boundary assignment. Boundary vertex v may use any color absent from its
interior neighbors. The resulting product of allowed color sets, together with
all graph edges between boundary vertices, is a **family** of extendable boundary
colorings. One clause blocks the whole family in the next SAT query. Consequently
the algorithm does not enumerate every graph coloring or boundary coloring.

Each family has a short justification: its fixed interior coloring is proper,
and its allowed boundary domains exclude the colors of adjacent interior
vertices. A final UNSAT proof establishes completeness of the collected families
on canonical colorings. A generic palette-permutation argument extends this to
all colorings. Family members need not be individually produced or checked.

cf110 measurements (same graph, optimized build):

| Search | Families | Time | Completeness RUP additions | LRAT bytes |
| --- | ---: | ---: | ---: | ---: |
| Without symmetry | 1,536 | 0.76 s | 8,990 | 1,345,346 |
| Lexicographically least palette representative | 232 | 0.038 s | 2,606 | 254,913 |

The 232 family witnesses occupy 13,843 bytes. An independent audit enumerated
canonical boundary members **after** production and compared their exact set
with the separate H/Y trace recurrence: all 18,435 extendable boundary colorings
agree. Neither enumeration nor that table is used by the SAT producer.

## Symbolic Kempe condition

`symbolic-kempe.cpp` starts with one specified boundary coloring and one specified
invariant edge color. A boundary trace position is active if its edge color is
not the invariant color. The other two edge colors may be exchanged.

The outer SAT formula represents a noncrossing perfect matching of active
positions. A variable M(a,b) says positions a and b are paired. Exactly-one
constraints enforce matching; binary clauses forbid intersecting chords. A
chord must leave an even number of active positions on each side, so pairs with
even index difference can be omitted. This restriction is a generic matching
fact, not a claim that only sampled matchings matter.

The inner SAT formula has the graph's vertex colors and one flip bit per trace
position. Under the proposed matching, paired positions must flip together.
Inactive positions do not flip. XOR equations connect the switched trace to
the graph's boundary vertex colors. Thus SAT searches for both a legal switch
and a full interior extension, without listing switching subsets or looking up
boundary states. One boundary color is fixed to zero to remove global color
translation. The full lexicographic palette rule is **not** imposed here:
a fixed source and invariant color do not preserve every palette permutation.

If the inner problem is satisfiable, let S be its set of flipped positions. Its
concrete graph coloring proves that this switch succeeds. It succeeds for
**every matching whose chords do not cross the cut S / complement(S)**. Add the
following clause to the outer solver:

```
OR { M(a,b) : exactly one of a,b belongs to S }
```

This describes the original `--conflicts cut` mode. The default now replaces
this cut with short negative theory conflicts and minimizes their premises
before adding them to the live solver. See [ConflictMinimization.md](ConflictMinimization.md)
for the direct theory justification, minimization conditions and measured costs.

The next matching must invalidate this successful switch. This is one clause
covering a whole family of matchings, not a blocking clause for one complete
matching assignment. When the outer formula becomes UNSAT, every matching has
a successful switch. If an inner query is UNSAT, the producer reports UNCOVERED
for this color grouping and supplies the unsupported matching; it does not claim
the configuration is irreducible.

Original, unminimized measurements for two checked **first-generation local obligations** for cf110 (`--conflicts cut`):

| Boundary colors b0..b13 | Invariant edge color | All matchings | Matchings queried / switch witnesses | Clause width | RUP additions | LRAT bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `01010101020213` | 3 | 132 | 10 | 10–18 | 56 | 2,774 |
| `01210103232301` | 2 | 429 | 20 | 12–24 | 37 | 1,824 |

Both source colorings fail to extend initially. Every returned switching witness
extends directly into the graph. These runs take about 1.6–1.8 milliseconds.
The first sample comes from the previous workload sample; the second is a
seeded proper boundary sample with all 14 trace positions active. Neither is a
worst-case claim or a random statistical estimate.

For the 429-matching case, a single returned switch can cover up to 132 matchings.
Only 20 concrete graph colorings (1,185 witness bytes) and a small propositional
refutation are needed. The producer never enumerates the 429 matchings. Tests
subsequently enumerate them as an independent coverage check.

RUP additions here are **not Micromath kernel steps**. The generic encoding,
projection, palette, and Kempe soundness lemmas still need their Micromath proofs.
No kernel-size extrapolation to the complete configuration or catalog is justified.

## Micromath replay of the Boolean refutations (original conflicts)

The table below records the original unminimized conflict interface. The new
default exports 12,451 / 8,971 steps for the two Kempe cases; see
[the minimization comparison](ConflictMinimization.md).

The existing SAT pipeline imports the exact generated coverage CNF into a
fresh Boolean-only `.umd`, translates the LRAT to a `.ump`, and independently
runs `check-solution`. All three below report `challenge proven`. No experimental
axioms or new assumptions are used. This proves the Boolean negation of each
CNF. The interpretation of its variables as graph colorings/matchings, and the
mathematical justification of the generated coverage clauses, remain separate
obligations; concrete witnesses are still checked only by the host-level auditor.

| Obligation | LRAT additions | Generated calls | Exported kernel steps | `.ump` bytes |
| --- | ---: | ---: | ---: | ---: |
| 14 active positions | 37 | 45,420 | 25,931 | 245,838 |
| 12 active positions | 56 | 44,684 | 32,338 | 307,533 |
| Lexicographic coloring-family completeness | 2,606 | 433,665 | 371,623 | 3,762,007 |

Generated-call accounting (as reported by the SAT exporter):

| Obligation | Initial library preparation | Initial clauses/import | RUP replay | Final assembly |
| --- | ---: | ---: | ---: | ---: |
| 14 active positions | 3,742 | 5,839 | 35,833 | 6 |
| 12 active positions | 3,742 | 3,948 | 36,988 | 6 |
| Coloring-family completeness | 3,742 | 10,566 | 419,351 | 6 |

These partition generated calls, not exported steps. The preparation column is
the exporter's initial preparation phase; lazy work inside replay is included
in replay. The exporter discards unused derivations, so the larger generated
count is not the certificate's check cost. There is no per-phase exported
breakdown here. The 37 LRAT additions contain 228 unit hints and 17 conflicts;
they are not 37 individual unit propagations. For coloring completeness, 756
unused LRAT additions are skipped; 1,850 additions are actually replayed.

The two Kempe translations each take about 15 ms and independent checking about
1.7–1.9 ms. Coloring completeness translates in about 162 ms and checks in about
13 ms. The 14-position case peaks at 10,152 live theorems; its highest exported
theorem slot is 2,718. These are small-run timings including process overhead.
The compact report also records process RSS, hashes and the exact exporter logs.

Reproduce with `make check-four-color-symbolic-replay`, or build its prerequisites
and run `python3 prover/four-color/experiment/symbolic-replay.py --with-coloring`.
Without `--with-coloring`, the runner replays just the two Kempe cases. Use
`--conflicts cut` for the original table above; the default is `prime`. The report
is `build/four-color/symbolic-kernel-results.json`. All proof artifacts are
temporary and removed. Mismatched challenges and truncated certificates are
also checked to be rejected.

## Validation, reproduction, and next obligation

```
make check-four-color-symbolic
python3 prover/four-color/experiment/symbolic-survey.py
```

Requires the existing local CaDiCaL library/executable, not any new download.
The graph is rebuilt from the small pinned `data/cf110.config` program. Both
producers are C++. Python orchestrates runs and performs independent audits.

`symbolic-check.py` checks each concrete interior/switch witness and regenerates
the exact corresponding CNF. It independently replays CaDiCaL's final RUP LRAT
proof; no trust is placed in an UNSAT status alone. Tests additionally check exact
projection against the separate recurrence, the lex formula on all 24 palette
permutations of an actual coloring, exhaustive matching coverage, malformed
witnesses, and a grouping with an unsupported matching (including its UNSAT
inner formula with that matching fixed).

The survey keeps only `build/four-color/symbolic-results.json`. Temporary graph
files, CNF, LRAT and witnesses are deleted. The separate kernel replay runner
builds and checks `.umd` / `.ump` proofs before deleting those too.

**Remaining consumer obligation:** represent already-repairable boundary
families so later Kempe queries can target them, and certify all contraction
states without reverting to an explicit boundary-state enumeration. The two
local examples only target direct interior extensions. They do not complete
cf110's 13-round obstruction. The successful initial projection and local
coverage experiments justify pursuing this symbolic interface; they do not yet
establish its full-configuration cost.
