# Full-diagram SAT/theory experiment

The offline experiment checks the complete contraction obstruction for a
configuration, including multiple selected edges. The incremental prototype
still supports only a single selected edge. It does not fix the boundary coloring in advance. It does not
prove the graph-theoretic Kempe lemma or the four-color theorem in Micromath.
The earlier 12/14-active-position measurements in `SymbolicSAT.md` were local
obligations for two fixed colorings, not this complete check.

## Offline blocks: cf110 is easy for SAT once the theory results are supplied

`experiment/enumerated-diagram.py` separates theory discovery from SAT search.
It runs the existing complete bulk Kempe recurrence, enumerates the contraction
boundary states it certifies, and then calls CaDiCaL **once** on the complete
vertex-color CNF. The variables encode the 23 diagram vertices. The current
default is four one-hot variables per vertex (92 total). `--colors hybrid`
retains the earlier two bits plus four derived indicators per vertex (138 total).
There is no Boolean variable per boundary state or per hypothetical bad-family
membership.

The recurrence starts from the directly extendable boundary set and prunes
possible bad exterior states for 13 rounds, stopping when the contraction set
is disjoint from the survivors. Of the 14,664 canonical contraction states,
4,910 extend directly; the remaining 9,754 are removed by Kempe reasoning.
For cf110 each state has four palette representatives consistent with an
interior vertex preceding the boundary in the palette order. With `--blocks exact`, each
emitted clause has 14 negative color-indicator literals, forbidding that
boundary coloring. The default now minimizes these blocks, as described below.
There is no need to emit blocks for eliminated states outside the contraction
set: the full graph constraints and the final SAT refutation check coverage.

The initial trace-to-vertex conversion is independently compared with the
concrete interior-coloring seed witnesses. The pruning recurrence runs with
its descent audit, but **the recurrence itself is not independently certified
in Micromath**. Its clauses are inputs to the Boolean proof, just as theory
lemmas will eventually need mathematical proofs. This experiment isolates the
SAT cost rather than claiming to discharge those missing graph-theoretic facts.

Exact-block, hybrid-color cf110 baseline (2026-11-19):

| Phase | Result / cost |
|---|---:|
| Bulk Kempe computation, including descent audit | 2.791 s; 13 rounds |
| Independent initial representation check | 0.169 s |
| CNF encoding | 0.554 s; 3,980,795 bytes |
| Direct-extension / Kempe blocks | 19,640 / 39,016 |
| Total CNF | 138 variables; 59,170 clauses |
| CaDiCaL, one final UNSAT solve with LRAT | 1.638 s |
| Raw LRAT / independent RUP check | 108,080 additions; 12,232,106 bytes; 1.553 s |
| Micromath generation | 5.964 s; 9,351,709 generated calls |
| Exported Boolean certificate | 8,027,569 steps; 113,273,681 bytes |
| Independent Micromath check | 0.495 s |

The SAT exporter uses 49,895 LRAT additions after dependency pruning and skips
58,185. Its calls break down into 3,742 library preparation, 1,116,868 problem
setup, 8,231,093 RUP, and 6 outside calls. Peak live theorem count is 1,234,604;
highest exported slot is 973,015. These counts do not include a future proof of
the Kempe computation. Generated tables and certificates are removed after
checking; only the compact report is kept.

```
make check-four-color-enumerated
python3 prover/four-color/experiment/enumerated-diagram.py --blocks exact --colors hybrid --kernel \
  --output build/four-color/enumerated-cf110.json
```

Thus the still-incomplete incremental experiment below is a theory-discovery
problem, not evidence that SAT cannot handle the full cf110 diagram. The next
incremental design should approach this baseline without repeatedly discovering
large numbers of auxiliary repair families or rebuilding their symbolic proofs.

## Minimizing enumerated blocks, including multi-switch repairs

The default `--blocks minimized` generalizes the known repaired colorings using
`experiment/boundary-blocks.py`. Let B be the full surviving boundary set after
Kempe pruning. A partial color assignment can be blocked whenever no member of
B extends it. Every *proper* completion is then already excluded by the pruning
proof, although different completions may require different switch sequences.
It is unnecessary to find one common sequence or a common geometric path.

The validity test uses **all palette images of all survivors**, not just states
extending to the contraction, nor just representatives satisfying the main SAT
symmetry constraints. For cf110 there are 35,424 such survivors. Restricting B
to contraction states would be circular here: that intersection is already
empty, so it would incorrectly justify deleting every literal using the very
coverage result the final SAT problem is supposed to establish.

For each as-yet-uncovered target coloring, greedily remove vertex-color
conditions in boundary order. A position/color bitmap indexes the survivors;
intersecting the remaining conditions tests whether any survivor matches.
Failed deletions remain failures as other conditions are removed, so one pass
produces an inclusion-minimal block relative to B. A second bitmap index marks
all target colorings covered by that block, avoiding a new block for each
coloring. This is neither a shortest-block guarantee nor a minimum-cardinality
cover. The generalized clauses combine direct-extension and Kempe results,
so the report counts them together rather than assigning misleading origins.

A separate host audit verifies each block excludes no survivor, that each
retained condition is necessary, and that all 58,656 target colorings are
covered. It now uses independently constructed bitmaps and violation counts;
the earlier explicit-set audit remains a regression oracle. See
[Catalog.md](Catalog.md) for the measured improvement.
Regression tests also reject an unsafe literal deletion and a source that is
a palette image of a survivor, and exercise the empty-survivor case.
The Kempe recurrence itself remains outside the Micromath certificate; this
finite generalization audit does not replace its eventual mathematical proof.

The resulting cf110 blocks have the following widths:

| Literals | Blocks |
|---:|---:|
| 2 | 4 |
| 3 | 24 |
| 4 | 160 |
| 5 | 487 |
| 6 | 131 |
| 7 | 7 |

For example, one block forbids `color(v16)=0 && color(v18)=0` in a hypothetical
bad exterior; analogous blocks exist for colors 1, 2, 3. These are boundary-only
reasons. A geometric single-switch reason could instead mention interior
vertices; this minimizer does not search for those geometric witnesses.

Repeated cf110 comparison with hybrid colors and the same solver options:

| Measurement | Exact blocks | Minimized blocks |
|---|---:|---:|
| Theory blocks | 58,656 | 813 |
| Total CNF clauses | 59,170 | 1,327 |
| CNF bytes | 3,980,795 | 27,368 |
| CaDiCaL refutation | 1.168 s | 0.0034 s |
| Raw LRAT additions | 108,080 | 431 |
| Generated kernel calls | 9,351,709 | 156,235 |
| Exported kernel steps | 8,027,569 | 115,091 |
| Certificate bytes | 113,273,681 | 1,106,643 |
| Micromath generation | 5.214 s | 0.052 s |
| Peak live theorems | 1,234,604 | 27,555 |
| Highest exported slot | 973,015 | 10,437 |

Minimization adds 0.294 s, plus 1.392 s for its explicit-set audit. The shared
bulk computation takes about 2.57 s. The shortened LRAT and Micromath proofs
both pass independent checking (Micromath: about 0.005 s). The repeated exact
baseline retains the original proof hash. The kernel counts cover the Boolean
layer, not a formal proof of the bulk computation or its generalization.
Reports: `build/four-color/{exact-repeat,minimized}-cf110.json`.

```
make check-four-color-enumerated
python3 prover/four-color/experiment/enumerated-diagram.py --blocks minimized --colors hybrid --kernel \
  --output build/four-color/minimized-cf110.json
```

## One-hot vertex colors

The offline experiment defaults to `--colors onehot`. Each vertex v has four
variables `v_is_0, v_is_1, v_is_2, v_is_3` and seven clauses:

- one four-literal clause requiring at least one color;
- six binary clauses forbidding every pair of simultaneous colors.

Each ordinary edge `(u,v)` has four binary clauses
`!u_is_c || !v_is_c`. Selected contraction edges are omitted from the inequality constraints; each
instead equates its endpoints' color indicators. All selected edges are handled,
and different contracted components need not have the same color. There are
no explicit color assignments. Palette symmetry is enforced solely by the lex
clauses described below. The minimized Kempe blocks use the color predicates.

`--colors hybrid` preserves the earlier encoding: two bits per vertex, four
indicators equivalent to the corresponding bit patterns, and edge inequalities
over the bits. Its CNF and proof hashes were unchanged by the initial one-hot refactor.
The subsequent lex-only migration intentionally changes both encodings.
The incremental `full-diagram.cpp` experiment still uses that hybrid encoding;
this comparison changes only the offline experiment's final diagram CNF.

Before the subsequent lex-only migration, for the same 813 minimized cf110 blocks:

| Measurement | Hybrid | One-hot |
|---|---:|---:|
| SAT variables | 138 | 92 |
| Base clauses / total clauses | 514 / 1,327 | 395 / 1,208 |
| Raw LRAT additions | 431 | 198 |
| Generated kernel calls | 156,235 | 106,099 |
| Exported kernel steps | 115,091 | 79,613 |
| Certificate bytes | 1,106,643 | 761,099 |
| Micromath generation | 0.052 s | 0.036 s |
| Peak live theorems | 27,555 | 19,939 |
| Highest exported slot | 10,437 | 8,429 |

Both SAT times are only a few milliseconds (0.0034 s / 0.0024 s in these runs);
certificate counts give the more useful comparison. Both LRAT and Micromath
certificates independently check. Regression tests exhaust all one-hot bit
assignments of a contracted triangle, including invalid zero/multiple-color
assignments, and check both encodings with exact/minimized blocks on cf001 and
cf006. Report: `build/four-color/onehot-cf110.json`.

```
python3 prover/four-color/experiment/enumerated-diagram.py --colors onehot --kernel \
  --output build/four-color/onehot-cf110.json
```

## Lex-only symmetry and multiple contraction edges

The offline catalog pipeline uses the vertex order
`v0, boundary in ring order, remaining interior vertices in index order`, with
any duplicates removed. It expresses first appearances of colors in order
0, 1, 2, 3: for each vertex and c=1,2,3, color c requires an earlier vertex
of color c-1. In particular the first vertex becomes color 0 as a consequence
of the clauses and the exactly-one constraint. No separate assignment to a
vertex or a contraction edge is inserted.

For each selected contraction edge `(u,v)`, the one-hot encoding includes
`u_is_c <-> v_is_c` for every color. Other graph edges retain inequalities.
This does not identify the colors of different contracted components. All
633 catalog diagrams have v0 in the interior; in 186 it is not an endpoint of
the first selected edge. Tests include a diagram whose first contracted edge
necessarily gets color 1, with a second component allowed color 0 or 2.

The minimized offline blocks are valid against **all** palette images of the
full surviving boundary set. They assume no specific color at any contracted
edge. Contraction information selects which repaired states need coverage; it
does not enter the literal-deletion validity check. This remains true with
multiple selected edges. The new cf110 proof contains 79,801 exported steps /
762,800 bytes (previous explicit first-edge assignment: 79,613 / 761,099).

The older incremental component callback is different: it assumes its single
red edge has color 0. It is not called by the catalog pipeline. To generalize
that callback, a bichromatic reason for colors k,l must retain the condition
that the source endpoint has color k (unless entailed), and account for possible
exterior reconnection. With multiple selected edges, repairing just one is not
yet a certificate that all defects are repaired: a local step must preserve a
suitable multi-edge progress invariant or reach an already certified target.
The offline boundary-pruning certificate handles the whole configuration.

For example, if a separator S encloses endpoint u away from the other endpoint
and the boundary, a single-edge component conflict for colors k,l has shape
`!u_is_k || OR(s_is_k || s_is_l for s in S)`. Dropping `!u_is_k` would be
unsound when u's color is not otherwise forced. Additional selected edges need
the progress conditions just described; this single-edge formula alone does
not justify a multiple-edge repair. The offline minimized clauses instead
exclude boundary patterns against the full surviving set and do not use this
source-color-dependent component inference.

The bounded all-configuration measurement is documented in
[Catalog.md](Catalog.md). Its fresh reports are separate from the earlier
explicit-assignment measurements, so costs of the two conventions are not mixed.

## Earlier incremental main SAT problem

There are two color bits for every vertex of the triangulated diagram. All edges
except the prescribed contracted edge have unequal endpoints; the contracted
edge has equal endpoints. Both red endpoints are fixed to color 0. First occurrences of the remaining
colors are ordered 1, 2, 3 on the boundary, in ring order. There is currently no
interior tie-break. For cf110, that ring is
`8,12,11,14,13,17,15,16,19,18,21,20,22,10`. These are palette-symmetry constraints,
not a fixed SAT branching order. This preserves the permitted palette
symmetry; it does not also require the first boundary vertex to be color 0. The main query asks for such a coloring whose boundary
has not yet been excluded by any certified theory lemma.

Initially, a theory lemma says that a whole family of boundary colorings extends
to the original, uncontracted diagram. A concrete fixed coloring of the interior
justifies the family: at each boundary vertex, forbid its interior neighbors'
colors. Boundary edges must still be properly colored. The seed producer finds
these families with graph-color SAT, without an input list of boundary states.
Its completeness is unnecessary for soundness; every family must be sound.

Later theory lemmas exclude further families by Kempe reasoning. Calling them
"repair families" means they cannot occur in a hypothetical Kempe-closed bad
exterior. It does **not** mean every coloring in them directly extends to the
original interior.

## Partial assignments first, complete colorings second

The default `--separation eager` connects a theory callback to CaDiCaL's CDCL
loop. It maintains the observed color assignments with a backtrackable trail.
For each color pair `(0,c)` and each red endpoint, unassigned vertices remain
potentially in that component. A conflict is justified only if the possible
component cannot reach either the other endpoint or **any boundary vertex**.
This last requirement prevents an unknown exterior from reconnecting the two.

The reason is a vertex separator whose vertices are known to have neither
color 0 nor c. The theory clause says that at least one separator vertex must
have color 0 or c in a hypothetical unrepairable coloring. Otherwise the actual
bichromatic component is confined to the interior and can be swapped to repair
the red edge, leaving the entire exterior unchanged.

Only after such a conflict is found does the checker try deleting separator
vertices. Each deletion is verified by graph reachability with the deleted
vertex completely unrestricted. This is inclusion minimization for this
certificate, not a claim of globally smallest reasons. On a graph this small,
recomputing reachability is cheap; no expensive rollback-connectivity machinery
is necessary. The assignment trail itself is rolled back correctly.

A complete coloring that survives these checks reaches the multi-step fallback.
Its boundary is normalized internally by a global XOR translation. The fallback
uses already justified repair results, so it can establish more than an immediate
endpoint swap. Boundary exclusions are translated back to the applicable boundary offset
when a coloring solver first encounters a model inside that family. Whole vertices, rather than individual
color bits, are tried first for dropping the fallback's source restrictions;
these attempts occur only after a repair has been proved and are bounded to 64
SAT conflicts each. `--no-minimize-nodes` disables both minimizers.

For controlled comparisons, `--separation lazy` runs the separation test only
at complete SAT models, and `--separation off` disables it. All three modes retain
the same complete-coloring fallback and use the same graph-color encoding.
The early test is deliberately sufficient, not a complete characterization of
all separations involving a specified exterior. The fallback still handles
unknown exterior connection patterns.

## The matching SAT queries

The four vertex colors form the two-bit XOR group. Adjacent boundary differences
are the three nonzero edge colors. For an invariant edge color `delta`, the other
positions are active. Exterior connections are represented by a noncrossing
perfect matching on those positions.

Matching discovery fixes the source coloring and uses a small SAT formula for
just its active matching positions (at most 49 chord variables at ring 14).
Problems are pooled by active-position mask; query-local cuts are guarded and
retired, and a pool entry is rebuilt after 32 uses. Failed attempts do not grow
a global source/matching clause database.

Only a successful matching check is generalized. Its assumption core selects
switch witnesses, then a fresh symbolic formula contains:

- source boundary colors and derived inactive-position indicators;
- one Boolean per potential chord;
- one incident chord per active position, none per inactive position;
- clauses forbidding crossings;
- the selected conditional switch conflicts.

It proves the full source coloring impossible, then attempts to drop source
restrictions. The exported record scopes these witnesses to that derivation.
The independent auditor checks the corresponding symbolic query; it does not
trust the specialized matching search or the source minimizer.

A switch flips the
edge colors at both endpoints of any selected chords. For a fixed switch mask,
target vertex colors are source colors XOR known offsets. Consequently a target
family pulls back to a source family without enumerating its members.

If the target belongs to an earlier certified family, the theory conflict is:

```
source is outside the pulled-back target family
OR some flipped position is inactive
OR some selected chord crosses between flipped and unflipped positions.
```

A matching respecting that switch falsifies the clause, so is excluded. If the
matching SAT query becomes UNSAT under source restrictions, those restrictions
define a new certified family. Palette images are added as well. Dependencies
only refer to earlier families; there is no circular assumption of repairability.

This handles the necessary quantifiers: **every exterior matching must admit
some successful switch**. A single existential SAT query for both a matching
and a switch would not establish that fact.

## Finding switches and auxiliary families

The theory solver maintains the union of certified families as a reduced
four-way decision DAG over boundary vertex colors. It builds this DAG by
symbolic union of color domains, not by enumerating boundary assignments.

For a proposed matching, each target vertex color depends on a linear equation
over at most seven chord-flip bits. The theory solver traverses the DAG while
maintaining these small equations by elimination over GF(2). A successful result
is checked by finding an actual earlier family containing the target. Failed
searches are only heuristic deferrals; they never justify a learned family.

Coloring solvers consult the shared certified-family DAG on each model. If a
model lies in a known family, only that family, at the model's color offset, is
added as a blocking clause. The final CNF records precisely the materialized
clauses, which the independent auditor reconstructs. This avoids eagerly
copying every family and all its palette translations into every solver.

The main search first visits contraction candidates, then auxiliary boundary
candidates when needed. A temporarily unsupported coloring is excluded only
from that search pass. A bounded cache remembers the matching that blocked each failed query. Before
reusing that witness, the theory solver checks it against the current certified
set; it never treats a stale failure as evidence of impossibility. By default it is revisited at pass boundaries. `--retry-repairs N` optionally
revisits the main target after N new repair results. Such pass-local deferrals
use fresh assumption guards, so restarting a pass keeps the SAT solver and its
globally valid learned clauses. The default is 0: on the complete cf006 trial,
N=128 saved a little generation time but enlarged the final certificate.
New outer passes also retry deferred auxiliary colorings. This
is not a fixed list of boundary cases: SAT supplies the candidates, family
conflicts exclude many assignments, and certified repair results are shared
across candidates. Nevertheless, it can still revisit many candidates and is not yet
an optimal symbolic fixed-point algorithm.

Obsolete decision-DAG nodes are collected with a threshold proportional to the
live DAG. Repeatedly collecting a live DAG larger than a fixed threshold caused
a severe prototype slowdown. Optional node-wise core shrinking is bounded to 64 SAT
conflicts per attempt; a timeout retains the existing valid core.

## Checking and accounting

`full-check.py` reconstructs the graph constraints, palette operations, matching
constraints and every theory conflict from the recorded family and switch data.
It verifies the dependency order. It also reconstructs every early separator,
checks that it blocks both the other endpoint and the boundary, and verifies
that exactly its color-exclusion clause appears in the final CNF. `incremental-rup.cpp` solves the reconstructed
matching queries and records an incremental proof; a separate Python RUP checker
checks every derivation and each UNSAT-assumption conclusion.

The final contraction CNF receives an ordinary LRAT refutation. With `--kernel`,
that last Boolean refutation is translated using the existing SAT prover and
independently checked from fresh Boolean axioms. This kernel certificate takes
the theory conflicts as input clauses. It does **not** yet discharge their
mathematical graph/Kempe interpretation.

Report these costs separately:

1. seed-family construction;
2. candidate generation, matching SAT, core shrinking, and theory search;
3. incremental RUP proofs of all newly certified families;
4. final main SAT refutation and, optionally, its Micromath replay.

The intermediate RUP audit reuses learned clauses between queries. It does not
include failed heuristic queries or core-minimization attempts, which are work
of proof search rather than necessary certificate steps. Its original clauses
include the reconstructed theory conflicts; their count must not be hidden
behind the RUP count.

```
make build/four-color/full-diagram build/four-color/incremental-rup \
     build/four-color/color-cubes
python3 prover/four-color/experiment/full-survey.py --configuration cf110 --seconds 300
```

For `--kernel`, also build `build-axioms`, `sat/build-challenge`, `sat/prove-lrat`,
`check-solution`, and `proof-slots`. The runner keeps a compact JSON report and
removes temporary diagrams, CNFs and proof traces. `COMPLETE` means the full
contraction query was refuted; `UNKNOWN` and `STALLED` are incomplete experiments.
No bulk coloring table is an input. Currently only single-edge contractions and
boundary rings without chords are supported; other inputs are rejected.

## Incremental enumeration tuning

The candidate solvers support `--enumeration default|ilb|tuned` (default: `tuned`):

- `default`: CaDiCaL's normal options (the local 3.0.1 has `ilb=0`).
- `ilb`: `ilb=2`, retaining the incremental search trail when adding clauses.
- `tuned`: `ilb=2`, with `sweep`, `congruence`, `backbone`, `condition`,
  `elim`, `vivify`, `probe`, `subsume`, `transred`, and `walk` disabled.

These profiles affect only candidate coloring solvers, not matching queries,
the independent incremental audit, or the final proof-producing SAT invocation.
They follow the [just_count investigation](https://github.com/MikolasJanota/just_count/blob/main/docs/investigation.md).
The mechanism is avoiding repeated root backtracking between closely related
queries; long or nearly assignment-sized blocking clauses make the comparison
particularly relevant. It does not eliminate the mathematical matching checks.

Same implementation, cf110, 60-second production budgets:

| Candidate profile | Candidate solves | Candidate SAT seconds | Repair derivations | Matching SAT seconds |
|---|---:|---:|---:|---:|
| Default | 39,543 | 39.302 | 5,294 | 2.181 |
| ILB | 67,196 | 11.572 | 10,010 | 3.687 |
| Tuned | 75,213 | 2.695 | 10,796 | 4.240 |

All three stopped UNKNOWN. Their repair results independently audit; more
repairs in a prefix are not a complete-proof speedup. Options change model
order, so these are budget comparisons rather than identical search traces.
Reports: `lazy-families-cf110.json`, `ilb-cf110.json`, `tuned-cf110.json` under
`build/four-color`.

After removing enumeration overhead, linear scans for the family supporting a
switch became expensive. A shared index intersects color-membership bitsets in
64-family blocks, with a bounded positive-result cache. It returns the same
*earliest* supporting family as the old scan; later additions cannot invalidate
that result. `witness_seconds` overlaps the switch-processing timer for matching
queries; it is not an additional disjoint phase. The cf006 tuned comparison retained identical final CNF, challenge
and proof hashes, while switch processing fell from 0.0121 to 0.0054 seconds.
The proof contains 184,958 exported steps / 1,825,916 bytes. These are the final
Boolean layer only; this candidate strategy has not preserved the smaller final
certificate of the earlier eager-family run below. Speed of finding theory
results and size of the final standalone SAT refutation are distinct objectives.

The auditor also reports a histogram of restricted source vertices for repair
families, excluding the first boundary vertex (the color-normalization anchor),
and the count of repairs whose source is a single complete boundary coloring.
This distinguishes wide-support conflicts from exact model-blocking clauses.

## Earlier hybrid measurements (2026-11-19)

Complete cf006 trials, same diagram and fresh Boolean base. Times are the
full-diagram production phase; seed building, independent audits and Micromath
export are separate. RUP below counts the additions actually replayed after
unused-clause pruning in the **final SAT refutation**.

| Mode | Production seconds | Early conflicts | Used final RUP additions | Exported kernel steps | Certificate bytes |
|---|---:|---:|---:|---:|---:|
| Separation off | 0.713 | 0 | 296 | 107,532 | 1,467,778 |
| Complete-model separation only | 0.639 | 0 | 376 | 132,324 | 1,811,295 |
| Partial separation + node minimization (default) | 0.735 | 3 | 72 | 27,368 | 367,409 |
| Partial separation, no node minimization | 0.455 | 2 | 451 | 205,801 | 2,828,276 |
| Partial separation, retry targets every 128 repairs | 0.667 | 5 | 259 | 104,199 | 1,420,915 |

All fired separation conflicts in these runs occurred on partial assignments.
That implementation saved certificate steps rather than generation time. The
three separators already had inclusion-minimal cuts (16 vertices total before
and after minimization); fallback source-node minimization is also included in
the on/off minimization comparison. The forced regression independently tests
a separator with a redundant vertex and confirms its deletion.

The default cf006 run also derives 530 intermediate repair results, audited with
20,882 incremental RUP additions. The final raw LRAT has 14,518 additions, of
which only 72 are needed by the exported final refutation. Do not add the final
kernel count to the intermediate RUP count: these are different units and
separate proof layers. The graph/Kempe interpretation remains outside the kernel
certificate. A future combined proof can additionally prune unused theory
results; this experiment currently audits every generated result.

A full cf110 trial with `--retry-repairs 128` reached its 180-second limit:
4,615 repaired regions, 16 partial separation conflicts, and 221,833 independently
checked intermediate RUP additions. It remains **UNKNOWN**, not a completed
refutation. Of production time, matching SAT used 78.6 seconds, post-success
source-node minimization 32.9 seconds, switch witness search 5.34 seconds, and
partial separation 2.54 seconds. The remainder includes candidate SAT and
bookkeeping. Its 116 separator vertices were already inclusion-minimal. More
regions in a timed prefix do not establish a speedup for the complete problem.

Reports: `build/four-color/{off,lazy,early,no-min,retry}-cf006.json` and
`build/four-color/hybrid-cf110.json`. The latter used interval 128; current default
interval 0 was selected for its smaller completed cf006 certificate. The earlier
preliminary 26,345-step measurement preceded the blocking-component cache;
27,368 was the default result before the local matching and lazy-family changes.
