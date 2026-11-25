# Finite computation pilot

Status, 2026-11-19: **an untrusted C prototype with kernel-checked conditional
Boolean and arithmetic obligations**. This is not a proof of four-color,
configuration reducibility, or unavoidability in Micromath. In particular, the
kernel does not yet establish that the generated CNF describes the reference
configuration. That distinction matters when interpreting the measurements.

## Running it

```sh
make -j2 check-four-color-pilot
```

This runs four reference configurations, checks certificates, compares exact
boundary states with an independent reference recurrence, rejects malformed
witnesses, exports Boolean/LIA challenges and proofs, and calls `check-solution`
on each. No network access or proof-assistant installation is needed. The LIA
test uses the existing local CaDiCaL build. Temporary proofs and dumps are
deleted; `build/four-color/pilot-results.json` retains measurements and short logs.

To inspect one case manually:

```sh
make -j2 build/four-color/pilot build-axioms sat/build-challenge sat/prove-lrat check-solution
./build/four-color/pilot search prover/four-color/data/cf328.config \
    build/four-color/sample.cert
./build/four-color/pilot check prover/four-color/data/cf328.config \
    build/four-color/sample.cert build/four-color/sample
./build-axioms --fragment bool build/four-color/bool.umd
./sat/build-challenge build/four-color/bool.umd \
    build/four-color/sample.cnf build/four-color/sample.umd
./sat/prove-lrat build/four-color/sample.umd \
    build/four-color/sample.lrat build/four-color/sample.ump
./check-solution build/four-color/sample.umd build/four-color/sample.ump
```

The last line proves the **conditional finite exterior-state obstruction**
described below, not the original four-color challenge. Append `--selectors`
to the pilot command to reproduce the deliberately larger comparison encoding.

## Data structures and host checks

The implementation lives in [pilot/](pilot/); it links neither the kernel nor
the prover. Selected data, licensing, source links and content hashes are in
[data/NOTICE.md](data/NOTICE.md). The reference symmetry annotations are not used
to identify states. Rotations/reflections of a ring must not silently change
the meaning of a contract or state index.

**Pointed dart maps.** Three arrays encode edge, node and face permutations;
one integer selects the root. H/Y/rotation programs build the map right-to-left.
After each extension the checker verifies the permutation identity
`node(face(edge(d))) = d`, a fixed-point-free edge involution, connectivity and
Euler characteristic 2. The final ring is the node orbit beginning at
`node(node(root))`, matching `cfring`. Its faces must be distinct; other nodes
must have degree three. Contract references index the reference's kernel-edge
transversal. The current pilot accepts one to three contract edges and checks
off-ring placement and sparseness. Four-edge contracts require the reference's
additional triad condition and are explicitly rejected for now.

**Boundary states.** A ring state is a word of four colors, packed into two bits
per position. Adjacent positions must differ, including the last/first pair.
Renaming colors by order of first occurrence canonicalizes the full palette
permutation symmetry; ring positions remain fixed. A dense code-to-index table
gives constant-time state lookup. The bounded pilot supports rings up to ten.

**Extensions and contractions.** Colorings are constant on face cycles and
different across edges. The search fixes a boundary state and colors the
remaining faces, choosing the face with the fewest available colors. For the
contracted variant, exactly the marked edges require equal colors; union-find
merges those face classes, and all other edges still require different colors.
The verifier recomputes these two finite tables. Initial coloring witnesses
are not yet exported as Micromath proofs.

**Kempe components.** For each nonzero two-bit delta, the palette splits into
two complementary pairs `{c,c XOR delta}`. Consider *both* pairs together.
The potential exterior components induce a noncrossing partition of ring
positions: a block stays in one color pair, and adjacent positions in that
pair must be in the same block. No distinct blocks may interleave cyclically.
All such partitions are enumerated. They deliberately overapproximate possible
exteriors; no claim is made that every enumerated partition is realizable.

Flipping any selection of blocks by XOR delta preserves proper coloring.
Initially mark the states extending to the configuration as good. A state is
eliminated if, for one delta, **every** compatible partition has a block subset
whose flip gives an already-good state. This is iterated to a fixed point.
The certificate records the state, delta, and one mask/target for each partition.
Replay enumerates every partition but checks the supplied mask directly; it
does not repeat the search for a successful mask or delta. Every target must
be good *before* the current step. The full map and marked contract are stored
in the header and compared exactly, not just through a hash.

The criterion tested is that every contracted boundary state is good. For
`cf328`, the good set is strictly smaller than the whole boundary state set,
so this test genuinely uses the contraction criterion.

## What is represented in Micromath now

Introduce one Boolean atom `E_s` per canonical ring state: informally, that
state occurs on a hypothetical bad exterior. The conditional finite model is:

1. `!E_s` for states extending to the configuration.
2. For each verified elimination of `s`, collect the **distinct** selected
   target states `t1,...,tk` and add `!E_s || E_t1 || ... || E_tk`.
3. The disjunction of `E_s` over all contract states.

The second clause follows at the intended semantic level because the exterior
has some compatible component partition, and its chosen flip is another
realizable exterior coloring. **That generic soundness implication, the
enumeration, and the partition-cover check are still to be formalized.**

The CNF is refuted by one RUP addition: initial units, successive elimination
clauses, final contradiction. There is no SAT search and no external solver for
these configurations. We reuse `sat/build-challenge` and `sat/prove-lrat`:

* clauses and the CNF use the existing balanced Boolean expression trees;
* the LRAT engine reuses its proved Boolean schemas and cached unit facts;
* no separate `eq` reasoning or configuration-specific axioms are introduced;
* global UP selects the existing direct global-fact path; this example does
  not imply that each *whole clause* costs one kernel step;
* ordinary exporter slicing and slot reuse apply unchanged.

The alternative encoding introduces a selector for every possible partition,
with `E_s => OR(selectors)` and `selector => E_target`. It expresses the same
necessary condition before existentially forgetting selectors. Eliminating
them in the certificate design and deduplicating targets is far cheaper than
asking the prover to eliminate them repeatedly. The host certificate retains
all partition witnesses in either mode.

This is the measured choice for the **Boolean closure layer**, not yet a final
choice of reflective vs explicit proofs for all finite tables.

## Discharging sample

The first terminal hubcap of `present7.v` has ten degree-branch conditions and
five local charge bounds:

```
q2 <= 5        q4 <= -2       q5 <= 0
q1 + q3 <= 7                  q6 + q7 <= 0
```

The C checker intersects the selected degree intervals, rejects empty branches,
and verifies the hubcap's weighted coverage. A sector occurring once receives
weight two; sectors occurring twice receive weight one. Pair endpoints must
have equal multiplicity, singletons must occur once, and every final sector
coefficient must be two. The cover is checked under all fourteen rotations
and reflections. This is a test of **cover relabeling**, not a validation of a
reference `Similar to` step against discharge patterns.

Here `dboundK(7)=-10`, the weighted upper bound is 20, and positive integer total
charge would require `2*sum(q_i) >= 22`. The emitted QF_LIA statement consists
of the five bounds and that incompatible lower bound. A single linear-combination
witness feeds the existing integer/SAT prover; kernel checking starts from
finitary axioms. We do not assume new integer arithmetic facts.

**Pending:** deriving the five local bounds from discharge rules and the
degree branch, validating occurrence leaves, and covering the entire branch
tree. The degree conditions are not needed as assumptions of the exported
terminal arithmetic implication because its local charge bounds are explicit.

## Measurements

Optimized C (`-O2 -g -Wall -Wextra`), current default SAT backend. Counts include
fresh Boolean preparation; times are illustrative local wall times. The JSON
report records exact generation/check times, CPU time, RSS, slots, and logs.

| Case | Ring | Boundary states | Initially good | Newly eliminated | Contract states | Exported steps | Proof bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| cf001 | 6 | 31 | 16 | 15 | 15 | 1,773 | 15,974 |
| cf002 | 7 | 91 | 39 | 52 | 31 | 4,141 | 38,230 |
| cf006 | 9 | 820 | 266 | 554 | 215 | 41,647 | 390,762 |
| cf328 | 10 | 2,461 | 500 | 1,391 | 288 | 128,078 | 1,661,665 |

All have zero uncovered **contract** states. cf328 leaves 570 other states.
For cf328, host search takes about 164 ms, certificate checking about 58 ms,
Micromath proof generation about 65 ms, and independent checking about 6 ms.

| Case | Library preparation | Input clause proofs | Input import/global facts | RUP | Final closure | Total generated |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| cf001 | 3,742 | 551 | 268 | 733 | 6 | 5,300 |
| cf002 | 3,742 | 1,331 | 715 | 2,675 | 6 | 8,469 |
| cf006 | 3,742 | 10,808 | 5,674 | 38,075 | 6 | 58,305 |
| cf328 | 3,742 | 24,731 | 12,064 | 118,323 | 6 | 158,866 |

On cf006, explicit selectors take **451,543 exported / 606,298 generated**
steps and **6,008,621 bytes**, versus **41,647 / 58,305** and **390,762 bytes**
with target deduplication. Generation drops from about 287 ms to 21 ms.
Peak live theorem slots drop from 205,603 to 29,203; the highest exported slot
drops from 125,837 to 8,241. Those are different measurements: the former is
generation's live theorem count, the latter the certificate's maximum slot ID.

The hubcap implication takes **373,256 generated / 208,676 exported** steps,
**2,042,895 bytes**. This includes **362,514** library-preparation steps,
258 source-conversion steps, 10,396 LIA steps and 88 SAT steps. Thus only
10,742 generated steps are outside library preparation. The generic LIA path
is an independently checked baseline, not the intended per-leaf implementation
for thousands of hubcaps. A reusable weighted-cover lemma should remove that
repeated algebraic normalization cost.

## Next representation decisions

Keep the map construction program as the shared source of configuration terms.
Use finite functions/lists for permutations and indexed tables, with existing
list/function library laws; do not create a second graph/list foundation.
Internally use balanced projections for fixed-size Boolean color words and
balanced state-set expressions. Cache the generic permutation, coloring,
palette-renaming, block-flip and coverage lemmas once, and share intermediate
terms. A quotient-pattern cache for compatible partitions may help the C side;
this has not yet been benchmarked.

The next kernel interfaces need to cover:

1. H/Y/rotation preserve the required map invariants, and the indexed contract
   corresponds to the map's marked edges.
2. Concrete coloring witnesses establish initial state membership; contraction
   state enumeration is exhaustive (not merely a list of found examples).
3. A finite partition cover is exhaustive; each stored mask computes the
   asserted target state. Reuse a partition family across compatible boundary
   states instead of reproving each small table lookup from scratch.
4. A generic planar Kempe theorem turns these finite certificates into the
   elimination clauses. Prove palette canonicalization sound at this boundary.
5. A generic weighted-cover inequality handles terminal hubcaps; separate
   discharge-pattern fitting and branch coverage establish its premises.

The existing RUP certificates can then be the final Boolean assembly, or may
be replaced by direct applications of a finite-set closure lemma if that is
cheaper. We have measured only this assembly layer so far; multiplying its
cost by the whole catalog would not estimate the full four-color proof.

## Checks and remaining friction

The tests cover exact reference boundary sets, fresh certificate replay, wrong
map/root/contract, omitted partitions, invalid flip masks, truncated/trailing
data, out-of-range or repeated contract edges, incorrect hubcap bounds, empty
degree branches and invalid coverage. A deliberately invalid LRAT trace must
be rejected independently of the C certificate checker.

The existing SAT/LIA tools made the first kernel experiments straightforward;
the useful saving came from simplifying the finite certificate interface,
before kernel proof generation. The main unresolved work is semantic, not
tooling: formalizing finite tables and planar Kempe soundness, and validating
actual discharge-rule bounds. The incomplete RSST downloads are not a blocker
for this selected reference route. No further download is needed for the pilot.
