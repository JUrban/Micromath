# Lazy SAT experiment on cf110

This is the earlier **state-variable** encoding. See [SymbolicSAT.md](SymbolicSAT.md)
for the subsequent vertex-color encoding that actually avoids state enumeration.
The negative results below apply only to this earlier encoding.

This is an **untrusted finite computational experiment**, not a Micromath proof
of reducibility or four-color. It adds no axioms. The implementation links the
local CaDiCaL library, and uses the same boundary trace semantics as
[the shared-set experiment](Sharing.md).

## Interface and mathematical obligation

There is a Boolean variable `bad[s]` for each canonical valid boundary trace.
The initial clauses exclude every interior-extendable trace. One positive clause
requires at least one contraction-extendable trace to be bad. All traces are
canonicalized by their first-occurring edge colors, so a bad family is implicitly
closed under palette permutation.

For each SAT candidate family, examine its members and the three choices of
invariant edge color. The positions with another edge color are paired by every
possible noncrossing perfect matching; their original endpoint colors determine
the chromogram's same/opposite labels. Flipping a chord XORs both endpoint colors
with the invariant color. All subsets of chords may be flipped independently.

If a matching has all switching outcomes in the candidate family, it supports
that state and color choice. Cache the matching, but recheck its outcomes under
the next candidate: membership is not stable merely because the pattern is.

If **every** matching has an outcome outside the candidate family, record one
such target per matching and add the semantic clause

```
!bad[source] || bad[target_1] || ... || bad[target_k]
```

Duplicate targets are removed from the clause. The witness file retains one
target for each matching so coverage can be checked. Each clause is valid for
any palette-invariant Kempe-closed family; its validity does not depend on the
particular model that suggested it. Thus it is not merely an arbitrary blocking
clause excluding the current SAT assignment.

The model is copied before adding clauses; CaDiCaL's model-query API is invalid
after a formula mutation. Solver variables are activated on demand and frozen
for subsequent incremental additions. A dense model completes unused variables
as true; a sparse model completes them as false. Both are valid completions of
the current propositional formula. Constraints on both are checked identically.
No partially checked candidate is reported as SAT when a work limit expires.

## What SAT contributes

The generated system is **dual-Horn**: every clause has at most one negative
literal. Starting from the initial negative units, a clause whose positive
literals are all false forces its source false. If this reaches all contraction
states, the positive contraction clause contradicts it. Otherwise, setting all
remaining states true satisfies the current CNF. No propositional backtracking
is necessary to decide the completed CNF.

Consequently, ordinary SAT conflict learning is not addressing the expensive
part: establishing each clause's universal coverage over the matching patterns.
Sparse candidates can reduce work in one query, but can require many different
clauses about the same source state. The experiment measures this effect rather
than treating fewer switching attempts as automatically a smaller proof.

The `--prefer-fixed` comparison scans further to prefer targets already false
at the solver's root level. It can strengthen the chosen clause relative to the
current formula, at the cost of more switching attempts. No additional semantic
assumptions are introduced by this heuristic.

## cf110 measurements (2026-11-19)

Optimized C++ build, the same initial/contract tables, and explicit semantic
witness/CNF output in all modes. Dense runs allow up to 200,000 cuts per model;
sparse runs allow 256. These are algorithm comparisons, not a controlled study
of just one SAT option. The time-limited counts are partial results.

| Mode | Result | Time | Semantic clauses | Matching witnesses |
| --- | --- | ---: | ---: | ---: |
| Dense | UNSAT | 2.09 s | 179,380 | 9,721,632 |
| Sparse | timeout / UNKNOWN | 45.00 s | 497,837 | 27,553,877 |
| Sparse, prefer root-false targets | timeout / UNKNOWN | 45.00 s | 424,837 | 20,363,653 |

The dense run takes 14 solver calls (13 pruning iterations followed by UNSAT),
0.0040 s inside the solver, and 2.01 s in the Kempe oracle, including witness
and clause output. It performs 187,045,277 switching lookups and 24,899,288
matching checks; 2,647,096 supporting matchings are successfully reused.
Peak process RSS is about 77 MiB. Sparse modes spend 34.9–36.4 s in SAT and
reach about 234 MiB peak RSS; the 45-second limit is enforced cooperatively.

The dense artifacts contain 197,816 clauses including initial units and the
contraction clause. The raw CNF body is 14,437,579 bytes; the witness file is
63,558,700 bytes. Independent propagation confirms UNSAT. Tracing its chosen
reasons backward retains 86,619 semantic clauses, 5,098,183 matching witnesses
and 32,890,097 witness bytes. This slice is not claimed to be optimal.

Full witness replay takes 0.89 s and reproduces the CNF byte-for-byte. The
separate dual-Horn audit checks the propositional contradiction without calling
CaDiCaL. Neither check establishes the generic graph/Kempe theorems in Micromath.
There are **no generated/exported kernel-step counts** for this prototype, and
these raw files are not Micromath certificates.

For comparison, the shared-set method uses 6,807,226 distinct recursive operation
instances on cf110. An operation instance and a matching witness are different
proof obligations; their counts cannot be compared as if both were kernel
steps. The SAT experiment has **not demonstrated a proof-size saving**. Its
successful dense mode essentially recovers the monotone pruning computation,
while sparse conflict search duplicates substantial coverage work. Keep the
shared-set backend as the development direction. Partial-pattern coverage and
shared witness families remain possible targets; ordinary conflict learning on
`bad[state]` variables did not solve that problem here.

## Validation and resource limits

`lazy-sat.cpp --check FILE` replays the full coverage witness. It checks target
reachability by palette permutations and chord constraints, rather than repeating
the Gray-code switch search. It regenerates the exact CNF body. This shares the
pattern enumerator with the generator, so it is not a fully independent semantic
verifier.

The tests independently enumerate all pairings, reject crossings, and enumerate
switch outcomes on the small fixtures. They also check a surviving closed family,
malformed witnesses, all three search modes, and byte identity of regenerated
CNF bodies. `lazy-sat-audit.py` independently propagates the dual-Horn clauses
and slices their dependencies back from the contradiction. For the large example,
the complete coverage witness is replayed and the entire CNF is independently
audited. The general graph-theoretic meaning of these constraints still needs
its Micromath proof, as it did before this experiment.

The input initial/contraction tables come from `bulk --initial --dump`. They
are not supplied by SAT. Their construction cost must be counted separately.
The cf110 table preparation uses 10,025 distinct shared-set operations.

```
make check-four-color-lazy-sat
python3 prover/four-color/experiment/lazy-sat-survey.py \
  build/four-color/reference/configurations.v
```

The optional target requires the existing `sat/cadical/build/libcadical.a`;
it never downloads or modifies CaDiCaL. The survey defaults to cf110 and a
45-second budget per mode. It retains only
`build/four-color/lazy-sat-results.json`; temporary tables, CNF and witnesses
are deleted. The witness format is diagnostic experimental data, not `.ump`.
