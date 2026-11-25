# One checked cf219 computation

This page records the first integrated baseline. The current default uses
[direct counterexample filters and broad initial clauses](InputCosts.md):
3,419,294 exported steps / 51,526,285 bytes, including input preparation.

The experimental exporter now joins interior witnesses, Kempe closure and SAT
replay in **one kernel state and one proof recording**. Both the main checker
and the independent C checker accept the resulting certificate. No concrete
seed, target-goodness fact or SAT exclusion is admitted.

This still uses explicitly admitted generic mathematical interfaces. It is a
measurement of the complete computational pipeline under those interfaces,
not a reducibility theorem from the ordinary Micromath axioms. The mathematical
contracts are in [DiagramAssembly.md](DiagramAssembly.md).

## Meaning of the conclusion

There is one semantic predicate, `good(boundary)`: this boundary is excluded
from the specified minimal-counterexample situation (through extension or
Kempe repair). `targetDag` is an optional Boolean representation of a set of
boundary words, not a second semantic predicate.

The experimental challenge is

```
not (counterexampleOccurrence && normalizedProperContractedColoring).
```

`normalizedProperContractedColoring` is the conjunction of the reconstructed
four-color, edge, contraction and first-occurrence lex clauses for the given
diagram. The final SAT contradiction thus excludes their coexistence with the
counterexample occurrence. Connecting this to the ordinary mathematical
definition of a minimal counterexample is still a theory obligation: occurrence
and contraction admissibility, existence of a coloring of the smaller graph,
and losslessness of palette normalization are not proved here.

Each vertex uses two Boolean inputs; its four color atoms are the four signed
bit conjunctions. Inputs are closed applications of fresh opaque functions to
`true,false`, with constancy derived by kernel substitution. Constancy is not
an additional assumption. This is a Boolean encoding; its connection to the
ordinary finite-object color type remains part of the mathematical interface.

## What the certificate checks

1. The input contains 32 representative interior colorings. Expanding palettes
   gives 768 candidates; only 170 are needed for this witness. Boolean proofs
   check their interior edges. Compatibility masks are computed from the graph,
   and generic compatibility transitions are instantiated to prove the 15,030
   seed boundaries actually used by the derivation. A fixed-graph extension
   schema has the explicit interior-check and compatibility premises.
2. The existing shared block/count/flip engine derives 43,666 further boundaries,
   including all 11,794 targets. The seed facts are now conclusions from step 1,
   rather than the seed hypothesis used by the older standalone experiment.
3. For each needed target palette image, a mismatch transducer evaluates to
   exactly the SAT exclusion clause. A generic observation law connects proved
   goodness to exclusion under the common counterexample assumption. The kernel
   derives `bad = bad && clause`; the clause is never mislabeled globally true.
4. Graph and lex clauses are extracted from the same `bad` assumption. The SAT
   planner skips unused inputs; the existing LRAT replayer derives `false = bad`.
   Boolean negation then proves the challenge.

The exporter reconstructs the SAT clause sequence itself and checks the
observation result against its exact clause node. Host enumeration proposes
witnesses and LRAT; it does not discharge these equalities. Generic admissions
are completed before proof recording starts, and the recorder forbids further
admission during export.

The supported boundary is a simple ring with no chords. The importer rejects
boundary chords rather than applying an extension schema that lacks their
constraints. The fixed-graph schema still needs a mathematical proof accounting
for the graph/mask construction. Generic trace/list transitions, Kempe matching
cover soundness, and palette observation laws also remain admitted. The final
prefix has **70,469 assumed equations**, inventoried in the run's compressed
`assumptions.txt.gz`; this count is not a count of ordinary mathematical axioms.

## Measured cf219 result

One shared-cost witness-selection pass; edge traces; four-label blocks;
65,536-entry flip/count caches. All costs include the necessary experimental
recipe preparation. Assumed semantic equations are in the snapshot, not counted
as generated proof calls.

| Generated work | Kernel calls |
|---|---:|
| Seed checking, compatibility and seed copies | 539,047 |
| Kempe counts | 113,147 |
| Kempe flips, including block preparation | 1,260,249 |
| Predecessor transport | 212,850 |
| Combining flip premises | 212,850 |
| Closing Kempe consequences | 261,996 |
| Semantic boundary observations / SAT exclusions | 1,709,075 |
| Extracting initial SAT premises | 6,969 |
| SAT replay | 9,044,766 |
| Other shared SAT preparation / final assembly | 2,797 |
| **Total** | **13,363,746** |

Interior Boolean edge checks account for 19,264 calls **within** the seed total.
Compatibility performs 84,844 shared evaluations; observation performs 70,912.
SAT has 47,596 input clauses and 40,129 RUP additions. These are whole-clause RUP
derivations, not individual unit eliminations.

| Output mode | Exported steps | Certificate bytes | Exporter wall time | Peak RSS |
|---|---:|---:|---:|---:|
| Dependency-pruned | **8,233,003** | **116,950,104** | **7.25 s** | 1,471,300 KiB |
| Raw streaming | 13,363,746 | 187,074,910 | 2.92 s | 337,296 KiB |

The pruned snapshot is 17,470,588 bytes, and the run uses 1,378,649 theorem slots.
Each checker takes about 0.36 s on the pruned certificate. CaDiCaL takes about
0.13 s and emits 4,658,821 bytes of LRAT. Witness selection was a separate
18.3-second host computation. Per-stage generated calls do not partition the
exported certificate because its dependencies are shared.

Reports: `build/four-color/diagram-cf219-selected/summary.json` and
`build/four-color/diagram-cf219-stream/summary.json`. Large certificates and
snapshots are deleted after checking; reports, logs and assumption inventories
remain.

## What the DAG trial established

`--dag` adds actual Boolean mux definitions and proves their SAT clauses. It
does **not** assume the root false. On cf219, adding these definitions alongside
the direct exclusions increased the certificate to **8,611,777 steps /
122,319,706 bytes**. It is therefore not the default.

The earlier 535,102-step standalone target-DAG SAT result had its negative-root
clause as part of its CNF. To obtain that saving here, first derive the packed
root exclusion from the good-boundary facts. Merely adding gate definitions
does not supply that theorem. A later eager proof-producing root-packing trial exceeded its resource
limits; see [the cost report](InputCosts.md). The direct-clause pipeline already reaches the final contradiction.

## Running and regression checks

```
make -j2 check-four-color-assembly
python3 prover/four-color/experiment/diagram-replay.py \
  --wheel --output build/four-color/NEW-WHEEL-RUN
```

For cf219, supply an optimized `MMFLIP1` witness from the
[block-recipe experiment](BlockRecipes.md). The current recommended witness is generated
from the retained cf219 inputs with:

```
build/four-color/family-blocks \
  build/four-color/cf219-block-integrated/graph.txt \
  build/four-color/flip-trial/cf219.witness \
  build/four-color/cf219-segments-single/cost.tsv \
  build/four-color/diagram-cf219-search.json \
  --synthesize --singleton-output --short-flips --target-bias --reuse-bias \
  --exchange-cover --dependency-weight 4 --dag-passes 1 --shared-evaluations \
  --evaluation-block-size 5 --closing-cost 3 \
  --export-singletons build/four-color/diagram-cf219.witness
python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/diagram-cf219.witness \
  --output build/four-color/NEW-CF219-RUN
```

Use a fresh output directory. The driver chooses a shared block layout from the
witness; for cf219 this is `5,3,2,1,1,1,1`. Supply
`--block-layout 5,3,2,1,1,1,1` to skip replanning. Use `--fixed-blocks --block-size 5`
for the previous uniform layout, and `MICROMATH_DIAGRAM_BLOCKS=0` for the old
single-label observer. Add `--raw` to measure streaming. Use `--clause-inputs --individuals
--no-trim --dag` to repeat the old gate experiment; omit `--dag` for the
original individual-clause baseline. Without `--witness`, the runner uses the older
cf219 witness, so its costs will differ. The driver checks disk headroom,
limits exporter address space to 4 GiB and wall time to 180 seconds, and removes
temporary dumps, certificates, CNF and LRAT even after failure. Remove the
regenerated intermediate witness when finished.

The new regression tests cover wheel-based diagrams with a genuine interior
edge, exact/DAG modes, pruned/raw exports, tiny caches, both checkers, rejection
of a corrupt interior witness, and rejection of unproved target words.
`check-sat-filters`, `check-four-color-flips`, `check-four-color-families`, and
`check-four-color-targets` also passed.

## Integration fixes and workflow observations

The combination exposed two SAT consumers that constructed a fresh application
instead of using the normalized node for a constant CNF/atom. They now use
`proof_app`, agreeing with the filter library. A regression covers constant
inputs in both alias cases. The challenge definition also needs a registered
root while SAT performs definition collection.

Bounded failed-substitution input diagnostics and native stack offsets located
the normalization failures without a debugger. The new
`MICROMATH_FAILED_RULE_INPUTS` switch is documented in
[ProofDevelopment.md](../ProofDevelopment.md#matching-and-failure-diagnostics).
The existing independent checker, LRAT dependency planner and raw exporter were
reused. Remaining work is mathematical interface discharge and packed exclusion
construction, rather than another disconnected Boolean experiment.
