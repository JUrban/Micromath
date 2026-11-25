# Minimizing the Kempe theory conflicts

The primary measurement is **Micromath SAT replay given the conflicts emitted
by the theory solver**, just as in the original experiment. It does not include
proving the graph/Kempe interpretation or the theory solver's concrete witnesses.
Those obligations remain separate. The experiment adds no kernel axioms.

The theory solver emits the reduced conflicts directly, on the fly. It need not
first prove a wide conflict and then shorten it in the SAT layer. An optional
implementation of that route is measured as a comparison, not an inherent cost.

## Direct short conflicts

For a successful flip set S, the original clause says that some matching edge
crosses S / complement(S). If S consists of just two positions a,b, this is
simply `!M(a,b)`: a matching containing that chord permits the successful switch.

More generally, choose the smaller side and forbid each way of pairing its
positions internally. Each prohibition has the form

```
!M(a,b) || !M(c,d) || ...
```

Its direct theory justification is: those chords isolate the chosen side, so
flipping that side is a legal Kempe switch; the recorded graph coloring witnesses
its success. This does not require derivation through the original long clause.
These clauses jointly have exactly the original conflict's coverage.

At ring size <=14 the chosen side has at most six positions, so at most five
noncrossing internal matchings are considered, with at most three literals each.
This does not enumerate the full 132/429 exterior matchings. Empty/full flip
sets give the empty clause, as expected when the switch works for every matching.

The `prime` mode additionally drops chord premises when the structural matching
constraints force the missing information. For each original cut C, it tests
`T & C & Q` for UNSAT, where T contains **only** the structural matching clauses
and Q is a proposed reduced set of chord premises. The emitted clause is `!Q`.
Earlier Kempe conflicts never participate in this minimization. The clauses
are deletion-minimal relative to T and their own C; neither the number of clauses
nor the number of switching witnesses is claimed globally minimal.

The direct theory justification for these extra deletions can require a
forced-matching lemma. It must eventually be proved, not silently trusted. A
future library should provide such lemmas at the theory interface; there is no
reason to require every use to pass through the old wide-cut encoding.

## Measurements at the theory/SAT interface

Same graph and local mathematical obligations, optimized builds. Changing the
clauses changes the subsequent SAT candidates and switch witnesses, so the final
CNF instances need not be byte-identical.

| Case / mode | Switch witnesses | Conflict clauses / literals | Final RUP additions | Generated kernel calls | Exported steps | Bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 14 active, original `cut` | 20 | 20 / 424 | 37 | 45,420 | 25,931 | 245,838 |
| 14 active, positive `trim` | 20 | 20 / 389 | 48 | 52,056 | 34,888 | 331,482 |
| 14 active, `short` | 17 | 48 / 130 | 35 | 34,296 | 22,387 | 211,192 |
| 14 active, `prime` | 12 | 35 / 77 | 21 | 20,834 | **12,451** | **117,513** |
| 12 active, original `cut` | 10 | 10 / 140 | 56 | 44,684 | 32,338 | 307,533 |
| 12 active, positive `trim` | 9 | 9 / 109 | 39 | 32,735 | 21,336 | 202,335 |
| 12 active, `short` | 9 | 17 / 38 | 26 | 25,317 | 14,563 | 137,861 |
| 12 active, `prime` | 9 | 17 / 35 | 35 | 18,472 | **8,971** | **84,406** |

The exported-step savings are about **52% and 72%**. Initial library preparation
is 3,742 generated calls in each run. The improved 14-position run has 2,233
calls for problem setup, 14,853 during RUP replay and six for final assembly;
the 12-position run has 2,085 / 12,639 / six respectively. These are generated
phase counts, not per-phase exported counts. The 12-position LRAT has one unused
addition, so 34 of its 35 additions are replayed.

Prime minimization uses 94/38 tiny incremental SAT queries, taking about 2/1 ms
in these examples. Full symbolic generation remains around 3 ms per example.
Kernel proof generation is about 7 ms, with independent checking about 1 ms.
Thus the selected mode reduces both generated and exported kernel work at a
small measured cost in the untrusted theory search. `prime` is now the default;
`--conflicts cut|trim|short|prime` retains the comparison modes.

## Optional route through the old wide conflicts

`conflict-proof.py` can construct a single composed LRAT proof whose initial CNF
contains only structural clauses and the original wide switch clauses. It derives
every shortened clause as a RUP lemma from T and its own C, then remaps the final
coverage refutation. This is independently RUP-checked and replayed through
Micromath as well. No shortened clause is inserted as an extra initial assumption
in that optional proof.

For prime mode this alternative route exports 35,189 / 22,330 steps. Those counts
measure a particular wide-to-short interface implementation. They must **not**
be presented as an unavoidable extra cost for a theory solver emitting directly
justified short conflicts. The main table measures the requested SAT stage.

## Validation and reproduction

```
make check-four-color-minimize
python3 prover/four-color/experiment/minimize-survey.py
```

The report is `build/four-color/minimize-results.json`. Its primary `proof` fields
measure the emitted-conflict interface. `wide_conflict_bridge` records the
optional composed route. All temporary `.umd`, `.ump`, CNF, LRAT and witness
files are removed. The standard symbolic survey/replay now use prime conflicts;
pass `--conflicts cut` to reproduce the original benchmarks.

The host auditor checks each coloring witness, reconstructs the exact CNF and
checks equivalence of each conflict group on all structural matchings (audit
only; the producer does not enumerate those matchings). Tests independently
check deletion-minimality and reject an over-strengthened clause. Both Boolean
proof routes pass the kernel and independent checker. The generic graph/Kempe
soundness and the complete later-round cf110 obstruction remain open, as described
in [SymbolicSAT.md](SymbolicSAT.md).
