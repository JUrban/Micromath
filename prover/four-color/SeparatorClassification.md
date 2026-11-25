# Single-separator conflicts and the cf219 SAT rerun

The classifier separates boundary-preserving, single-pair recolorings from
the other bulk conflicts. It does not equate “other” with “multiple switches.”
A direct extension by some other recoloring, or a boundary-changing Kempe
argument, can also fall outside this criterion.

For the selected edge `a-b`, choose an interior region R containing exactly
one endpoint. Its frontier S, excluding the selected edge, must not contain
the other endpoint. If the endpoint has color c and S avoids c and d,
swapping c/d throughout R repairs the selected edge while preserving every
other edge and the entire boundary. No individual color of the other vertices
inside R is needed. The resulting clause is
`!color(endpoint,c) || OR(s in S: color(s,c) || color(s,d))`.

The host classifier enumerates connected interior regions. This is complete
for a single bichromatic component swap confined away from the boundary:
the component itself is one such region. cf219 has 18 eligible regions and
216 distinct clauses after color choices and deduplication. The clauses are
valid under the common proper-contraction/bad-exterior assumption; they are
not unconditional graph-color facts.

For each original bulk block, SAT checks all proper contracted colorings
extending its partial assignment, **without lexicographic restrictions**.
“Separation-only” means every completion has a separator, “mixed” means some
do and some do not, and “other-only” means none do. An additional query checks
whether one fixed witness suffices for every completion. Saved positive and
negative models are independently audited against the graph and cut witnesses.

| Classification | All bulk blocks | Previously LRAT-needed |
|---|---:|---:|
| Separation-only | 52 | 11 |
| Mixed | 10,378 | 2,701 |
| Other-only | 2,418 | 679 |
| Impossible contracted assignment | 0 | 0 |
| Total | 12,848 | 3,391 |

Nine separation-only blocks have one common witness; only one of those was
needed by the old LRAT proof. Others require a cover by different witnesses.
This classification differs from the earlier direct/Kempe/mixed classification
of boundary completions. In particular, a boundary-preserving separator repair
provides a direct extension, so the earlier Kempe-only blocks have no such repair.
Classification took 0.68 seconds and 25,750 SAT queries.

## SAT rerun

Keep the original 420 graph/lex clauses, add the 216 explicit separator clauses,
and remove the 52 separation-only bulk blocks. Re-run CaDiCaL on that instance,
check its LRAT, and extract/check the dependency core. That core needs:

- 258 graph/lex clauses;
- **33 separator clauses**, using **10 distinct regions**;
- **3,151 remaining bulk blocks** (2,908 formerly mixed, 243 Kempe-only).

Thus expensive bulk obligations drop by 240 (7.1%). Total theory inputs drop
from 3,391 to 3,184 (6.1%). Solver choices changed, so the new needed bulk set
is not simply a subset of the old needed set. SAT took about 0.04 seconds;
the full LRAT has 4,784 RUP additions, with 3,713 in the dependency core.

| Boolean Micromath replay | Previous core | Separator core |
|---|---:|---:|
| Generated kernel calls | 2,077,000 | 1,979,839 |
| Exported steps | 1,306,507 | 1,264,806 |
| Certificate bytes | 18,243,068 | 17,652,950 |

Generation took 0.79 seconds and independent checking 0.052 seconds.
Peak live theorem slots: 251,888; highest exported slot: 63,780;
generation peak RSS: 206,468 KiB. A repeat produced identical CNF, challenge,
and proof hashes. The proof files were removed after checking.

**Scope:** these are independently checked Boolean refutations of the supplied
clauses. The separator witnesses are host-checked, not yet kernel proofs of
the generic cut-recoloring lemma. Remaining bulk Kempe semantics are also
still an obligation. No standard axioms were changed.

## Reproduction and next interface

```sh
make check-four-color-separators
python3 prover/four-color/experiment/separator-survey.py \
  build/four-color/cf219-lrat-core \
  --output build/four-color/cf219-separators-NEW --kernel
```

Use a fresh output directory. The run needs the saved bulk instance and local
reference catalog. Latest report: `build/four-color/cf219-separators-final/report.json`.
`theory-inputs.json` separates the explicit region/frontier/color witnesses
from the remaining required bulk blocks and maps them to SAT input clause IDs.
`classified-blocks.csv` records both old and new dependency membership.

The targeted regression exhaustively enumerates a small graph and compares
classification against actual bichromatic components, including a block whose
completions require different witnesses, impossible assignments, endpoint
reversal, and deliberately invalid cut/clause witnesses.

Next certify the 33 needed separator clauses with one generic cut-recoloring
interface and shared graph facts for the 10 regions. Do not return to certifying
the entire pruning table merely to justify these sparse witnesses. The remaining
bulk blocks still need a separate efficient certificate design.

## A large retained conflict

[Clause 3012, drawn as partial assignment and two completions](figures/cf219-large-conflict.svg)
is a 13-literal block in the new dependency core. Thirteen is the maximum
retained width, not the typical width (ten is most frequent). Its mixed
single-separator status is typical: 2,469 of the 3,151 retained bulk blocks
are mixed in this classification.

The two pictured proper contracted colorings differ only at boundary vertex
v12. When v12 is yellow, swapping green/purple in `{v2,v6}` repairs the selected
edge with no boundary change. When v12 is green, exhaustive interior coloring
finds **zero** original extensions of that fixed boundary (versus one in the
yellow case). Thus even an arbitrary interior recoloring cannot settle the
second case. A complete justification must use the exterior Kempe argument;
the figure does not supply that argument or assert a minimum switch count.

Reproduce with `python3 prover/four-color/experiment/draw-large-conflict.py`.
The script checks dependency membership, the two input models, the cut repair,
and exhaustive counts. SVG, PDF, PNG and a JSON record are in `figures/`.
