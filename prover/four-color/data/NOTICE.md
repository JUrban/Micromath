# Reference data and attribution

The configuration programs and the selected `present7` hubcap leaf are
excerpts from the **Four Color Theorem** development by Georges Gonthier and
collaborators, maintained at <https://github.com/rocq-community/fourcolor>.
Source copyright: **2006–2018 Microsoft Corporation and Inria**.
Distributed under **CeCILL-B**, reproduced in [LICENSE.fourcolor](LICENSE.fourcolor).

Downloaded 2026-11-19 from `theories/proof/` on the repository's `master`
branch. [reference.sha256](reference.sha256) pins the exact source contents
reviewed; it is not a claim that `master` will remain unchanged. No release or
commit identifier was available from the API during acquisition.

The end-to-end coverage work (2026-11-22) pins revision
`c1d6b1cd5288bea4b067aac13cdde3c18dffe018` in `reference.revision`.
Added `present5`, `present6`, `present8`–`present11`, `unavoidability`,
`combinatorial4ct`, `reducibility`, and `fourcolor`. The already used
`present7`, `configurations`, and `discharge` files match that revision byte for
byte. The fetcher now uses this revision and verifies every content hash.
The presentation census is untrusted import diagnostics, not proof evidence.

The M4.1 hypothesis audit (2026-11-27) adds `hypermap.v`, `walkup.v`,
`jordan.v`, `geometry.v`, `patch.v`, `embed.v`, and `contract.v` from that same
pinned revision. They support the map/surgery/occurrence contracts recorded in
[MapAudit.md](../MapAudit.md). Their hashes are in `reference.sha256`; these
are reference proofs to study, not imported Micromath theorems.

The M5 planning audit (2026-11-28) adds `birkhoff.v`, `snip.v`, `sew.v` and
`revsnip.v` from the same revision (92,329 bytes combined). These expose the
small-ring argument's dependency on Kempe closure and the semantic cut/sew
interfaces; see [M5-Sol.md](../M5-Sol.md). They do not add Micromath assumptions
or import any reference theorem as proof evidence.

* `cf001`, `cf002`, `cf003`, `cf004`, `cf005`, `cf006`, `cf024`, `cf025`, `cf028`, `cf119`, `cf328`, `cf110`, `cf111`, `cf472`,
  `cf473`: programs and zero-based contract indices
  from `configurations.v`. The symmetry flag is omitted: the pilot does **not**
  quotient boundary states by rotation/reflection. The textual program is
  interpreted right-to-left, exactly as in `cfmap.v`.
* `present7-first.hubcap`: the branch ending at the **first** `Hubcap` command
  of `present7.v`. `L k` selects degree <= k, `G k` selects degree > k.
  Failed earlier `Pcase` branches are included as the opposite inequalities.
  The file contains the five local charge bounds, not their derivations.
* `present7-s6-subtree.json`: the unlabelled `s[6]>5` split and the second and
  third `Hubcap` commands immediately following the first one in `present7.v`.
  Root constraints include the complement `s[4]<=7` of the preceding split.
  This is a small explicit subtree fixture, not a whole-presentation importer.
* `../pilot/map.c`: the H/Y/R constructors and contract-edge numbering are
  adapted from `cfmap.v` and `cfcontract.v`. The array implementation and
  validation/coloring search are new.
* `../experiment/draw-configuration.py` and `../figures/cf110.*`: visualization
  of the same reference map constructors and the cf110 catalog entry. The
  barycentric layout is new; the diagram does not import a theorem.
* `../pilot/hubcap.c`: the weighted-cover convention follows `hubcap.v`;
  `dboundK(n) = 10*(6-n)` on these degrees follows `discharge.v`.
* `../experiment/symbolic-kempe.cpp`: the trace/chord interpretation follows
  `chromogram.v`; the SAT encodings, projected coloring families and coverage
  search are new implementations. `cf110.config` supports these ring-14 trials.
* `../experiment/bulk.c`: shared-set H/Y/R/U/K/A trace transformations and
  chromogram matching recurrences adapted from `cfcolor.v` and `chromogram.v`.
  `../experiment/bulk-input.py` translates the `cfctr` contraction-program
  recurrence in `cfcontract.v`. Their output is untrusted experimental data.
* `../experiment/workload.c`: the same H/Y/R trace recurrence for workload
  counting and first-generation witness samples; its ternary-DAG census is
  an untrusted representation measurement, not an imported theorem.
* `../../../definitions/four-color/embedding.c`: new finitary formulations of
  `embeddable` and `preembedding` from `coloring.v`, and the restricted
  R-link connectivity contract from `geometry.v` (reviewed 2026-11-21).
  Lists replace reference sequences; no reference theorem is imported.
* `../experiment/structure-input.py` and the structural verifier: new finite
  orbit/parent/radius/triad witness checking for those reference predicates;
  the input producer reuses the H/Y/R implementation above.
* `../experiment/quiz-input.py`: the untrusted question compiler is adapted
  from `cfquiz.v`; `quiz-match-input.py` and the symbolic navigation definitions
  follow `redpart.v`. The new explicit tree/dart and location certificates are
  checked by `definitions/four-color/quiz.c` and `quiz-match.c`. No reference
  validity or occurrence theorem is imported. The four quiz/matcher reference
  files were added to the pinned manifest on 2026-11-21.
  Reflection of questions follows `flipqz` in `quiz.v`; reflected dart maps
  receive new structural witnesses and keep their own exclusion premises.
  This does not quotient boundary colorings or import reflection soundness.
* `../experiment/structure-data.py`: new untrusted structural validation and
  witness preparation for the finite map/contract conditions of `coloring.v`;
  `cf004.config` supplies an offline four-edge/triad regression fixture.
* `tests/test-four-color-pilot.py`: an independent test implementation of the
  H/Y/R edge-trace recurrence from `cfcolor.v`, compared against the C map's
  exact boundary-color set, including ring orientation.

The noncrossing-component game and CNF certificate code are new implementations,
not translations of the reference's chromogram/ctree computation. No Coq proof
or computational result is imported as a Micromath axiom. See [the pilot's
semantic boundaries](../Pilot.md) before interpreting its results.

Only these small excerpts and the license are retained as source data. Optional
reference downloads go under `build/four-color/reference`, verified against the
manifest. Tests do not need network access or Coq/Rocq.
