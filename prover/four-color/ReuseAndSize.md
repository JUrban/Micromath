# Generated-lemma reuse and catalog size

2026-11-21. This concerns the current integrated seed/Kempe/SAT exporter,
with **zero generated admissions** and the **405 fixed mathematical schemas**
described in [ObservationInterfaces.md](ObservationInterfaces.md). Those schemas
still need mathematical proofs. The measurements below check computation under
those interfaces; they are not ordinary-theory configuration-exclusion proofs.

## What can be shared

Update: [shared batch generation](SharedInterfaces.md) is now implemented and
measured on six distinct small graphs with repeated sizes. The catalog forecast
below remains the earlier separate-run forecast, without this saving credited.

“Generated” does not mean “graph-specific”. A useful split is:

| Generated result | Actual dependency / appropriate reusable key | Lifetime |
|---|---|---|
| Count-state empty, cons and normalization laws | Direction, remaining length, remaining active count, XOR state | Global finite-data library |
| Flip-program tables and transition laws | Direction, palette, mask/program suffix | Global finite-data library |
| Compatibility scan laws | Allowed-color mask suffix and current color | Global finite-data library; the same masks can arise in different graphs |
| Catalan polynomials, mask restrictions, union/coverage equations | Number of pairs, masks and canonical expression/cover | Global finite-data library, generated on demand |
| Code-list operations, count interpretation, flip-code compilation | Closed numerical/program data and the fixed interpreter | Global finite-data library |
| Block evaluation recipes | Transducer/count state and input block | Global when the state is graph-independent |
| Sufficient-flips theorem with the model left as a parameter | Direction, length/count and chosen moves, including palette data | Can be global; its specialization to a concrete `Good` is graph-specific |
| Interior witness checks and the concrete seed union | Graph and chosen interior witnesses | Per graph/certificate |
| `Good((G,S),T)` compilation | Graph `G` and seed tree `S` | Per graph/certificate; changing the witness set can change this too |
| Extension/occurrence interface specialization | Graph, contraction and boundary embedding/data | Per graph |
| Concrete observation equations, native scan transitions and block recipes | Boundary order, palette, SAT color atoms and counterexample guard | Per graph/SAT problem |
| Concrete seed goodness, propagated goodness, SAT input filters and LRAT steps | That graph and its proof dependency DAG | Replay work, usually temporary rather than a persistent library |

The **405 fixed mathematical schemas themselves are global**, not one copy per
configuration. Their future proofs are excluded from the size forecast.

Relevant implementations are [count scans](scans.h), [flips](flips.h),
[compatibility](compatibility.h), [covers](covers.h),
[sufficient flips](experiment/sufficient-flips.cpp), and the
[model/extension interpreter](experiment/extension-interface.h).
The compatibility definition explicitly has no graph identity in its key.
In contrast, a native observation's weight contains actual SAT atoms: its
transition theorem is not interchangeable with the same-sized observation in
another graph.

There are two important qualifications:

* The standalone sufficient-flips compiler specializes to the concrete model.
  The shared-batch path instead retains the model as a parameter until
  application, so its generated generic rules can be reused across graphs.
* All current caches belong to a run/compiler arena. Reuse across independent
  processes is **not implemented** by these experiments. It needs shared
  definitions and theorem handles in a common theory, with structural keys;
  matching local symbol numbers or metadata names is not evidence.

For scale, the exhaustive width-14 count test covers only **1,441 states /
7,205 empty-and-cons equations**, sufficient for all catalog boundary widths.
These should be built once, not once for each of 633 graphs. Cf219 requests
1,074 count states, 2,634 flip states, 6,468 distinct covers and 10,010 specialized
sufficient-flips rules. The last two numbers are different: a matching cover
can support several rule instances. Neither is one lemma per concrete coloring.

In cf219, count-state compilation, flip-state compilation, compatibility-state
compilation and cover normalization account for **1,853,797 generated calls**
in disjoint reported categories. These are candidates for cross-graph reuse,
not a predicted saving: different graphs request different keys, and export
already prunes some of that work. Additional shared work exists in the
sufficient-flips interpreter. Its nested counters must not be added to the
enclosing cover total a second time.

Do not precompute every possible cover or retain every replay application.
Cache the requested graph-independent instances and useful shared subproofs;
release graph-specific intermediates after producing the configuration result.
The full-catalog union of requested global keys has not yet been measured.

## Fresh measurements

Nine configurations were freshly generated and checked by both checkers.
The table also includes the existing current cf219 measurement. All have the
same audited 405-schema fingerprint, `10671264498816872520`.
Defaults select individual clauses through boundary width 12 and broad seed
families above it. New samples use adaptive blocks; cf219 retains its measured
layout `5,3,2,1,1,1,1`. MB here means decimal megabytes, uncompressed.

| Configuration | Boundary | Generated calls | Exported steps | `.ump` MB | Generation seconds |
|---|---:|---:|---:|---:|---:|
| cf001 | 6 | 380,458 | 241,183 | 2.40 | 0.14 |
| cf017 | 11 | 1,319,230 | 821,693 | 11.51 | 0.51 |
| cf364 | 12 | 2,297,042 | 1,505,425 | 21.51 | 0.98 |
| cf449 | 13 | 4,400,908 | 3,093,273 | 44.83 | 2.27 |
| cf607 | 13 | 4,846,888 | 3,315,940 | 48.21 | 2.40 |
| cf473 | 13 | 6,057,852 | 3,996,255 | 58.04 | 3.45 |
| cf562 | 14 | 9,131,813 | 6,699,626 | 96.68 | 6.60 |
| cf563 | 14 | 9,178,197 | 6,668,005 | 97.64 | 5.39 |
| cf219 | 14 | 9,208,275 | 6,847,122 | 99.78 | 5.62 |
| cf280 | 14 | 14,947,365 | 10,251,441 | 150.29 | 8.93 |

Times are individual trials, exclude host witness search, and are not a timing
comparison between optimizations. Standalone certificates include ordinary
background preparation. Cf280 first exceeded a 2,304 MiB address-space cap;
the sequential 4,096 MiB retry passed both checkers. No failed measurement is
used as a successful cost sample. Dumps/certificates were removed after checking;
verbose closure layers were removed from reports. Workspace returned to 2.2 GB.

Reports and the calculation script:

* `build/four-color/global-cost-sample/summary.json`
* `build/four-color/global-cost-retry/summary.json`
* `build/four-color/global-interfaces-cf219/summary.json`
* `build/four-color/global-cost-sample/estimate.py` and `estimate.json`

The two sample directories retain small `run.py` drivers recording all commands,
limits, catalog/binary hashes and witness hashes. Their output directories must
be fresh when rerunning. The estimate script performs no proof generation.

## Forecast for all 633 configurations

The measured catalog has **3,268,809 target boundary classes**, counted modulo
global palette permutation separately for each graph. Of these, 1,109,930 are
direct-extension targets and 2,158,879 need Kempe reasoning. The predictor uses
these original target counts, not the smaller post-LRAT retained counts.

| Boundary width | Configurations | Original targets |
|---|---:|---:|
| 6–10 | 46 | 15,530 |
| 11 | 81 | 83,855 |
| 12 | 175 | 418,186 |
| 13 | 194 | 1,009,820 |
| 14 | 137 | 1,741,418 |

For each boundary width, divide each sampled cost minus a background allowance
by that sample's original target count, average those rates, and multiply by
the catalog's target count at that width. Add the width totals. Widths 7–10 use
the width-11 rate as a proxy; together their targets are less than 0.5% of the
catalog. The substantial widths 13 and 14 have three and four samples,
respectively, chosen around the target-count quartiles plus cf219.

This is a workload-weighted **forecast**, not a full-catalog replay, statistical
confidence interval, or upper bound. In particular, intermediate Kempe closure
and SAT complexity are not determined solely by target counts.

* Subtracting nothing forecasts **1.969 billion steps / 28.55 GB** in `.ump`
  files. This includes repeated ordinary background preparation.
* A sensitivity allowance of 200,000 exported steps / 2 MB per sampled proof
  gives **1.853 billion steps / 27.39 GB** excluding that preparation.
  This allowance is **not an exact measured exported-background attribution**:
  the actual library preparation generates about 300,000 calls, and the entire
  smallest certificate is 241,183 exported steps / 2.40 MB.
* Varying that allowance over 150,000–240,000 steps and 1.5–2.4 MB changes the
  central estimate to **1.83–1.88 billion steps / 27.16–27.68 GB**. Choosing the
  lowest/highest observed within-width rates gives approximately 24.5–30.3 GB;
  those are sample sensitivities, not bounds on unmeasured configurations.

Thus use **about 27 GB, with a 25–35 GB planning range**, for computational
certificates at current efficiency. This includes generated finite-data lemmas,
seed checking, Kempe derivations, theory-to-SAT conversion and LRAT replay. It
excludes proving the global mathematical interfaces and unavoidability. It
credits **no additional cross-graph sharing**, since that saving is unmeasured.
The earlier below-20-GB target is not established by the current measurements.

The separate input dumps extrapolate to another **4.3–4.5 GB**, largely generated
definitions/data. These are not additional `.ump` proof steps. A final package
must supply that data or move its definitions into the proof stream: it must
not be treated as free or counted twice. Current-layout total storage is therefore
roughly **32 GB** before compression and before the excluded mathematical theory.
Sharing definitions can reduce this too. Global symbol/slot growth in a single
combined proof may change variable-length integer sizes; no combined-stream or
zstd estimate is claimed here.

Finally, the per-configuration structural certificates (occurrence/contraction
admissibility, etc.) are not yet generated. Their additional cost remains
unmeasured. They do not require another coloring enumeration, but the figures
above are not a bound on the eventual configuration-exclusion package including
those checks. The old 3.11 GB target-DAG SAT survey addressed a different encoding
and is deliberately not used as the SAT component of this estimate.
