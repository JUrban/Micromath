# Uniform sufficient-flips compilation

The experimental exporter derives its concrete sufficient-flips rules from
**152 fixed global schemas**. These schemas are still admitted in the isolated
experiment. They are mathematical interfaces awaiting ordinary-theory proofs,
not a completed reducibility proof. No per-cover, per-boundary, or per-rule fact
is admitted by the default path. The separate [cover prover](covers.cpp) uses
only proved Boolean algebra.

Implementation: [sufficient-flips.cpp](experiment/sufficient-flips.cpp), consumed
by [flip-certificate.cpp](experiment/flip-certificate.cpp).

## Semantic contract

Natural codes are lists of zeros. Masks are low-bit-first lists of zero/one,
with trailing zeros omitted. Moves contain a mask and a zero-fixing palette;
a family is a balanced concatenation tree of singleton lists. Malformed lists
follow the library's normalization convention. Binary-mask validity remains a
proved obligation: constructing a mask in C is not evidence of validity.

The pointwise coverage predicate compares the full matching polynomial with
the union of the mask-restricted polynomials, at supplied triangular chord rows:

```
Cover(r, M, rows) = Full(r, rows) -> Selected(r, M, rows)
Pred_d(w, M) = AND over (mask,palette) in M of
              (ValidMask(mask) && good(run(w, Build_d(mask,palette))))
Q = Cover(r, M, Witness_d(w,Y)) && (Count_d(w,n,r) && Pred_d(w,M))
Q = good(w,Y) && Q
```

The last equation is the admitted global soundness interface, one per direction.
The intended `Witness_d` chooses a counterexample matching when the boundary is
not good: choose a coclosed family avoiding the extendable traces and a matching
from its closure. Every permitted recoloring stays in that family. Crucially,
this witness depends on the boundary and direction, **not on the proposed move
family**. When the boundary is good its value is immaterial. Proving this
interpretation, including its relation to the defined goodness predicate, is
still mathematical debt. The new interface avoids introducing and then
eliminating a quantified coverage formula for every concrete rule.

The compiler proves `true = Cover(r,M,X)` as a kernel equation, specializes that
checked equation at the witness, and evaluates the counter, program builders,
validity and predecessor fold. It returns the consumer's exact native fact:

```
P = good && P
P = countAccepted && balancedAnd(predecessorGoodness...)
```

Coverage is not inferred from predecessor goodness. Incomplete covers are
rejected after checked normalization of both matching expressions. No host-side
support calculation, metadata name, or equality of unchecked encodings serves
as a proof.

| Global family | Schemas |
|---|---:|
| Parameterized counters | 48 |
| Flip-program builders | 54 |
| Predecessor fold | 24 |
| Binary-mask validity | 3 |
| Code, matching and coverage interpretation | 20 |
| Sufficient-flips soundness | 3 |

These counts are independent of the graph and number of families. The current
finite compiler supports up to fourteen active ports. That implementation bound
is not a family of new assumptions.

## Efficient compilation

The earlier implementation recursively normalized both sides of equations,
composed equalities, and transported coverage under binders. That was an
expensive representation change. The replacement carries native application
facts `{result, operator, argument1, argument2}` and combines them directly with
the kernel's substitution rules.

The retained optimizations are:

- Canonical ordering of moves and complementary masks. Complementing an edge
  mask also composes its palette with the corresponding color exchange. This
  is an **untrusted witness transformation**: the existing checked counter and
  flip evaluation must still produce the original predecessor. In cf219 it
  reduces 21,516 concrete rule shapes to 10,010.
- Incremental canonical matching sums, shared native union proofs, and sparse
  Boolean templates containing only distinct nonzero parameters. Unit and
  absorption templates are proved once. Reusable pair projections are cached.
- Closed prefix parameters are specialized once, with kernel proofs. The
  predecessor fold puts its closed move data before the word parameter.
- Eight bit-case matching templates are derived from the general recurrence.
  Unequal endpoint bits eliminate an impossible branch **before** its
  submatchings are compiled. No new admission supplies these cases.
- Counter, mask, program, matching, coverage, and complete-rule caches reuse
  actual retained kernel theorems. Repeating a complete-rule request takes zero
  kernel calls. Temporary derivations use scratch scopes.

The counter/mask/program/matching/Boolean templates have no graph-shape
parameter and are suitable for sharing between graphs in one common theory.
Current executable runs still initialize separate kernels: **persistent
cross-graph reuse is not implemented or included as a saving in these numbers**.
Predecessor and soundness specializations refer to the chosen goodness symbol.

Further attempted optimizations were rejected after measurement: broader fixed-model
specialization increased the certificate; compiling whole four-leaf Boolean
union patterns increased preparation without reducing total exported cost. A
Boolean decision representation of matching choices also lost: even with
structural variable ordering and compact branches, it exported 7,565,069 steps /
110,220,812 bytes. Its 100,390 merges needed more expensive templates than the
retained matching-sum representation. That alternative was removed.

## Measurements

Cf219, same saved witness and block layout `5,3,2,1,1,1,1`, complete integrated
seed/Kempe/SAT replay. Bytes are uncompressed `.ump` sizes. All four rows passed
both the kernel checker and the independent checker.

| Version | Generated calls | Exported steps | Certificate bytes |
|---|---:|---:|---:|
| Original per-rule-admission baseline | 7,224,259 | 5,646,760 | 82,194,966 |
| Rejected first uniform compiler | 21,178,382 | 15,989,049 | 227,140,828 |
| Current derived rules | **8,496,192** | **6,514,254** | **94,885,243** |
| Current code, per-rule admissions restored for comparison | 6,091,660 | 4,942,410 | 72,535,917 |

The large regression is reduced by 59.3% in exported steps and 58.2% in bytes.
**The original-cost target is not yet met:** the derived version remains 15.4%
above the original bytes (15.4% in steps). Relative to the *currently optimized*
admission control, removing the admissions costs 1,571,844 steps / 22,349,326
bytes. Do not conflate that control with the historical baseline.

Current generation/export took 6.48 seconds wall / 6.41 CPU seconds, peaked at
1,169,820 KiB RSS, and used 1,616,700 theorem slots. The snapshot is 15,037,456
bytes. Reproducible large artifacts are deleted by the driver.

Own generated work inside sufficient-rule construction:

| Work | Calls |
|---|---:|
| Matching interpreter and selected-polynomial compilation | 1,024,134 |
| Ordinary Boolean coverage proofs, including their templates | 1,415,715 |
| Pointwise coverage discharge | 211,437 |
| Counter/program/predecessor/soundness specialization | 873,180 |
| Other initialization/consumer bookkeeping in this phase | 68,124 |
| Total cover and sufficient-rule phase | **3,592,590** |

The detailed `template_costs` diagnostic subtracts nested interpreter-template
calls, but can include nested ordinary Boolean normalization. It is **not** a
second disjoint phase breakdown. Exported dependencies are shared; generated
phase counts are not per-phase exported sizes.

Small independent runs also pass (same code with and without per-rule
admissions):

| Diagram | Derived steps | Derived bytes | Added steps over current admission control |
|---|---:|---:|---:|
| cf001 | 234,954 | 2,331,268 | 5,064 |
| cf006 | 328,783 | 4,420,726 | 19,475 |
| cf022 | 1,250,045 | 17,698,283 | 204,146 |

These are standalone runs including library preparation. They do not establish
a new whole-catalog size estimate. In particular, the earlier approximately
20 GB planning target must not be restated as a measured or guaranteed total.

Reports: `build/four-color/sufficient-optimized-cf219/summary.json`,
`sufficient-optimized-control-cf219/summary.json`, and
`sufficient-optimized-small/summary.json`. Historical controls remain in
`sufficient-flips-control-cf219` and `sufficient-flips-final-cf219`.

```
make -j2 build/four-color/flip-certificate
python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/scans-current/cf219.witness \
  --block-layout 5,3,2,1,1,1,1 \
  --output build/four-color/NEW-RUN
# Add --admitted-rules for the current matched control.
python3 prover/four-color/experiment/diagram-survey.py \
  --comparison sufficient --configurations cf001 cf006 cf022 \
  --inputs individuals --output build/four-color/NEW-SMALL-RUN
```

## Validation and remaining work

`check-four-color-covers`, `check-four-color-scans`,
`check-four-color-flip-schemas`, `check-four-color-compatibility`, and
`check-four-color-observations` pass. Cover regressions include incomplete-cover
rejection through the integrated compiler, corrupt seed rejection, zero-call
reuse, and byte-identical checked certificates for reordered/complemented move
encodings. The standard axiom inventory remains unchanged.

Cf219 now has **179** experimental assumptions: the 152 global schemas, 24 native
observation interfaces, one fixed-graph extension interface, and two transducer
induction interfaces. The latter mathematical obligations remain open.

Continue the cost work before claiming the regression resolved. The remaining
concrete compilation overhead and repeated per-process preparation must be
separated from genuinely graph-dependent work; future cross-graph reuse needs
an actual shared-state/export implementation, not a subtraction from accounting.
A nested Makefile dependency omission was also fixed: headers now correctly
rebuild objects under `prover/four-color/experiment/`. It had produced stale
profiling-field offsets during one discarded trial. Final measurements and all
checks above use rebuilt objects.
