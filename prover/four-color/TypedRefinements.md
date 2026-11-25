# Typed presentation refinements

Implemented and independently checked: the reference `good_split` / `split_part`
constructor cases, their scoped base fallback, and the complete subtree at
`present7.v:461` (`Pcase: f1[6] > 5.`), including both real hubcap leaves.
This is computational verification under fixed admitted mathematical schemas;
it does not prove full unavoidability or the generic split soundness theorem.

## Consumer and mathematical argument

The existing scoped conclusion is preserved:

```
configuration exclusions -> forced(rootBase,rootBox) -> successful(rootBase)
```

A kind-8 node supplies `(sector,location,cut,high,typedPart,typedBase)`. Locations
0–4 are spoke, hat, fan1, fan2, fan3; high 0/1 selects <=cut / >cut first. The
checker validates the typed parts, their hub lengths and their decoded boxes.
It computes BOTH concrete children from the same typed parent. The first base
is `split(typedBase)` when its split is good, otherwise the first concrete child.
The second base remains the parent's base. Exactly as before, first-child labels
are Gamma, second-child labels are `cons(firstChild,Gamma)`, and both child
indices must precede the parent. Existing label availability and root checks
remain mandatory.

The geometric argument is `part.v:fitp_split` and
`present.v:succeed_by_split`. For valid hubs, each child means parent-fit AND
the corresponding degree condition. Parent forcedness supplies first-child
forcedness; in the fallback case it is reflexive. The first child's success
implies success of its base, which is the new sibling label. Under this label,
parent forcedness forces the complementary child. Its success closes the parent.
No first-child result is assumed before being proved.

A plain sector permits a new fan only when its spoke is exactly 6, 7 or 8,
with sufficient fan positions. It changes to Pcons6/7/8 and exposes every fan
of that constructor, using `[5,infinity)` for newly exposed unconstrained fans.
This lower bound comes from the minimal-counterexample geometry. Consequently,
this is NOT an equality for arbitrary flat degree observations. The fixed
scoped soundness interface still has that geometric proof obligation.
An already explicit fan constructor permits only its active fans and hat;
its fixed spoke cannot be split. The range must strictly straddle the cut.

## Definitions and replay

`definitions/four-color/part-split.{h,c}` defines the operations. `typedSplit`
normalizes its argument with `toDischargePart`; bad specifications leave the
normalized part unchanged. `typedSplitGood` rejects malformed/unavailable splits.
The internal sector update changes one interval and the required constructor;
a reverse-index/prepend fold rebuilds the part in its original order. No map,
set-theoretic or quantified definition is evaluated during certificate replay.
The existing direct compiler prepares reusable native recipes before input.
Repeated validity, normalization, decoding and split calls share actual theorems.

The scoped definitions have versioned identifiers `.v2`: an old definition or
result must not be mistaken for the extended checker. The isolated experiment
adds two fixed fold equations and three fixed list-normalization equations,
all independent of input. The already admitted scoped induction interface now
covers kind 8; it has not been proved. No per-split, graph or branch admissions
were added. Inventory: 189 native / 186 legacy scoped schemas. The isolated
`--split-test` mode checks ground equations directly, with 72 evaluation schemas
and no checker-soundness admission.

The cost is linear in the number of sectors at the mathematical scan level,
with cached accesses to the existing list representation. Parts here have seven
sectors. This is not claimed to be a constant-cost update or a proven optimum.
A balanced replacement/context lemma may help if repeated whole-part scans become
material in full import; it must preserve the constructor/fallback checks.

## Reference importer status

Update 2026-11-22: the importer reads `excluded_arity` instead of assuming 7,
and the certificate header uses the actual part length.
`presentation-census.py` parses all pinned degree-5 through degree-11 sources:
14,421 commands, 7,207 splits, 5,274 hubcaps, 1,324 Reducible leaves,
616 Similar leaves and 34,060 local bounds. This is a host census, not replay.
`presentation-replay.py --whole-presentation --degree 5` now proves the entire
root's degree exclusion, conditional on actual source exclusions, using the
fixed initial-part transport described in [AssemblyContracts.md](AssemblyContracts.md).
`--fan-line N --degree D` supports bounded trials at every degree.


`experiment/typed-presentation-input.py` parses the full command tree, with
original line numbers, typed parts, bases and label scopes. It rejects unknown
syntax, invalid split locations and unbound labels. The current reference audit
finds 5,299 commands: 2,649 splits (306 fan splits), 1,989 hubcaps, 480 Reducible
leaves, 181 Similar leaves; 293 splits use the reference base fallback. These
numbers describe HOST proposals, not 5,299 checked proof nodes.

`--fan-line N` currently constructs a selected complete subtree. Its root base
defaults to its concrete part, making the root forcing premise reflexive.
`--reference-base` retains the original broader reference base, leaving the
forcing hypothesis explicit. It does not claim the ancestors establish that
hypothesis. Similar leaves must cite a label proved in the selected subtree;
external labels fail instead of being silently assumed.

The formerly failing line-288 subtree and its parent at line 286 are now checked.
They required inner-spoke root locations and rotated central-triangle quizzes,
not a weakened bound; see [QuizCertificates.md](QuizCertificates.md). The parent
has two typed splits, two direct reducible leaves and one hubcap with six local
bounds. The latter have 64 bound-DAG nodes, 13 matches and four range splits.
The producer now reuses `hubcap-input.py:weighted_rows`: overlapping rows need
weight 1, while single-cover rows use weight 2. `HC_CHECK` still verifies every
weight and the exact cover. Diagnostic rejection identifies the failing
component schema rather than just reporting "component certificate rejected".

At the inner-root milestone, a host audit found direct matches for 422/480
explicit Reducible leaves. The remaining 58 range cases are now closed as
described below. That audit also compared the weights of
all 1,989 parsed hubcaps with the existing importer. This is NOT kernel proof
coverage or an audit of their local-bound premises. Report:
`build/four-color/inner-root-leaf-audit.json`.

## Measurements

Same input and same binary, fresh raw exports, both checkers:

| `present7.v:461` | Legacy | Native |
|---|---:|---:|
| Generated calls | 20,343,277 | 5,223,106 |
| Exported raw steps | 20,343,283 | 5,223,112 |
| Certificate bytes | 280,207,187 | 75,653,651 |
| Generation/export CPU seconds | 4.24 | 3.83 |
| Peak RSS (KiB) | 521,580 | 545,896 |
| Maximum theorem slots | 3,377,811 | 3,438,321 |

The byte reduction is 73%; memory is slightly higher. The native breakdown is:

- Constant construction: 16,120 calls; Boolean/native preparation: 36,779.
- Scoped node/split checks: 35,976; two alignments: 6,281.
- Fourteen local-bound inductions: 5,116,193; their map transport: 406.
- Two weighted-cover proofs: 10,792; count-to-score: 338; score composition: 58.
- Other component bookkeeping: 52; final assembly: 101; final target emission: 10.

These exclusive categories sum to 5,223,106. The 1,521,819 source-structure calls,
110,137 quiz-local calls and 3,002 source-transport calls are INCLUDED in the
local-bound costs. Eight source graphs are checked once; runtime unfolding is
zero. The report's component calls are included in evaluation calls as well.
The run with the actual reference base/fallback also passes both checkers:
5,230,094 generated / 5,230,100 raw steps / 75,759,622 bytes. Its forcing
hypothesis remains explicit.

Optimized export of the same native input yields **4,171,445 steps /
56,189,107 bytes**, also accepted by both checkers (5,223,106 generated calls).
Report: `build/four-color/typed-fan-461-optimized-v1/summary.json`.

Reports: `build/four-color/typed-fan-comparison-v1/comparison.json`,
`typed-fan-461-{native,legacy,fallback}-v1`. Large artifacts are removed after
checking. No full-theorem cost estimate is inferred from this subtree.

## Verification and next consumer

```
make -j2 check-four-color-typed-splits
python3 prover/four-color/experiment/presentation-replay.py \
  --fan-line 461 --output build/four-color/NEW-TYPED-FAN
python3 prover/four-color/experiment/presentation-replay.py \
  --fan-line 461 --reference-base --output build/four-color/NEW-FALLBACK
```

Tests check 183 ground cases (all constructor/location/order combinations,
strict range endpoints, bad specifications and normalization), both orders of
scoped refinements with and without fallback, and 14 rejected corrupted
refinements. Both native and legacy backends and both independent checkers run.
Parser tests exercise a real fallback pattern and reject escaped/forward labels
and unavailable fan positions. Existing quiz/bound/hubcap/presentation regressions
also pass. Logs: `typed-fan-regressions.log`, `typed-split-final-tests.log`.

Next obligations:

1. Diagnose the open local-bound witness at line 288 and audit leaf proposal
   coverage with bounded resources. Do not weaken terminal checks.
2. Connect full parsed label scope to proof generation. Use bounded component
   recordings/retention and actual component facts; avoid a giant monolithic
   evaluation with ever-growing theorem caches. Preserve the fallback bases.
3. Check all presentation commands and their terminal prerequisites, report
   exact coverage and total costs. U6 and the global mathematical interfaces
   remain separate proof obligations.

The native fact adapter and corruption tests worked without new runtime
unfolding. The remaining friction is now explicit leaf-search coverage, rather
than expression matching or semantic component transport.


## Inner-root coverage milestone

Same line-286 input and binary, fresh recordings; both checkers pass:

| Export | Generated calls | Exported steps | Bytes |
|---|---:|---:|---:|
| Legacy, raw | 17,603,433 | 17,603,439 | 240,236,946 |
| Native, raw | 4,783,487 | 4,783,493 | 69,681,011 |
| Native, dependency-pruned | 4,783,487 | 3,898,228 | 51,595,071 |

Raw bytes decrease 71%. Native raw generation/export uses 4.17 CPU s,
551,608 KiB peak RSS and 3,499,205 theorem slots. Runtime unfolding remains zero.
The new match locations add no schemas: inventories remain 189 native / 186
legacy. The native run with the original broader base also passes, preserving
its forcing hypothesis: 4,787,098 calls / 69,737,043 raw bytes.

Within native generation, six local-bound inductions cost 4,477,476 calls.
Across the whole run, source structure costs 1,181,565 calls and source quizzes
96,672; these overlap generation rather than add to it. Scoped checks cost 52,270; the weighted cover 7,007;
alignment 2,885; the remaining map/count/score transports 354. Reports contain
the preparation and other bookkeeping categories separately.

Enabling inner roots without source-sharing priority initially inflated the
older line-461 benchmark. Keeping old-root matches first restores its exact
input hash and eight source graphs. The retained change costs only 1,751 more
generated/exported calls and 30,068 bytes there (0.034% calls): 5,224,857 generated,
5,224,863 raw steps, 75,683,719 bytes. It does not claim a speed improvement on
that already-covered input.

Reports: `build/four-color/inner-root-comparison.json`,
`inner-root-fan286-{final-raw,final-legacy,stable,reference-base}/summary.json`,
and `inner-root-fan461-stable/summary.json`. All large proof/dump artifacts were
removed after checking. Regression logs: `inner-root-regressions.log` and
`inner-root-final-match-tests.log`. Reproduce:

```
python3 prover/four-color/experiment/presentation-replay.py \
  --fan-line 286 --output build/four-color/NEW-INNER-ROOT
```

The useful workflow improvement was the component-specific rejection diagnostic:
it immediately separated the weighted-cover producer bug from quiz matching.
The remaining friction is coverage discovery: a host witness audit must stay
separate from independently checked scoped proof assembly and its costs.

## Complete explicit Reducible-leaf coverage

All **480 explicit `Reducible` leaves in `present7.v` now pass both checkers**,
under the same fixed experimental schemas. This covers these terminals, not the
local premises of every Hubcap or the enclosing presentation/Similar assembly.
There are still no per-leaf assumptions. No mathematical definitions, schemas,
kernel or ordinary axioms changed for this milestone.

The 58 previously open leaves have bounded, nonsingleton degree intervals.
The reference's `fitqzp`/`red_popqzp` uses top-degree cases and recursive lower
cases. Our producer instead uses the already checked complementary split rule:
find a legal bounded range, close both exact branches by quiz matches, and
assemble their original part. The first-child base, sibling labels and fallback
remain exactly those of the scoped split interface. It never substitutes a top
arity for an unknown degree without proving the other branch.

`typed-presentation-input.py:RangeMatchSearch` plans before generating kernel
work. It caches exact-match proposals by degree box and plans by typed part.
It tests bounded splits for two immediately closed children first. Unsuccessful
probes produce no kernel operations or certificate nodes. The search has an
explicit state budget; exhaustion or an uncovered branch fails rather than
publishing a terminal fact. All 480 leaves need only **648 distinct box probes**:
422 direct matches, 58 three-node proofs. Three nodes is minimal among split
trees for a leaf with no direct match in the supported matcher; this is not a
claim of optimality over all possible mathematical arguments.

Examples:

- Line 50 splits spoke 6 into degrees 5 and 6, matching cf025 and cf028.
- Line 4539 splits fan1[7] into degrees 5 and 6, matching cf002 and cf004.
  Blindly splitting earlier spokes first produces 229 nodes; lookahead uses 3.

For generated refinements, the producer selects the existing flat rule when
both child boxes and the first child's base exactly equal the flat interval
splits. Otherwise it retains the typed rule (including newly exposed fan
positions and reference-base fallback). The kernel independently checks these
endpoints. `--typed-ranges` retains the comparison path.

| Line 4539, native | Nodes | Generated | Exported | Bytes |
|---|---:|---:|---:|---:|
| First available range, raw | 229 | 2,496,633 | 2,496,639 | 33,561,218 |
| Lookahead, raw | 3 | 301,520 | 301,526 | 3,878,147 |
| Lookahead, pruned | 3 | 301,520 | 220,216 | 2,246,676 |

The naive/optimized comparison proves the same part using different valid
witness trees and different sets of configuration-exclusion premises. Every
selected configuration must ultimately be excluded. It is not a byte-identical
challenge comparison. The same three-node input with the legacy backend costs
1,192,075 generated calls / 15,114,351 raw bytes.
Flat refinement saves another 4,903 calls versus typed refinement at line 4539,
and 5,849 calls at line 50. Source-independent mathematical assumptions are
unchanged. Preparation/source verification is included in these totals.

### Bounded survey and source sharing

`experiment/reducible-survey.py` checks all leaves in fresh batches (eight by
default), removing each dump/proof immediately after both checkers pass. It
compares the fixed assumption inventories across batches. Full reports retain
exact reference lines, input hashes, costs, memory and checker results. The
recording limit is 1.5 GiB address space, 30 seconds per subprocess, 1 GiB per
output file. `--limit` and `--batch-size` bound an exploratory run.

The default groups independent leaves by their actual serialized source-map
data, including reflection and contract data. It greedily minimizes new sources
per batch, then favors overlap and frequently needed sources. This is only a
producer heuristic: mathematical sharing still uses actual kernel nodes and
verified theorems. `--reference-order` is the original comparison order.

| All 480 leaves, raw batches of eight | Reference order | Shared sources |
|---|---:|---:|
| Generated calls | 89,168,805 | 54,044,710 |
| Exported steps | 89,169,165 | 54,045,070 |
| Certificate bytes | 1,189,847,409 | 716,553,829 |
| Source-map checks | 436 | 217 |
| Source-structure calls (included above) | 74,520,875 | 42,032,520 |
| Generation/export CPU seconds | 65.82 | 30.87 |
| Peak RSS (KiB) | 279,376 | 299,116 |
| Maximum theorem slots | 1,844,939 | 2,074,055 |

Every batch input hash was reconstructed and compared: the two runs contain
exactly the same 480 serialized leaf cases, only regrouped/reordered. Certificate
bytes fall 40%; memory/slots rise modestly. Runtime unfolding is zero throughout.
These totals include repeated source and recipe preparation between fresh
batches. They are **not** a full-unavoidability or full-4CT size forecast.

The 58 range leaves also pass with their original broader reference bases;
the forcing hypotheses remain explicit (16,894,665 raw steps / 226,481,695 bytes
in reference-order batches). Tests cover both backends, both split representations,
base fallback, cache reuse, budget failure, grouping and 17 rejected refinements
or covers. The previously covered line-286 subtree has identical input, dump,
proof hashes and kernel-call counts after this producer refactor.

```
python3 prover/four-color/experiment/reducible-survey.py \
  --output build/four-color/NEW-REDUCIBLE-SURVEY
# Only the 58 range-cover cases, retaining reference forcing premises:
python3 prover/four-color/experiment/reducible-survey.py \
  --only-ranges --reference-base --output build/four-color/NEW-RANGES
```

Reports: `build/four-color/range-leaf-comparison.json`,
`reducible-leaves-{native,shared}/summary.json`,
`range-leaves-reference-base/summary.json`, and
`range-leaf4539-{naive,flat,legacy,pruned}/summary.json`.
Regression log: `range-cover-tests-final.log`. Large artifacts are gone;
workspace remains about 2.3 GB.

The useful workflow distinction was planning versus certification: lookahead
eliminates unnecessary proof work before it exists, while native certificates
still validate every chosen branch. Component profiles then exposed repeated
source-map proofs as the next substantial cost; grouping reduced it without
altering the prover or introducing more mathematical machinery.
