# Defined flip programs and compiled transition equations

2026-11-20. Stage 3's **generated equations** are now replaced. The ordinary
proofs of two generic induction interfaces and the whole-trace semantic bridge
are still pending. This is an assumption-based computation, not an
ordinary-theory configuration-exclusion theorem.

## Representation and semantics

[Definitions](../../definitions/four-color/flips.c) introduce no assumptions.
A program is a balanced four-row tuple. Each row contains
`(output, (self, nextProgram))`. The rows correspond to edge differences
1, 2, 3 and the default/invalid case. Output zero means copy the input letter;
therefore the identity program preserves arbitrary list elements, not just
color labels. A true `self` bit keeps the current program. Otherwise the next
program is used. Self-loops do not require circular symbol definitions.

`colorProgramRun(word, program)` is an indexed function graph. Its domain is
`listLength(word)`. Its value at index i is the emitted letter after ordinary
natural recursion has advanced the program through the first i letters of
`toList(word)`. This uses only finitary definitions, including natural recursion.
A partial suffix need not be a closed trace; it is never passed through
`toTrace`.

The flip compiler constructs finite programs indexed by direction, palette and
remaining mask. Only an active nonzero letter advances the mask. Invalid
letters are preserved and do not advance it. Once the mask is exhausted,
direction is irrelevant and the six zero-fixing edge palettes share their
terminal programs. This does not change the 24 vertex palettes used by the
observer interface.

The existing raw `X` identity-tail optimization is retained deliberately.
It is not globally identified with `toList(X)`. An identity program returns
`toList(X)`; its replacement by `X` is justified **under cons** using the new
ordinary list theorem:

```
listCons(a, toList(l)) = listCons(a, l)
```

The transition compiler preserves the exact constructor/output nodes expected
by the old block evaluator. Actual list evaluation and predecessor-goodness
transport need no new conversions.

## What is proved and what is admitted

The [prover](flips.c) contains no admissions. Its callers provide two exact
kernel equations, validated against endpoints built by the definition module:

```
run(cons(a,l), p) = cons(emit(p,a), run(l, advance(p,a)))
run(l, identityProgram) = toList(l)
```

The three arguments of the first equation use `X=(a,l), Y=p`. The isolated
experiment still admits these two **generic** equations, with inventory labels
`program-run-cons` and `program-run-identity`. Their proofs require the ordinary
finite-recursion/indexing argument and are postponed, following the user's
instruction to prioritize generated interfaces over harder mathematical work.

The empty law `run(0,p)=0` is proved from the function-graph definition and
`list-length-empty`/empty image, through the named getter
`four-color.color-program-empty.v1`. It is not admitted. The list normalization
law above is also proved in the ordinary list library.

All per-state empty/cons equations are kernel derivations from these interfaces,
finite ordinal comparisons, pair projections and list normalization. There are
no per-state `flip-empty` or `flip-cons` assumptions on the production edge
path. Legacy comparison is available with `--admitted-flips`; the old vertex
experiment and non-tail-sharing path retain their old admitted interfaces.

Still open: the two induction proofs; normalization/trace-entry characterizations
as published interfaces; the relation between these programs and the semantic
`traceFlip`/`tracePalette` definitions on accepted whole traces. The sufficient
flip-cover laws continue to be experimental assumptions, so this change does
not discharge that semantic bridge by implication.

## Economical generation

Thirty shared patterns cover input letter, output letter, and successor kind
(next program, self, identity tail). Each pattern uses a symbolic table with
one specified row. On specialization, reconstructing that table produces the
**same interned node** as the concrete program. No pair eta for arbitrary
objects is assumed.

The output is prepared directly as the raw application equation consumed by
SUB2. The four transitions of one program share one template-instantiation
scope, so tuple projections and reconstruction are not repeated. Per-program
constant laws are also shared. Re-requesting every generated law costs zero
kernel calls. Scratch intermediates are released; the compiled interface laws
are retained for the existing block recipes.

For the same cf219 witness, progressively improving the compiler gave:

| Specialization strategy | Generated flip-schema calls |
|---|---:|
| Direct equation rewriting | 2,513,878 |
| Shared symbolic transition patterns | 1,436,718 |
| Raw application patterns, including identity tails | 492,436 |
| Shared instantiation across all four letters | **301,341** |

These figures exclude common preparation. They do not measure concrete flips.
The last batching change saves generated work already removed by export, but
also reduces construction work without increasing the certificate.

## Complete cf219 comparison

Same witness, target selection, layout `5,3,2,1,1,1,1`, SAT input and options.
The control uses proved counts and `--admitted-flips`. Both independent checks
pass for both variants.

| Measure | Per-state flip assumptions | Defined programs, two generic interfaces |
|---|---:|---:|
| Experimental assumptions | 65,616 | **52,163** |
| Generated kernel calls | 4,430,564 | **4,765,771** |
| Exported steps | 3,644,090 | **3,814,874** |
| Certificate bytes | 54,607,720 | **57,081,923** |
| Peak theorem slots | 1,088,616 | **1,133,026** |
| Generation/export wall seconds | 3.28 | **3.60** |
| Peak RSS, KiB | 740,080 | **876,424** |

Thus 13,455 per-state assumptions are replaced by derived equations and two
explicit generic assumptions, for 4.7% more exported steps and 4.5% more bytes.
The new preparation separates into:

* **7,370 calls:** shared list/interface/pattern preparation;
* **26,750 calls:** finite-program constant-law preparation;
* **301,341 calls:** all requested state equations;
* **zero calls:** a second request for every equation.

Concrete count replay remains 79,615 calls and concrete flip replay remains
1,035,062 calls, including their existing block preparation. Minor differences
in later shared Boolean preparation account for the small difference between
the added preparation and total-call increase.

Reports: `build/four-color/flip-control-cf219/summary.json` and
`build/four-color/flip-measured-cf219/summary.json`. Large certificates and dumps
are removed automatically after checking.

## Verification and reproduction

```
make check-four-color-flip-schemas
make check-four-color-scans check-four-color-flips check-four-color-finitary
make check-lists

python3 prover/four-color/experiment/diagram-replay.py \
  --witness build/four-color/scans-current/cf219.witness \
  --block-layout 5,3,2,1,1,1,1 \
  --output build/four-color/NEW-RUN
```

Add `--admitted-flips` for the control. See [CountScans.md](CountScans.md) for
regenerating the retained witness.

The standalone schema regression checks all six palettes, all masks up to eight
bits, all four letters, empty words, and selected fourteen-bit masks. Expected
transitions are computed independently of the compiler's successor array.
All cons equations quantify over arbitrary tails, so they include nonclosed
suffixes and non-list inputs. The largest run has **4,614 states / 23,070
schemas**, 1,131,771 generated calls, 687,572 exported steps, 9,497,808 bytes,
283,213 slots and about 0.38 seconds. Its preparation includes the existing
counter/list foundation, much of which is pruned from this standalone proof.
Both checkers pass. The ordinary list suite now has 45 challenges, each checked
fresh, by continuation, and by saved-result reuse.

The existing flip regressions also pass, including rejection of wrong
predecessors, incorrect counts, incomplete matching covers, invalid palettes
and future dependencies. No kernel, standard axioms or independent checker was
modified.

Workflow lesson: specialize the final raw application shape and share tuple
substitutions, rather than repeatedly deriving canonical equalities. The
exhaustive schema test also caught the raw-identity endpoint exception before
it could be mistaken for a normalization theorem.
