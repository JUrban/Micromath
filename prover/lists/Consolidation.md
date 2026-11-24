# Lists, finite functions and bounded sequences

Completed 2026-11-18. All new results use finitary axioms. Kernel, axioms,
implementations/ and Mathematics.md were not changed.

## Dependency layout

1. `prover/sets/finite-functions.inc`, included by the cardinal library, proves
   function/domain equipotence, equal graph/domain cardinalities, finite
   function/range facts, and finite image cardinality bounds. This layer has no
   list dependency. `cardinal_truth` exposes named laws to other libraries.
2. `prover/lists/finite.inc` specializes those results to `toList(X)`. Finite-set
   enumeration uses the bijection with `card(X)` already provided by cardinal
   theory. Its inverse orientation is a list because the domain is natural.
   There is no second choice enumeration. Lists characterize finite sets by
   their images. Jordan's walk-vertex finiteness now uses `list-image-finite`.
3. `prover/lists/sequences.inc` proves bounded predicate induction once, and
   derives arbitrary-graph predicate propagation and equality propagation.
   The two old Jordan statements are adapters. `list-index-induction`
   specializes the bound to normalized list length. The general sequence
   results deliberately require neither graph validity nor an ambient universe.
4. `list-concat-image` proves the general range-union equation.
   `list-snoc-image` is now a specialization using singleton image.

The existing function interface still handles evaluation and extensionality.
List concatenation and normalization keep their original definitions.

## Interface fixes

Witness evaluation for a chosen enumeration temporarily folds function,
injectivity, domain and image. These folds do not register global recipe
constructors. Registering them globally made unrelated old graph recipes depend
on whether enumeration was prepared first. The folds are limited to existential
introduction/elimination; ordinary function callers keep their established
interface. The test sequence builds enumeration before list-image finiteness,
and tests both again from fresh axioms.

The natural-cardinality recipe preserves the public `card` application and
aligns older loaded recipe results to that same interface. Selected older
bijection helpers align the middle formula of composition when a named and
expanded function view meet.

## Verification and measured costs

- All 41 list/sequence challenges: fresh, continuation and saved-result reuse,
  with independent checking, definition-only construction, standard streams,
  and finitary-only symbol checks (`tests/test-lists.py`).
- All 72 implemented cardinality challenges pass their regression, including
  independent checking and saved-result reuse. All 74 statement builders pass
  definition-only checks. Source search and the accessibility-package regression
  also pass.
- Six new cardinal interfaces: fresh, continuation and saved-result reuse,
  independently checked (`finite-functions-final/report.json`).
- `jordan-curve-access`: reuses the earlier saved state and independently checks
  a fresh rebuild of its full dependency chain (`accessibility-consolidation`).

Selected unchanged consumers, same starting axioms and order:

| Consumer | Before exported | After exported | Before generated | After generated |
|---|---:|---:|---:|---:|
| Walk vertices finite | 342,452 | 339,117 | 575,919 | 565,189 |
| Finite sequence constant, after walk finiteness | 8,660 | 12,304 | 12,575 | 18,927 |
| Finite predicate chain, after sequence constant | 4,979 | 3,308 | 7,487 | 5,191 |
| Snoc image, fresh finitary | 206,978 | 208,416 | 304,137 | 303,141 |

Shared induction adds 1,973 exported steps across the two sequence consumers;
its binder interface is more general and now reusable outside topology. The
range generalization adds 1,438 exported steps to a fresh snoc proof, while
slightly reducing generated calls. These are abstraction tradeoffs, not claimed
certificate savings. Graph/list finiteness removes repeated domain bookkeeping.

Fresh accessibility changes from 3,489,476 exported / 6,425,796 generated calls
to 3,493,444 / 6,430,730. The certificate is 35,827,277 bytes. This is the full
chain including prior geometry and arithmetic; the net increase is about 0.11%
in exported steps. Saved-result reuse exports four steps.

Reports live under managed `build/proof-dev/`; retention may compact or retire
old artifacts. The old/new consumer reports are `finite-consolidation-before`
and `finite-consolidation-after3`; snoc's original baseline is
`list-consolidation-before`. Regenerate the full list checks with
`make check-lists`, and cardinal checks with `make check-cardinal-proofs`.
