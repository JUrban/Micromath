# Linear integer arithmetic

`build-lia-challenge` translates an SMT-LIB QF_LIA statement into a Micromath
challenge. `prove-lia` proves its integer conflicts, asks CaDiCaL for an LRAT
refutation of the Boolean abstraction, and exports a single `.ump` certificate.
The ordinary checker replays the entire proof.

From the repository root:

```sh
make build-axioms smt/build-lia-challenge smt/prove-lia print-dump check-solution
mkdir -p build/lia-example
./build-axioms --fragment finitary build/lia-example/axioms.umd
./smt/build-lia-challenge build/lia-example/axioms.umd \
    smt/examples/lia.smt2 build/lia-example/challenge.umd
./print-dump --smt build/lia-example/challenge.umd
./smt/prove-lia build/lia-example/challenge.umd smt/examples/lia.sexp \
    build/lia-example/solution.ump
./check-solution build/lia-example/challenge.umd build/lia-example/solution.ump
```

The last command prints `challenge proven`. The prover needs GMP and a CaDiCaL
build with LRAT support. It uses `sat/cadical/build/cadical`, then `cadical` on
`PATH`; `--cadical PATH` selects another build. Neither the challenge builder
nor the checker links GMP.

## Statements and saved theories

The supported subset has zero-argument `Int` and `Bool` declarations, integer
numerals, linear `+`, `-`, `*`, comparisons `<`, `<=`, `>`, `>=`, equality,
`distinct`, Boolean connectives, `ite`, and SMT `let`. N-ary operations become
binary expression trees; the SAT encoding preserves asserted clauses and packs
unshared AND/OR chains into one definition, as described in [LRA.md](LRA.md).
Multiplication requires at most one nonconstant operand. Decimal
literals, `/`, `div`, `mod`, quantifiers, uninterpreted functions and incremental
commands are unsupported.

Integer inputs use balanced projections of X and Y followed by `toInt`;
Boolean inputs use `roundBool`. All integer arithmetic definitions are loaded
before the problem-specific definitions. Arithmetic operations and comparisons
use infix notation; the SMT printer preset also recognizes numeral expressions.

The challenge negates the **original source assertions** and stores only their
source-variable mappings, not SAT encoding metadata. The prover reconstructs
its temporary SAT state from the expressions. Tseitin clauses and
arithmetic equality/`ite` bridges are proved, never added as axioms. A producer's
`cnf` section cannot replace the source statement.

The builder accepts bare finitary axioms or a saved developed integer theory.
The prover fetches available named lemmas and proves missing ones. It does not
load rational definitions or rational proofs. To keep the developed theory:

```sh
./smt/prove-lia build/lia-example/challenge.umd smt/examples/lia.sexp \
    build/lia-example/solution.ump --save build/lia-example/developed.umd
./smt/build-lia-challenge build/lia-example/developed.umd \
    smt/examples/lia.smt2 build/lia-example/next.umd
```

`--raw` streams executed proof steps without dependency pruning. A `.zst`
output uses external `zstd`; `--zstd-level N` selects levels 1–19 (default 19).
Proof output may be `-`. The challenge builder accepts `-` for either input or
its output, with the same restrictions as the LRA builder. Both programs
support `-h` and `--help`.

For large proofs, use `--raw` and pipe stdout directly to the checker:

```sh
set -o pipefail
./smt/prove-lia build/lia-example/challenge.umd smt/examples/lia.sexp - --raw |
    ./check-solution build/lia-example/challenge.umd -
```

This avoids buffering the proof for dependency pruning and does not create a
proof file. Both processes must exit successfully and the checker must print
`challenge proven`. The prover still retains its live terms, definitions,
lemmas, and clause data; `--raw` does not bound those structures' memory use.
During arithmetic reconstruction, unused temporary definitions are collected
between conflicts, with a batch allowance of 262,144 new symbols to preserve
sharing across nearby cuts. Source terms and needed certificate witnesses are
explicit roots until reconstruction finishes. Collection releases empty symbol
metadata pages and rebuilds the definition index after freeing its old table,
so neither discarded expression metadata nor two simultaneous indexes need
accumulate in memory.

## Conflict witnesses

A certificate can contain one bare `conflict-lia`, as in the example, or use
the version-2 envelope:

```lisp
(primo-conflicts
  (version 2)
  (logic QF_LIA)
  (signature (declare-fun x () Int) (declare-fun y () Int))
  (cnf)
  (conflicts
    (conflict-lia
      (premises
        (a (<= (+ (* 3 x) (* 2 y)) 4))
        (b (<= 1 y))
        (c (<= 1 (* 2 x))))
      (proof
        (cut upper 3 (a 1) (b 2))
        (cut lower 2 (c 1))
        (cut impossible 1 (upper 1) (lower 1))
        (contradiction impossible)))))
```

Names are local to one conflict. A cut has the form
`(cut NAME DIVISOR (REFERENCE WEIGHT) ...)`. References must name earlier
premises or cuts. Weights are nonnegative integer literals, with at least one
nonzero weight; the divisor is a positive integer literal.

Premises are binary inequalities, optionally negated. Each is oriented as
`L <= R`; a strict comparison becomes `L + 1 <= R`. The weighted sum is
collected into `sum(ai*xi) <= B`. Every `ai` must be divisible by the divisor
`d`. The cut concludes `sum((ai/d)*xi) <= floor(B/d)`. This uses floor rounding
also for negative bounds: `-2*x <= -1` gives `-x <= -1`, not `-x <= 0`.

The final `(contradiction NAME)` must reference an inequality whose variables
cancel and whose bound is impossible. It can reference a premise directly.
The exported global clause negates the original premises; local cuts never
become extra assumptions.

In the example, `a + 2*b` gives `3*x <= 2`, hence `x <= 0`. The second cut gives
`-x <= -1`. Their sum is `0 <= -1`. Its real relaxation is satisfiable, so this
example exercises integer rounding rather than just linear cancellation.

## Kernel proofs and cost

LRAT dependency planning selects the source clauses, gate clauses and theory
conflicts that need kernel proofs, as described in [LRA.md](LRA.md). The report
shows used/total counts. Unused conflicts are still parsed and validated, but
their kernel derivations are skipped.
The unused certificate CNF is scanned without retaining its syntax tree,
as in LRA; the original source challenge and theory witnesses are preserved.

Premise extraction visits the conflict's conjunction tree once. Internal nodes
keep the checked form `G = G && subtree`; prepared projection lemmas produce
`G => literal` directly at leaves. Both children share their parameter packing,
and the constant-truth substitution is prepared once for the whole guard.
Thus extracting all premises takes linear kernel work, without separately
walking a path from the root for every literal. One- and two-premise conflicts
use direct assumption/projection proofs.

Strict integer premises use the prepared equality `a < b = (a + 1 <= b)`.
Each instantiated comparison equality is retained across conflicts, with the
public comparison names restored during preparation. It is stored in reverse
orientation so a guarded premise can be converted by one kernel substitution
(plus any needed reflexivity steps). These exact equalities share the source
comparison cache, whose entries live until reconstruction ends; they do not
add named proof metadata or depend on a particular conflict's assumptions.

GMP computes candidate coefficients and floor quotients. Those computations
are not trusted: the prover establishes each weighted identity by exact kernel
equality reasoning, using the same balanced collector as LRA. It adds the
negation of the requested expression and proves that the residual cancels.
Directly matching expressions take a shorter path.

Completed unconditional normalization equalities are reused across conflicts
in a 64-entry least-recently-used cache. Only equalities requiring arithmetic
normalization are stored; reflexivity and cheap syntactic matches bypass it.
Retained proofs keep their expression definitions alive across collection,
and callers receive independent checked copies so eviction cannot invalidate
an outstanding result. The cache is released when reconstruction ends and
does not add named proof metadata. `LIA normalization cache` reports hits,
proofs, evictions and occupancy. Set `MICROMATH_LIA_NORMALIZATION_CACHE=0` to
disable it for comparison; this entry limit does not restrict expression size.

Before summation, the LIA reconstructor contracts paths of difference bounds
`a <= b + k` that have the same certificate weight. Each source conversion is
proved by an exact equality, cached independently of the conflict guard. Paths
are composed backward from their terminal bound: zero-offset runs use one
prepared transitivity lemma, and shifted edges use a fused translation and
transitivity lemma. Numeric terminal bounds stay numerals by adding only the
offsets. The completed path is scaled once. Branches, cycles, unequal weights,
and non-difference bounds retain general reconstruction; zero is kept as a
path endpoint. The final cut identity is still proved exactly.

The planner sorts endpoints within coefficient groups and uses linear space.
Bulk lemmas are cached by run length, with no fixed path-length limit. The
conditioned inequalities remain implications under the conflict guard, so no
conversion to a second conditional representation is needed. The `LIA chains`
report counts bounds before/after contraction and the kernel cost of conversion
and joining, including first-use lemma preparation. Set `MICROMATH_LIA_CHAINS=0`
to disable this preprocessing for comparison.

The reusable integer lemmas establish addition and natural scaling of
inequalities, discreteness `a < b => a + 1 <= b`, and the rounding rule. For a
cut, the prover checks a concrete numeral inequality `B < (q+1)*d`. If `E > q`,
discreteness and monotonicity imply `(q+1)*d <= E*d <= B`, a contradiction.
There is no division axiom or integer-division definition.

For sufficiently large divisors, the threshold proof can retain a few leading
binary digits of `d`, obtaining `d0 <= d`. If `B < (q+1)*d0`, it proves this
cheaper product and transports the inequality by monotonicity, without
evaluating `(q+1)*d`. The floor witness and the resulting cut are unchanged.
Both the lower bound and the strict threshold are kernel-checked. Automatic
selection currently requires at least 1024 divisor bits, `1 <= q <= 15`, and
a non-power-of-two multiplier `q+1`; otherwise exact evaluation is used.
Tight thresholds that cannot be separated also use the exact fallback.
`MICROMATH_LIA_ROUNDING=0` disables the shortcut; `=1` tries it on eligible
divisors from 32 bits for comparative measurements. Larger proof preparation
costs make forced use slower on some small examples.

The example exports **269,348 steps / 2,665,879 bytes** from bare finitary
axioms. Starting from an independently saved `ordered-ring` integer theory
exports **15,402 steps / 207,841 bytes**. Rebuilding its challenge from the
saved LIA-developed theory exports
**5,307 steps / 74,793 bytes**. A 32-variable cancellation test using that theory
exports **55,528 steps / 774,824 bytes**. Counts include the final SAT proof;
they can change as library proofs improve.

`prove-lia` reports generated kernel calls for library preparation, source
conversion, integer-conflict checking (with conflict/cut counts), and SAT
checking. The final line gives generated and exported totals. `make check-lia`
tests universal helper laws, independent replay, saved theory reuse, negative
rounding, strict comparisons, equality/`ite`, cancellation stress and malformed
witness rejection. LRA and LIA share the parser, Boolean conversion, balanced
collector, sparse polynomial planner, and SAT/export driver.
