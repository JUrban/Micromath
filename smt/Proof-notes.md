# SMT proof implementation and measurements

For the end-to-end proving workflow, see [README.md](README.md).
This document covers the congruence backends, proof costs, and optimization history.
Run commands from the repository root.

## Complete proof measurements

Measured with the bundled CaDiCaL, including all preparation:

| Original challenge | Kernel steps | Exported steps | Bytes |
| --- | ---: | ---: | ---: |
| example | 4,271 | 2,047 | 17,238 |
| branching | 8,116 | 3,847 | 35,078 |
| cejtin | 8,122 | 3,555 | 31,621 |

For `cejtin`, the reported executed-work categories are:

| Category | Kernel steps | Contents |
| --- | ---: | --- |
| Library preparation | 6,744 | Equality metadata, SAT helpers, and generic templates derived on first use |
| CC checking | 288 | Source term setup, source-function lemmas, and the two conflict proofs |
| SAT checking | 1,090 | Atom/clause setup, global-clause registration, five RUP additions, and the final challenge conclusion |

These categories sum to 8,122. Library preparation is classified by what is
being proved, not when it happens: generic templates first derived inside a
CC or SAT operation are charged to the library. Nested template builds are
counted once. A template fixed to a source function is problem-specific and
stays under CC; generic library lemmas it needs are still accounted separately.
Only needed templates are prepared, so library cost can vary between problems.

The counts cover kernel proof generation, not parser or union-find runtime.
The exported total follows certificate slicing; it is not split by category.
The shared LRAT engine returns structured counters to its caller rather than
printing them itself. `smt/prove-lrat` shows the summary above; `sat/prove-lrat`
retains its detailed hint and disjunction counters.

## Congruence backends

`smt/prove-conflicts AXIOMS.umd INPUT.primo CONFLICTS.umd PROOF.ump` builds
and proves a separate challenge containing only the global conflict clauses.
It is useful for comparing congruence methods independently of LRAT replay.
For example:

```sh
./smt/prove-conflicts build/smt-example/axioms.umd smt/branching.primo build/smt-example/conflicts.umd build/smt-example/conflicts.ump
./check-solution build/smt-example/conflicts.umd build/smt-example/conflicts.ump
```

The four modes separate the representation of Boolean implication from the
method used for congruence propagation:

- `--eq-meet` (default): `guard = and(guard,eq(a,b))` throughout equality reasoning.
- `--eq`: the equivalent `true = implies(guard,eq(a,b))` representation.
- `--ite-meet`: meet-form assumptions and final Boolean result, with
  `ite(guard,a,b)=b` throughout the congruence explanation.
- `--ite`: the same ite explanation, with implication-form boundaries.

The meet form is the Boolean order `A <= B`, encoded directly as the kernel
triple `A = and A B`. It is equivalent to `true = implies A B` for arbitrary
Boolean values, without requiring either operand to be rounded. Its native
composition follows `A = A & B = A & (B & C) = (A & B) & C = A & C`.
Reusable equality laws are converted during preparation, not at every edge.

Both ite modes import each assumption once and retain their selection
equations through symmetry, transitivity, tuple construction and function
application. Only the final contradiction needs an equality predicate.
The ite boundary still needs a rounded guard: the SMT guards are conjunctions
of equality/disequality propositions. A meet encoding alone would not justify
silently replacing an arbitrary guard by its rounded value. Neither
congruence method assumes propagation in the body argument of `let`.

Union-find and its explanation forest are separate. Congruence edges record
proofs of their argument equalities before merging the applications; this
prevents a cyclic equality from justifying itself. Unused explanation nodes
are pruned, repeated explanations are shared, and unchanged tuple branches
need no reflexivity derivation. Shared kernel proof recipes prepare general
lemmas once. Each used source function has its own equality-congruence or
ite-propagation lemma: its definition is unfolded during preparation only,
while subsequent instances keep the function named. Assumption extraction
uses conjunction projection immediately and shares prefixes for wider guards.
A reversed chain is composed in the cheaper direction before reversing the
whole result. `--no-recipes` disables those recipes for comparisons; `--raw`
disables final certificate slicing. Output paths are ordinary files.

[`cyclic.primo`](cyclic.primo) tests `c=f(c)` together with `f(f(f(c)))!=c`.
The proof uses successive congruences and transitivity, not just a single
function-congruence step. Regression tests replay all four modes with the
independent `check-solution`, including reversed equalities, repeated
assumptions, wide tuples, cycles, and stronger foundations.

## Measurements

Run `python3 tests/smt/benchmark-proofs.py --large` after `make`. Every measured
certificate is independently replayed. Counts below include setup and the
first derivation of shared lemmas; bytes are uncompressed `.ump` sizes.
The workloads use distinct terms/guards for independent conflicts.

| Workload | Backend | Executed kernel steps | Exported steps | Bytes |
| --- | --- | ---: | ---: | ---: |
| 1,000 small conflicts | eq | 129,295 | 86,934 | 984,824 |
| 1,000 small conflicts | eq-meet | 72,088 | 59,794 | 703,947 |
| 1,000 small conflicts | ite | 235,258 | 178,071 | 2,219,463 |
| 1,000 small conflicts | ite-meet | 198,350 | 159,081 | 1,957,519 |
| 128 arguments, all changed | eq | 30,907 | 19,089 | 176,626 |
| 128 arguments, all changed | eq-meet | 14,790 | 11,154 | 104,462 |
| 128 arguments, all changed | ite | 30,159 | 19,787 | 186,453 |
| 128 arguments, all changed | ite-meet | 19,984 | 15,535 | 147,013 |
| Cyclic chain, depth 128 | eq | 26,225 | 15,832 | 147,145 |
| Cyclic chain, depth 128 | eq-meet | 12,094 | 8,259 | 76,675 |
| Cyclic chain, depth 128 | ite | 14,306 | 10,063 | 93,876 |
| Cyclic chain, depth 128 | ite-meet | 14,361 | 10,054 | 93,792 |

A small conflict is exactly `a_i=b_i, f(a_i)!=f(b_i)`, with distinct `a_i,b_i`
and a shared unary `f`. It has one congruence edge and no transitivity.
The following changes were measured successively on 1,000 such conflicts:

| Change | Eq exported steps | Ite exported steps |
| --- | ---: | ---: |
| Initial implementation | 244,910 | 470,194 |
| Instantiate immediate conjunction projections | 170,922 | 423,206 |
| Prepare congruence for each named function | 146,936 | 402,259 |
| Close complementary implications directly | 84,921 | 342,047 |
| Share ite boundary laws and consume them with native substitution | 79,924 | 170,068 |
| Native implication composition | 74,934 | 170,068 |
| Meet representation (`eq-meet` / `ite-meet`) | 63,747 | 153,075 |
| Consume premises during shared-lemma instantiation (meet modes) | 45,794 | 146,081 |
| Export balanced disjunction clauses for RUP (meet modes) | 59,794 | 159,081 |

The direct refutation uses `(C -> P) && (C -> !P) = !C`, avoiding an
intermediate `C -> false`. Its theorem is stored with the conjunction as the
outer application, so the two proved premises can feed a single kernel
substitution. Conjoining implications uses the same technique. Ite entry
and exit also use shared schemas, without changing representations during
congruence propagation.

Sharing extraction paths and reversing complete chains improve the other
workloads: arity 128 originally needed 32,546 / 31,794 exported steps
(eq / ite), and the cyclic depth-128 case needed 25,624 / 16,922.

Shared recipes now accept proved applications `out=f(x,y)` as substitutions
while instantiating their template subterms. Each use is checked by ordinary
kernel substitution; no new rule or axiom is introduced. For example, the
shared function lemma is prepared in the form

```
H = H && eq(f(a,data), f(b,data)), where H = C && eq(a,b).
```

Supplying `C = C && eq(a,b)` reduces both occurrences of `H` to `C` during
instantiation. This avoids building the instantiated universal congruence and
then composing it with the premise. Symmetry uses the same pattern;
transitivity and binary congruence use `H = (C && E1) && E2` and consume both
premises. Associativity and the refutation theorem
`true = !((C && P) && !P)` also consume their premises this way. Ite function
propagation benefits from supplying the selected-branch equality directly.

These changes were measured separately on the default `eq-meet` backend:

| Change | Small 1,000: executed / exported | Arity 128: executed / exported | Cyclic 128: executed / exported |
| --- | ---: | ---: | ---: |
| Previous meet implementation | 79,048 / 63,747 | 21,422 / 15,643 | 19,402 / 13,146 |
| Consume premises in meet chain/conjunction | 66,069 / 55,751 | 15,351 / 12,103 | 15,046 / 10,862 |
| Prepare guarded function congruence | 61,087 / 50,791 | 15,364 / 12,138 | 14,493 / 10,909 |
| Also guard symmetry, transitivity, pair congruence | 61,087 / 50,791 | 12,999 / 9,806 | 12,082 / 8,247 |
| Consume refutation premises during instantiation | 55,088 / 45,794 | 12,994 / 9,804 | 12,077 / 8,245 |

The optimization table above measures the former `!guard` result. Exporting
the balanced clause additionally costs 17 executed operations per small
conflict, proving De Morgan and eliminating double negation at the leaves.
The current single small conflict costs 3,156 executed / 1,846 exported steps.
After preparation, each further small conflict costs:

| Mode | Executed steps | Exported steps |
| --- | ---: | ---: |
| eq | 126 | 85 |
| eq-meet | 69 | 58 |
| ite | 231 | 176 |
| ite-meet | 194 | 157 |

The warmed `eq-meet` breakdown is 4 operations for both assumption
projections, 22 for named-function propagation, 35 for closing and exporting
the conflict clause, and 8 for joining it into the challenge. The independent checker replays every benchmark;
recipe tests also cover supplied facts without sharing, a full recipe cache,
coinciding arguments, and the identity substitution `(X,Y)`.

The tool separately reports basic metadata preparation (304 steps), the
first conflict, and operation categories. `function_lemmas` counts function
lemma derivation, including shared lemmas first needed inside it. Other
shared preparation is charged to the category of its first use, **not** to
the 304-step setup. Unused functions do not cause lemma derivations.
The `--no-recipes` fallback is also independently replayed: it derives a
fresh generic theorem when supplied facts need template normalization, then
instantiates it without retaining a shared lemma.

`python3 tests/smt/benchmark-proofs.py --closure 10000` compares the standalone
C checker with the test-only Python reference. On this machine, these conflicts took about 19 ms to
parse and 3 ms to check in C; building explanations raised closure to 6 ms.
The test-only Python reference took about 683 ms and 72 ms respectively.
The default build optimizes the parser and closure with `-O2`. These are
CPU-time samples, not portable performance guarantees. Proof derivation
and export for 1,000 conflicts took about 0.07 s with eq-meet and 0.19 s with ite-meet;
the kernel proof work dominates closure.
