# Isinglass first-order replay

`export-ir.pl` reconstructs a Vampire TSTP proof using Isinglass and writes
versioned canonical Prolog **data**. `ir.c` parses that data directly in C;
`prove-ir.c` never executes Prolog directives or consults the input file.
Vampire and Isinglass are untrusted proof producers. Neither their success
status nor Isinglass's own checker authorizes a Micromath inference.

A stream has this shape:

```prolog
micromath_ir(1).
signature(p,[],['$i'],'$o').
ir_step(f1,clause([:('$VAR'(0),'$i')],[p('$VAR'(0))]),input(axiom,a)).
% More steps, ending in a closed empty clause:
% ir_step(final,clause([],[]),proof(...)).
% end(final).
```

The example comments explain the layout; the data reader itself does not
accept comments. The signature has no type parameters; its arguments have sort
`$i` and its result is `$i` or `$o`. Symbols are looked up in the challenge's
stable TPTP metadata. New uninterpreted or Skolem symbols cannot silently become
assumptions. A final `end(Name).` names the final refutation, a clause with no binders and
no literals. A conjecture wrapper may follow that clause; its source, negated
conjecture, and refutation links are checked. The wrapper supplies no new fact.
The reader accepts atoms, compounds and proper lists, using a heap stack
rather than a fixed syntax-depth limit. Quoted atoms accept literal UTF-8 and escaped
quotes, backslashes, newline, carriage return and tab; other escapes are
rejected rather than guessed.

## Implementation boundaries

`prove-ir.c` parses command-line options and calls `tptp_replay` from `replay.h`.
The run owns a `Replay` context defined in the private `replay-internal.h`;
ordinary stateful helpers receive it explicitly. Options are copied into that
context, so automatic AVATAR planning cannot change the caller's options.
The CLI represents AVATAR selection with one enum, including the legacy
passive/baseline modes, instead of independently setting interacting flags.

`replay.c` manages four phases: `replay_plan` plans dependencies and allocates
indices after proof-form elaboration; `replay_prepare` proves selected input
facts and registers folding laws; `replay_records` interprets records and
proves the final challenge; `replay_release` releases translator-owned state
after certificate recording closes. Model, folding and recipe scopes close
before recording ends. Final cleanup checks that binding, assumption, model
substitution and recipe-observer scopes are balanced.

`replay-callbacks.c` isolates the ambient context needed by existing prover
callbacks. It binds one context for a run, rejects nested runs, and clears the
binding on normal completion and recoverable file-open errors. It owns no
proofs or caches. The underlying kernel, axiom loader and prover libraries
still require a fresh process for a new challenge: this is not a concurrent
or reusable kernel-session API. Invalid proofs retain the prover's fatal
diagnostic behavior; file-open errors return a nonzero status.

| Component | Responsibility |
|---|---|
| `ir.c`, `proof-forms.c` | Read and elaborate syntax; no kernel assumptions |
| `preprocess.c`, `guard-elimination.c` | Derive demanded source facts from the original challenge and transport them into the projected model |
| `prove-ir.c`, `replay.h` | CLI and run options |
| `replay.c`, `replay-callbacks.c` | Run lifetime, preparation selection, diagnostics, statistics and callback compatibility |
| `replay-terms.c` | Declarations, variable bindings, term compilation and definition layouts |
| `replay-formulas.c` | Model normalization and checked formula conversions |
| `replay-clauses.c` | Signed facts, assumption scopes, clause trees, quantified input facts and dependency lifetimes |
| `replay-eval.c` | Proof-term evaluation, unit propagation, AVATAR branches and clause manipulation |
| `replay-equality.c` | Operator congruence and rewriting motives under binders |
| `replay-records.c` | Signature/definition/Skolem records, annotation checking and final refutation |
| `formula-order.c`, `model-substitution.c`, `split-guards.c` | Prove structural formula relations, model substitutions and assumption inclusions |
| `prover/logic/*` | Construct the checked Boolean, equality and quantifier lemmas used by translation |

The main representation contracts are:

- Exact conversions return kernel equations `left = right(X,Y)`. A syntax
  match only proposes a conversion; a checked theorem must justify it.
- Replay facts use the signed meet judgements below. Guarded implications
  used during preparation are explicitly converted at the replay boundary.
- Definition lookup retrieves an existing equation. Preparation's
  `instantiate_definition` additionally substitutes new outer arguments
  through the definition; it is not a constant-cost lookup.
- `replay_formula_unfold_head` exposes one definition/context layer while retaining
  declared operators and logical heads. `replay_formula_expose` repeats only that
  operation; `replay_formula_head` also performs negation and quantifier conversions.
  Keeping those policies distinct preserves the Boolean atom vocabulary.

Preprocessing takes read-only `TptpPreprocessOptions`; its selection arrays
are borrowed only during preparation. `TptpPreprocessStats` contains result
counters and carries no pointers into the temporary selection state.

Proof ownership follows scope. Ordinary conversion results have scratch
lifetime. Prepared domain facts and variable-tuple equations are retained in
separate preparation-owned tables; they share storage and release code, not
lookup policy or mathematical meaning. A table lookup returns a borrowed
theorem. Its entry address must not survive another lookup because growth can
move entries. Stored replay clauses are released after their last consumer;
folding scopes are closed in reverse registration order. Library and imported
facts retain their own ownership rules.

Evaluate changes by correctness, coverage, design clarity and efficiency.
Certificate byte identity is not relevant. Independently check certificates
and compare coverage, generated and exported step counts, and representative
generation/checking timings. Prefer a simpler derivation when it preserves
coverage and efficiency.

The saved-corpus runner `replay-campaign.py` freezes the binaries used by each
run. `make check` additionally exercises invalid inputs, forced AVATAR modes,
bounded/disabled sharing, and optimized exports. Do not replace those tests
with success-only corpus replay.

## Proof judgements

A conclusion `clause(Binders,Literals)` denotes a disjunction. Isinglass's
proof type is its continuation form `!L0 -> !L1 -> ... -> false`; the
replayer stores **signed meet facts**:

```text
M = and(M,A)      -- A holds under M
M = diff(M,A)     -- A is false under M; diff(X,Y) = X && !Y
```

A stored clause uses `M = C(Y)`, the full negated challenge with the model data
packed in `Y`. The clause's free object variables occupy balanced projections
of `X`. Local hypotheses extend M using the positive or negative filter.

To prove a clause, assume its negation and split the balanced clause tree into
signed literal hypotheses. Bind the leading proof lambdas to those facts,
check their body refutes the assumption, and discharge the negated clause.
To apply a clause, combine the supplied complementary literal proofs through
the same signed tree and contradict its known positive fact. These operations
reuse `prover/logic/signed.c`, including the specialized kernel substitutions
used by SAT/LRAT. The original clause symbols are retained; their shape theorems
can use implication, reverse implication, or NAND to absorb leaf signs.

First-class/partially applied clauses can still be converted to their
continuation formulas on demand. General Boolean proof abstraction/application
uses meet-form lemmas too. The usual fully applied CNF path avoids those
conversions entirely. There is only one replay backend.

Preprocessing's implication facts are converted at import. During replay,
meet-form congruence and equality-rewriting templates consume meet facts
directly; implication proofs may build a template once, but there is no
conversion back and forth at each equality inference. Although preprocessing
also derives unconditional positive units, the replayer uniformly uses the
guarded clause interface, including for positive units.

Before replay, `proof-forms.c` elaborates partial primitive applications and
proof-valued continuations into explicit lambdas and typed local references.
This is syntax processing only; every resulting step is still kernel-proved
against its original recorded conclusion. It also preserves negative function
types which signed facts simplify. See [Coverage.md](Coverage.md) for the full
inventory and remaining restrictions.

The supported proof vocabulary is:

| Node | Meaning |
| --- | --- |
| `h(N)` | A scoped proof hypothesis |
| `lam(h(N),A,M)` | Assume A, prove M, then discharge A |
| `lam('$VAR'(N),'$i',M)` | A clause's leading object binder |
| `app(Head,Terms,Proofs)` | Instantiate a prior clause and supply its proof arguments, or apply a local hypothesis |
| `let(h(N),A,Value,Body)` | Prove A once, bind that proof locally, then prove Body |
| `rewrite(:('$VAR'(N),'$i'),Motive,Equality,Value)` | Transport Value through the specified equality motive |
| `$refl`, `$sym`, `$trivial` application heads | Equality reflexivity, symmetry, and truth |

Leading object lambdas must agree with the recorded clause binders. Proof lets
and hypotheses have lexical scope. Rewriting checks an individual equality and
a fresh motive placeholder; it proves congruence through the actual term tree.
Motives can contain Boolean connectives and universal/existential quantifiers,
including mixed and packed binder blocks. For an unconditional equality,
rewriting uses kernel congruence through the quantifier, lifting only the hole's
equality when entering its body. Locally guarded equality uses pointwise lifting
and a cached quantifier-extensionality lemma. Its counterexample bridge keeps
both bodies opaque; it does not evaluate their entire term trees. The existing
proof-local transport cache also shares repeated quantified motives.
`'$inhabited'('$i')` is represented by `toU(false,Y)`. This is in the domain under
C, and is the common default outside C. Unsupported heads and unresolved
justifications are rejected. Unknown, duplicate and forward clause references
are rejected too.

An input record must match a proved statement from the original challenge.
For CNF statements, Vampire can
reorder variables, literals and equality sides. The importer finds a candidate
substitution, instantiates the **proved source clause**, and proves the entire
Boolean equivalence to the requested input clause. Thus the matching search
only proposes a proof; it cannot grant an assumption.

Substitution uses three reusable equations: idempotence of `toU`, invariance of
a projected function under input reprojection, and the fact that its output is
fixed by `toU`. These reconcile `toU(f(...),Y)` with `f(...)`, and argument tuples
with or without redundant projections. Equality congruence for each named
function/predicate is derived with the interpretation fixed, using congruence
for `let` at the source-function application. The prover never assumes the
interpretation data itself is pointwise.

## Ordinary definitions and variable layouts

`definition(Symbol, Binders, Body)` introduces a function abbreviation or a
predicate abbreviation. It adds no axiom: its equation/equivalence is proved
from the translated body. The exporter accepts these records, and the replay
checks freshness, parameter sorts and scope. A definition cannot refer to
itself or a symbol that has not yet been defined.

The parameter list does not determine the internal Micromath variable layout.
`term-layout.c` indexes previously compiled expressions by structural shape.
When the body matches one up to renaming its free parameters, the introduced
name uses that existing node and its existing variable positions. Unused
positions can remain in the layout even when absent from the definition head.
For example, `p(z,x) <=> R(x,z)` can reuse `R(X00,X1)` from a three-variable
clause, with the middle slot left unused. Matching never identifies distinct
live formal parameters just because an earlier occurrence passed the same
variable twice.

If no eligible occurrence is found, the body is compiled once, using balanced
positions for its occurring parameters. Later calls retain a folded kernel
application; they do not recursively expand the body. Exact matching-layout
calls return the original node. Function/predicate congruence and formula
matching open definitions through checked equations only when needed.
Model-context folds preserve these boundaries underneath quantifiers too.

Free-variable support is computed once per persistent IR DAG node, with
quantifier-bound variables removed. Compilation is memoized by node, object/
formula mode, context depth, interpretation, and the values of its free
variables. A second instance cache for abbreviations omits unused formal
arguments entirely. Such arguments are still checked for scope and object
syntax, but need no Micromath term. Support is conservative syntactic
information, not an assumption of semantic independence. Shared structural
subtrees are visited once per candidate layout match. These caches store
symbols and translation information; all mathematical equalities still need
kernel proofs.

Boolean matching first tries identities with first-order expressions left
opaque. This avoids opening a large abbreviation just to convert a clause to
its continuation form. Definition facts are stored as parameterized schemas;
a universally closed proof value is constructed on demand.

`--costs` reports compilation-cache, support-analysis, layout-match and alias
instance counters. `test-definitions.py` checks reordered layouts and dummy
slots, repeated arguments, unused parameters, nullary and nested definitions,
polarity aliases, equality proxies, quantified bodies, and rewriting. It also
replays doubling-term DAGs of depths 16, 64 and 256: a subsequent identical
use takes 71 kernel steps at each depth. A separate C test matches a depth-256
shared DAG in 257 visits, then performs 10,000 lookups without repeating either
support analysis or structural matching. Fibonacci-shaped Boolean DAGs also
exercise shared unequal branches in atom collection, equality orientation
and quantified-subformula detection. The saved `definitions.mir` fixture
was exported through Isinglass from the accompanying synthetic TSTP proof.

## AVATAR split assumptions

`split_def(Name,clause(Binders,Literals))` defines a fresh nullary Boolean
symbol as the universal closure of that clause. Its declared equivalence is
proved against the compiled component. Ground components directly reuse the
clause node; non-ground components use one universal binder over a balanced
tuple. No opaque split axiom or SAT assignment is introduced.

A split atom always means the **closed component**, not its open body. It
therefore depends on interpretation Y only. Isinglass treats the atom as the
component's clause-continuation type: object arguments instantiate its universal
closure, and proof arguments refute its literals. The replayer performs these
operations with checked universal elimination and signed clause rules. Object
lambdas proving a component are evaluated at its actual counterexample tuple
and closed by the universal-introduction theorem.

For a mixed clause `D | !s1 | ... | !sk`, retain `M = filter(M,D)`, with
`M = C && s1 && ... && sk`, rather than retaining the split literals in D.
Positive split literals contribute negative assumptions instead. Literal order
is preserved for the proof-term interface, independently of the canonical
ordering of the assumption set. All-split clauses, including conflicts, remain
ordinary propositional facts under C. Ground complementary components can use
opposite signs of one atom; universally closed positive and negative components
are separate atoms.

`tptp/split-guards.c` interns these assumption sets. It proves their independence
of X once per expression node, constructs balanced conjunction projections, and
caches subset bridges. A mixed-clause application uses either a cached inclusion
from its current assumptions or the explicit assumption proofs supplied as
arguments. First-order substitutions preserve M using its saved independence
law. The guards inside `toU` and all projected source symbols remain unchanged.
The full original clause view is reconstructed and retained only if needed for
a partial/first-class clause application. Proofs of `~~A` already carry A in
signed form, so applying an `A -> false` continuation feeds A directly into it.

The replay does not reproduce Vampire's SAT branch search or backtracking.
It checks the supplied dependency evidence and first-order inferences, then
checks Isinglass's propositional refutation over the shared closed atoms. No
Vampire inference label grants permission to assume a split is true.

## FOF formulas and Skolem definitions

A `formula(F)` conclusion retains a signed meet fact with the same guard C.
Inputs come from `tptp.proof.unguarded/formula.*`; their formulas are compared
by proved kernel equalities. FOF inputs already shaped as clauses can also be
imported, including a complete universal block. `$BOUND(N)` variables have
lexical scope. Each maximal same-kind quantifier block uses balanced selectors
of one context item, and the interpretation is rebased beneath that binder.

Universal elimination and quantifier introduction use reusable meet-form laws in
`prover/logic/meet-quant.c`. It does not convert each runtime judgement to an
implication. Boolean expansion similarly prepares two-variable equality
schemas once; branch hypotheses are obtained by conjunction projection and
refuted with signed filters. The rules include `$and`, `$or`, `$imp`, `$iff`
and their negations, `$dne`, `$nex`, and `$ex`/`$nall` continuations.
The latter bind an actual choice witness or counterexample; an object lambda
cannot introduce an assumed witness theorem.

Proof types retain double negations needed to interpret applications such as
`h : ~~A`, even while kernel facts simplify their Boolean value to A.
`$inferred` annotations are resolved from the checked expansion rule or the
expected function argument. They never introduce a fresh assumption by name.

For `skolem_def(s,Parameters,?[z]:P)`, the new symbol is defined from
`toU(choice(P),Y)`, with its parameters represented by balanced projections of
X. A nullary symbol takes the interpretation as its unary argument. The
choice-witness equation, evaluation, and the previously proved projection
laws establish the specified witness implication. No opaque Skolem or Skolem
axiom is added. Parameters must account for every free variable; source-symbol
redefinition, duplicate definitions, and self/future references are rejected.
For a parameterized Skolem theorem the replayer stores the arbitrary-X schema
and instantiates it directly, avoiding introduction/elimination of a universal
quantifier on every use.

A packed quantifier block can be instantiated partially. To prove its residual
universal formula, instantiate the original clause at the supplied prefix and
the residual formula's actual counterexample tuple, then introduce that
universal. A universally closed clause used as a proof value is proved by the
same method. The interpretation guard is checked to survive substitution;
there is no unchecked generalization step.

Existential elimination and negative-universal elimination select a witness
for the complete packed block, expose its first component, and prove the
remaining quantified statement using the remaining components. Successive
Skolem definitions follow the same construction: the first new symbol is the
projection of a choice for the complete tuple, and the next definition selects
from the predicate with earlier symbols substituted. Only the predicate's
proved equality on these reconstructed tuples is used; pair eta is never
assumed. Negative-universal Skolems use the counterexample predicate.

Quantified input alignment proves both directions at actual witnesses or
counterexamples, then uses Boolean reasoning on the evaluated bodies. This
handles reassociation and equality orientation under quantifiers. Choice
values are compared by proving equality of their bodies under `all` and
applying the derived choice-extensionality theorem. Congruence for each
choice-defined function is proved once through `let` and its model-context
law, then retained as a meet-form recipe for rewriting.

Dreadbury and Pelletier 52 now have complete checked FOF fixtures. Unsupported
IR constructs (including typed proofs) still fail rather than becoming assumptions. This is tested corpus coverage,
not a claim of complete support for every FOF proof shape.

Identical literal occurrences currently reuse their refutation hypotheses
but still traverse the clause tree. An idempotence shortcut is deferred until
profiling shows that this is worth optimizing.

The parser shares repeated IR terms. Recipe lemmas are shared across clauses.
Expression-normalization proofs are cached within one clause and then dropped;
clause facts are released after their last recorded consumer. Per-step scratch
is reset after retaining its result. The final empty clause proves `!C(Y)`.
Instantiating `Y` with `(X,Y)` restores the original interpretation arguments;
double-negation elimination closes `true = challenge X Y`.

The resulting `.ump` contains only kernel definitions and kernel proof steps.
`check-solution` loads the original `.umd` and replays that certificate; it
knows nothing about TPTP, Vampire, Isinglass, or this IR. A partial file left by a
failed translation is not a solution; use the translator's exit status and run
the standalone checker on successful output.
