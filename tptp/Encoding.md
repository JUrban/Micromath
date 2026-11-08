# CNF/FOF encoding

`build-challenge.c` loads an axiom/theory dump and writes a challenge dump.
`problem.c` parses the problem and expands includes; `encoding.c` constructs
terms through the definition library, which shares identical terms. No prover
code, new opaque symbols, or new axioms are needed. The required foundation is
Micromath's **quantifiers** fragment, including booleans, contexts, and equality.

## Interpretation data

Source symbols are distinguished by name, arity, and predicate/function role.
Double-quoted distinct objects have their own namespace. Ordinary constants
are not assumed distinct.

The leaves of a balanced tree rooted at `X` supply object constants and
zero-argument propositions. Every source symbol gets a named definition,
including an alias when its projection is just `X`. These symbols are unary
and do not bind context. Propositions are rounded with `roundBool`.

The leaves of a balanced tree rooted at `Y` supply `inU` followed by the
positive-arity predicates and functions, in order of first occurrence.
The definitions have the following shapes (where `Y010` is an example leaf):

```text
f(X,Y)   = let(X, Y010)
p(X,Y)   = roundBool(let(X, Y010))
inU(X,Y) = roundBool(let(X, Y000))
```

Each is binary; the first argument is an object or packed tuple, and the
second binds the one application argument in its function body. An n-ary
application uses a balanced pair tree of its arguments, with the left branch
receiving the extra leaf for odd n. For arity one, no pair is introduced.

## Contexts and quantifiers

CNF variables are universally quantified in order of first occurrence.
FOF variables must already be bound. A consecutive block of identical
quantifiers is represented by one binder containing a balanced tuple.
Alternation is preserved; shadowing resolves to the innermost binding.

For a tuple `b` with leaf projections `v1,...,vn`, let

```text
guard(b) = inU(v1,Y) && ... && inU(vn,Y)
```

Then the block encodings are

```text
forall v1,...,vn. F  -> allImpl   (b. guard(b)) (b. F)
exists v1,...,vn. F  -> existsAnd (b. guard(b)) (b. F)
```

Only the leaves must belong to U; the tuple itself need not. Quantification
over arbitrary tuple representatives is sufficient because every tuple of
leaf values can be constructed by pairing. The body uses those projections,
not the undissected representative.

The displayed `X`/`Y` in these schemata suppress environment adjustments.
Under d tuple binders, constant data uses `ctxLift` applied d times to `X`.
Function data uses

```text
Y ** ctxKeep(ctxTail ** ... ** ctxTail)  -- d tails
```

This keeps the function's application argument while discarding the d formula
binders below it. At depth zero the data is simply `Y`. A variable from an
outer block uses `ctxLift` once per intervening block. These operations fix the
interpretation while quantified object variables vary.

## Premises and challenge

The structural premises are individually named:

* `inU_nonempty = exists (b. inU(b,Y))` (nonempty domain);
* `type_c = inU(c(X),Y)` for every object constant c;
* `type_f` for the guarded universal closure condition of each object-valued function f;
* `distinct_a_b` for pairwise inequality of distinct double-quoted objects, if any.

The names use the corresponding symbol's display name, with collision handling
as described below. An existential block whose body is `true` likewise uses
unary `exists` on its domain guard instead of `existsAnd` with `true`.

For an n-ary function, the closure condition is

```text
allImpl (b. guard(b))
        (b. inU(f(tuple(v1,...,vn),Y),Y))
```

The tuple is reconstructed from the projections, matching actual function
applications. Predicates have no object-valued range condition: their
definitions already round the result. Equality becomes Micromath `eq`, and
inequality its negation. Boolean connectives use the corresponding Boolean
operations. Before creating any problem-specific definitions, the builder loads
`ctxKeep` and whichever of `iff` and `xor` the problem needs (including their
dependencies). Existing library definitions in the input dump are reused.

Input axioms retain their source names. At most one conjecture is accepted
after expanding includes. It gets a single definition named `conjecture`,
rather than both its source name and a second alias. Its original formula
identifier still resolves to that same symbol.

All structural premises and input axioms are packed together into one balanced
conjunction directly in the challenge. No display definitions named `premises`
or `problem_axioms` are introduced. With a conjecture the shape is

```text
(inU_nonempty && type_c && type_f && axiom1 && ...) => conjecture
```

Otherwise, including for CNF refutation problems, it is

```text
not(inU_nonempty && type_c && type_f && axiom1 && ...)
```

Input axiom-like roles, `plain`, and `negated_conjecture` are premises. Source
and inference annotations are ignored; they are not evidence for a proof.
A source `definition` is likewise an assumed formula, not permission to add
a kernel axiom. CNF `conjecture` is rejected; use a FOF conjecture or a CNF
refutation problem with `negated_conjecture` clauses.

## Scope and metadata

Supported syntax includes CNF/FOF, equality, truth constants, all ordinary
Boolean connectives, quantifiers, quoted names, distinct objects, comments,
includes and include selection lists. Mixed binary connectives must be
parenthesized as required by TPTP. Typed languages, arithmetic/numeric terms,
and other `$`/`$$` builtins are rejected explicitly. Syntax nesting is limited
to 256 and include nesting to 64; include cycles are rejected.

Safe, available source names are retained for printing. Collisions and names
unsuitable for Micromath's printer receive deterministic escaped names.
Lookup uses stable identifiers, never those display names:

```text
tptp.function.<arity>.<hex UTF-8 name>
tptp.predicate.<arity>.<hex UTF-8 name>
tptp.object.0.<hex UTF-8 name>
tptp.formula.<hex UTF-8 formula name>
tptp.cnf.<hex UTF-8 formula name> -- additionally marks source CNF statements
tptp.inU
tptp.domain_nonempty
tptp.typing.function.<arity>.<hex UTF-8 name>
tptp.typing.object.0.<hex UTF-8 name>
tptp.distinct.<hex UTF-8 first name>.<hex UTF-8 second name>
tptp.premises                  -- unnamed conjunction of ALL premises
tptp.conjecture                -- only when present
tptp.challenge
```

Numeric metadata records `tptp.encoding_version` (currently 2), formula and
declaration counts, `tptp.structural_premise_count`, and `tptp.premise_count`
(including the input axioms). The challenge role
is also set in the minimal checker metadata. A later proof translator can
resolve the source symbols and formulas independently of their kernel IDs or
display names.

## Packed model data in the prover

The challenge builder keeps its separate `X` and `Y` inputs. The prover packs
them into `D = pair(constantData,functionData)`, freeing the other kernel
argument for an object or a tuple of function arguments. Write `d0 = p0(D)`
and `d1 = p1(D)`. The full condition `C(D)` is the simplified negation of
`challenge(d0,d1)`: all premises, including typing and nonemptiness, together
with the negated conjecture if there is one. The projection is

```text
P_D = inU(bvar0, d1 ** ctxKeep(ctxTail))
w_D = choice(P_D)
toU(a,D) = ite(C(D), ite(let(a,P_D), a, w_D), true)
```

Thus the fallback is chosen from the domain predicate, not from the entire
function-data bundle. Both the guard and the fallback keep the same model
data when `a` changes. The identity `toU(toU(a,D),D) = toU(a,D)` needs no
typing premise: selecting the fixed fallback twice still returns that fallback.
Proving that it belongs to the domain will additionally use `inU_nonempty`.

For an n-ary source function or predicate, use the same balanced tuple layout
as in the challenge and project each leaf:

```text
f_projected(args,D) = ite(C(D), f(project_each_leaf(args,D),d1), true)
c_projected(D) = toU(c(d0),D)
p_projected(D) = ite(C(D),p(d0),true)  -- nullary predicate
```

These are fresh definitions, not opaque symbols. Reprojecting a tuple supplied
to `f_projected` has no effect; the prover derives this once per source symbol
from `toU` idempotence, retaining the source symbol's definition folded.
No surjectivity or eta law for pairs is used.

Data rebasing must treat its two components differently:

```text
modelRebase(E,D) = pair(d0 ** E, d1 ** ctxKeep(E))
```

In particular `E = ctxTail` removes a surrounding formula binder while keeping
the function-application head. Composing all of `D` with `ctxTail` would
incorrectly remove that head too. These mixed arguments have no printer binder
bit: the current metadata can only describe a whole argument binding one item.
Their special treatment is explicit in prover code, not inferred from names.

The checkpoint names `C` as `assumption`, with stable ID `tptp.assumption`.
It takes the packed model in `Y`, independently of `X`. This independence is
proved as `C = C Y Y` and saved as `tptp.proof.assumption_independent_X`.
It also adds stable symbol IDs `tptp.toU`, `tptp.data_rebase`, and
`tptp.projected.<source namespace>.<arity>.<hex name>`. Theorems are named
`tptp.proof.premise/<source statement ID>`, `tptp.proof.negated_challenge`,
`tptp.proof.negated_conjecture` (when present), `tptp.proof.toU_idempotent`, and
`tptp.proof.projected_input/<source namespace>.<arity>.<hex name>`.
Packed copies of the premise facts use the prefix `tptp.packed.proof.`;
they take `D` in `Y` and retain the original statements folded.


## Eliminating domain guards

The full condition `C(D)` entails domain nonemptiness and the typing premises.
The prover first derives

```text
C(D) -> inU(toU(a,D),d1)
C(D) -> (inU(a,d1) -> eq(toU(a,D),a))
```

These are cached templates, not assumptions. For an arbitrary predicate body
`P`, the quantifier conversion has the following **kernel equations** (the
model and guard are lifted appropriately under binders):

```text
(C -> all(b. inU(b,d1) -> P(b))) = (C -> all(b. P(toU(b,D))))
(C -> exists(b. inU(b,d1) && P(b))) = (C -> exists(b. P(toU(b,D))))
```

Both sides are true when `C` is false, including an empty-domain interpretation.
Replacing `C` with just the negated conjecture is not justified in general:
that condition alone need not imply domain nonemptiness or the typing premises.
The guard is outside the quantifier here; moving it across a binder also
requires the appropriate lifting, and is not assumed automatically.

The paired versions project each tuple leaf. On the source side an arbitrary
predicate body receives the tuple reconstructed from those leaves: the kernel
does not assume `pair(p0(z),p1(z)) = z`. Source TPTP bodies only inspect those
projections, so their instantiations agree with the original formulas. The
schemas are prepared on demand per tuple width and quantifier kind, with keys
`tptp.proof.all_projection/<width>` and
`tptp.proof.exists_projection/<width>`. Nested formula transport is fused with
the child proof to avoid normalizing large, composed context maps.

The resulting definitions have stable keys `tptp.unguarded.formula.<hex name>`
and `tptp.unguarded.distinct.<hex1>.<hex2>`. For each source suffix, the checkpoint
saves `tptp.proof.guarded_equation/<suffix>` as the exact equation
`(C -> original) = (C -> transformed)`, and
`tptp.proof.unguarded/<suffix>` as `C = C && transformed` (with the transformed
conjecture negated). The equation uses packed model `D` in `Y`; the new unary
formula definition takes `D` as its explicit argument. No input formula is
added as an axiom. Independent replay checks all retained facts, including
these equations, against the original challenge dump.


## CNF facts for resolution

New challenge dumps mark each source CNF statement with `tptp.cnf.<hex name>`.
These are additional metadata entries; no kernel definitions or axioms are
needed for the markers. Regenerate older challenge dumps to obtain the markers.
The prover checks that the selected formula is a clause under at most one
universal block; the marker itself is not evidence for an inference.

After guard elimination, instantiate that block with `X`. Its variables occupy
the same balanced tuple of projections of `X`, while the packed model stays in
`Y`. Ground clauses need no instantiation. The result is named `<source>_clause`,
with stable key `tptp.clause.<hex name>`, and a saved theorem

```text
true = C -> clause(X,Y)
```

Its key is `tptp.proof.clause/<hex name>`; `tptp.clause_variables.<hex name>`
records the number of variables. The body is quantifier-free over the projected
symbols. Variables remain wrapped in `toU` only where they occur as bare sides
of an equality; function and predicate applications project their own inputs.

For a single positive literal, the prover also saves
`true = clause(X,Y)` as `tptp.proof.unit/<hex name>`. When `C` is false, every
projected term is `true`, every projected predicate is `true`, and an equality
therefore compares `true` with `true`. Combining this with the guarded clause
discharges `C`. Default-value laws are shared per projected symbol; the proof
does not recursively expand a term's arguments. Positive equality units also
get a native kernel equation under `tptp.proof.unit_equality/<hex name>`.
Negative units, the empty clause, and multi-literal clauses retain their guard.

The full negated challenge is essential here. Guarding only by a conjecture
would leave pure CNF problems unguarded and would not justify this discharge.


## Retraction of projected results

Each projected object constant or function also has a global kernel equation

```text
toU(f_projected(arguments,D),D) = f_projected(arguments,D)
```

For a nullary symbol the argument is just `D`. The checkpoint key is
`tptp.proof.projected_output/function.<arity>.<hex name>` (or `object` for a
distinct object). Under `C`, closure of the source function and the fixed-point
law for `toU` prove the equation. Outside `C`, the projected output and its
projection are both `true`. The proof does not assume the original function
preserves the domain when the typing premises fail.

Together with projection idempotence and
`tptp.proof.projected_input/<namespace>.<arity>.<hex name>`, these laws allow
substitution of compound terms into bare equality-variable positions. Replay
normalizes only these boundaries, leaving named operators folded. Their
first-object-argument equality congruence is derived once per operator, with
`D` fixed; no pointwise congruence in the interpretation argument is assumed.
