# Isinglass CNF/FOF replay coverage

This audit concerns **Isinglass proof terms accepted by Micromath**, not
Vampire inferences reconstructed by Isinglass. It compares the local
Isinglass `src/checker.pl` and `src/ir.pl` with the replay implementation.
The supported signature is one individual sort `$i`, with predicates returning
`$o`. Quantifiers and rewrite placeholders range over individuals.

## Proof constructors

| Isinglass form | Replay support |
| --- | --- |
| `h(N)` | Lexically scoped proof references; shadowing does not share a cache entry across scopes. |
| `lam(h(N),A,P)` | Implication/negation introduction, explicit or inferred antecedent, including universal results. |
| `lam('$VAR'(N),'$i',P)` | Universal introduction at the actual counterexample; consecutive binders share a tuple. Residual universal proof values are eta-expanded. |
| `let(h(N),A,P,Q)` | Typed local sharing, including quantified and function-valued proofs. |
| `app(Name,Terms,Proofs)` | Prior formulas, clauses, local proofs, and AVATAR components. Partial individual instantiation and partial proof application are supported. Negation is callable as implication to false. |
| `rewrite(Binder,Motive,Equality,Value)` | Individual equality through object applications, Boolean connectives, and packed/mixed quantifiers; native kernel rewriting for global equalities, meet-form rewriting for local equalities. |

`proof-forms.c` elaborates partial primitive calls and proof-valued continuations
into explicit lambdas and typed local references. A named negative formula can
therefore be applied directly, and a quantifier continuation need not arrive as
a literal lambda. This pass performs no kernel operations. It preserves recorded
conclusions; the normal replayer still has to prove each conclusion. It is not
an additional trusted checker.

Elaboration memoizes shared proof nodes by their expected type and lexical
scope. Substitution uses a memo proportional to the visited term DAG rather
than allocating or clearing a proof-file-sized table for each application.
Already saturated clause and rewriting paths retain their existing replay paths.

## Primitive rules

| Rules | Supported applications |
| --- | --- |
| `$and`, `$or`, `$imp`, `$iff`, `$nand`, `$nor`, `$nimp`, `$niff` | All branch shapes, including partial application and branches supplied as references or proof expressions. |
| `$ex`, `$nall` | Full/partial elimination, arbitrary proof-valued universal continuations, and one-at-a-time elimination of a packed quantifier block. Witnesses are the checked choice/counterexample terms. |
| `$nex` | Negative existential to universal negation, including subsequent instantiation/application. |
| `$dne` | A concrete formula parameter; partial/full proof application, including quantified or implication results. |
| `$refl`, `$sym` | Sort parameter `$i`; individual and proof arguments may be supplied partially. |
| `$trivial` | Truth, including refutation against `~$true`. |

The primitive inventory above covers every rule name in Isinglass's
`rule_type/3` and `builtin_type/2` for this signature. Coverage of the names
alone is not a completeness proof for their arbitrary compositions.

## Step justifications

| Justification | Implementation |
| --- | --- |
| `input` | Match a source premise and derive the requested formula/clause. |
| `negated_conjecture`, `conjecture` | Source identity and refutation links checked; one optional final conjecture wrapper. |
| `proof` | The proof constructors and primitive rules above. |
| `definition` | Checked ordinary function/predicate definitions, with shared layouts and unused-argument support. |
| `skolem_def` | Choice-defined witnesses for existential and negative-universal formulas; parameterized and dependent Skolems. |
| `split_def` | Ground/quantified AVATAR components, propositional replay, and mixed first-order conflicts. |

Unknown or unresolved justifications fail. None becomes an assumption.

## Remaining restrictions

* **Typed or polymorphic proof values:** user sorts, type parameters,
  equality/rewrite at sorts other than `$i`, and abstraction over types or
  propositions are unsupported. In particular, a first-class `$sym`/`$refl`
  schema *before* supplying `$i`, or `$dne` before supplying its formula, is
  not represented. Such a proof value could occur even when the final problem
  is untyped; specializing these schemas would require further elaboration.
* **Certificate purpose:** only refutations are exported. The designated final
  step must be a closed empty clause. Satisfiability certificates are outside
  this interface.
* **Finite implementation limits:** the parser/replayer have nesting bounds;
  matching/unfolding also has finite search limits. Logically equivalent but
  unusually organized inputs can still expose matching limitations. This audit
  does not establish completeness for every term accepted by Isinglass.

There is no currently identified missing ordinary untyped rule family after
these fixes. Further coverage work should stress combinations and input
alignment, rather than add another inference-rule backend.

## Regression tests

`make check-tptp-ir` runs the saved CNF/FOF, definition, Skolem, rewrite-motive,
and AVATAR suites, plus `test-proof-forms.py`. The latter covers each primitive,
partial calls, non-lambda continuations, nested function/universal results,
partial clause instantiation, and the quantified nullary-predicate regression.
Every successful run is checked again by the standalone kernel checker.

Optionally validate those proof-form fixtures with Isinglass itself:

```sh
python3 tptp/test-proof-forms.py --isinglass /isinglass \
    --report build/tptp/proof-forms.json
```

The ordinary test target needs neither Vampire nor SWI-Prolog.
