# Primo format, version 1

Primo describes a clausified, ground equality problem with uninterpreted
functions, together with optional theory conflicts. The current fragment is
one object sort, plus propositional Boolean variables, within **QF_UF**. It is independent of Micromath and does not contain
Micromath symbol IDs, axioms, or proof instructions.

The two parts of an unsatisfiability certificate are:

1. Each listed conflict is inconsistent by congruence closure.
2. The original clauses, together with the negations of those conflicts,
   have a propositional refutation. An external SAT solver can produce this
   second part as an LRAT proof.

## Example

```text
(primo-conflicts
  (version 1)
  (logic QF_UF)

  (signature
    (declare-sort U 0)
    (declare-fun a () U)
    (declare-fun b () U)
    (declare-fun f (U) U))

  (cnf
    (clause (= a b))
    (clause (not (= (f a) (f b)))))

  (conflicts
    (conflict
      (= a b)
      (not (= (f a) (f b))))))
```

The assumptions `a = b` and `f(a) ≠ f(b)` contradict congruence. Negating
their conjunction gives the valid clause `a ≠ b ∨ f(a) = f(b)`. Together
with the two input unit clauses, this yields a propositional contradiction.

For a statement without a certificate, omit the entire `conflicts` section.
The outer name remains `primo-conflicts`.

## Syntax

The file contains exactly one parenthesized document:

```text
document    ::= (primo-conflicts
                  (version 1)
                  (logic QF_UF)
                  (signature declaration*)
                  (cnf clause*)
                  [(conflicts conflict*)])

declaration ::= (declare-sort sort-name 0)
              | (declare-fun name (sort-name*) sort-name)
              | (declare-const name sort-name)
              | (declare-fun name () Bool)
              | (declare-const name Bool)

clause      ::= (clause literal*)
conflict    ::= (conflict literal*)
literal     ::= (= term term) | boolean-name | (boolean-name)
              | (not literal) | true | false
term        ::= constant-name | (function-name term*)
```

Here `*` means zero or more repetitions and square brackets mean an optional
section; these characters are not part of the file syntax. There must be
exactly one `declare-sort`, before any constant or function declaration.
`version` and `logic` may appear in either order, but both precede `signature`.
Each section occurs once, apart from the optional `conflicts` section.
`conflicts`, when present, is last. No additional document may follow.

Whitespace separates tokens. A semicolon starts a comment extending to the
end of its line. An unquoted name is a nonempty token without whitespace,
parentheses, semicolons, vertical bars, double quotes, or NUL. Names can
instead be enclosed in vertical bars, for example `|a name with spaces|`;
the bars are delimiters, not part of the name. There is no escape syntax
inside a quoted name. A quoted name and its unquoted spelling identify the
same declaration. Keywords are recognized only when unquoted. Declaration
names must be nonempty and unique. The unquoted names `true`, `false`,
`not`, and `=` are reserved. Strings in double quotes are not part of the
format. Files use UTF-8.

The single declared sort is uninterpreted, nonempty, and has arity zero.
Positive-arity functions take and return objects of that sort. Zero-argument
symbols may instead have the built-in sort `Bool`, using either
`(declare-const p Bool)` or `(declare-fun p () Bool)`. These are propositional
variables: clauses can use `p` and `(not p)` directly. Object constants and
Boolean variables share the declaration namespace, but their sorts are
checked separately. Boolean variables cannot occur in object equalities or
as function arguments. Boolean-valued functions with arguments are not
supported.

A zero-argument `declare-fun` and `declare-const` both declare a constant.
Every term uses a declared symbol with its declared number of arguments.
Constants may also be written as zero-argument applications, such as `(a)`.
There are no bound variables, binders, definitions, overloaded names,
interpreted operators, quantifiers, or nested Boolean formulas. Multiple
arguments to an uninterpreted function are supported. Equality is binary; negation applies
to a literal and can be repeated.

This is a small format using SMT-LIB-style declarations and terms, not a
general SMT-LIB script. For example, `assert`, `check-sat`, `or`, `distinct`,
and Boolean-valued predicates with arguments are not supported constructs.

## Meaning of clauses and conflicts

The `cnf` section is a conjunction of clauses. Each clause is the disjunction
of its literals. An empty clause is false; an empty `cnf` is true. Literal
order and duplicates have no effect on the formula's meaning.

A conflict is a **set of simultaneous assumptions**, written as a list of
object equality/disequality literals or `true`/`false`. Boolean variables
belong only in the CNF section; the current conflict checker rejects them
in conflicts. Its conjunction must be inconsistent in equality logic with
uninterpreted functions. The checker uses:

- Reflexivity, symmetry, and transitivity of equality.
- Congruence: equal arguments give equal results for the same function.
- Contradiction between an equality and its negation, or a `false` assumption.

No constant names are assumed distinct. Functions are total but need not be
injective, surjective, or distinct from each other. For example,
`f(a) = f(b), a ≠ b` is **not** a valid conflict. Cyclic equations such as
`a = f(a)` are permitted and need not be contradictory.

Each conflict is checked independently. Neither input clauses nor previous
conflicts supply additional assumptions. Repeated assumptions are harmless;
`true` contributes nothing, and `false` makes a conflict immediately valid.
The empty conflict is invalid. A conflict can mention declared terms that
do not occur in the input CNF, and need not be a minimal inconsistent set.

For a verified conflict `L1, …, Ln`, the propositional reduction adds the
clause `¬L1 ∨ … ∨ ¬Ln`. Conflicts do not change the set of models of the
original equality problem because their negations are theory-valid.

## Propositional reduction and LRAT

Each syntactically distinct equality and each declared Boolean variable
used in a clause becomes a separate propositional atom. Positive and negative
occurrences of a Boolean variable share its atom. Terms are compared
structurally, with quoted/unquoted declaration names identified and repeated negations canceled. Equality orientation is retained:
`(= a b)` and `(= b a)` are separate atoms. Even `(= a a)` remains an atom.
There is no implicit theory reasoning in this reduction; the required
reflexivity, symmetry, and congruence facts must come from supplied conflicts.

Propositional variables are numbered on first occurrence, scanning the input
clauses first and then the conflicts, in file order. The DIMACS file contains
the original clauses followed by one negated clause for each conflict, in
their original order. Thus source clause `i` has DIMACS clause ID `i`, and
conflict `j` has clause ID `number-of-input-clauses + j`.

Boolean `false` literals are omitted. A clause containing `true` is emitted
as `1 -1 0` to preserve its clause ID; if there are no atoms, an
otherwise unused dummy variable `1` is allocated for this purpose. Conflict
assumptions are negated before applying these simplifications. Other literal
duplicates are retained. Comments document the mapping:

```text
p cnf 2 3
c atom 1 "(= a b)"
c atom 2 "(= (f a) (f b))"
c clause 1 cnf 1
1 0
c clause 2 cnf 2
-2 0
c clause 3 conflict 1
-1 2 0
```

The text after an atom ID is a JSON string containing its equality or Boolean
variable name, keeping even unusual source names on a single comment line.
For example, a Boolean helper can have the mapping
`c atom 1 "primo_cnf_0"`. A dummy variable uses
`c atom 1 dummy-for-tautologies` instead.

A text LRAT proof refers to these DIMACS clause IDs. It certifies the Boolean
refutation; conflict validity is checked separately. Both checks are needed
to certify the original equality problem.

A satisfiable Boolean abstraction means that the supplied conflicts do not
yet establish unsatisfiability. The original equality problem may still be
unsatisfiable: more theory conflicts may be necessary. Primo v1 does not
require a complete list of conflicts, nor prescribe how to discover them.
