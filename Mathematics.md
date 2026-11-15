# Micromath's theory

## Kernel

Think of the symbols of Micromath's kernel (represented with 64-bit integers) as binary functions on a fixed universe:
`a : o -> o -> o`.
Every theorem is a quadruple `(out, f, x, y)` with the meaning of `out(X,Y) = f(x(X,Y), y(X,Y))` for all `X Y : o`.
We will denote this quadruple with `out = f(x,y)`, or using functional notation `out = f x y`

There are two special symbols in Micromath's kernel: `X` (index 0), and `Y` (index 1)

The full state of Micromath kernel consists of theorems held in slots (indexed with 64-bit integers), and the last defined symbol (initially 1 = `Y`). In all the empty slots, there is a dummy (trivially true) theorem `X = X(X,X)`. Every newly derived theorem gets stored at a slot by user's choice (user can rewrite existing theorems).

The following operations are available in Micromath proofs:
* **Allocate fresh opaque symbol**.
* **Define new fresh symbol**. Given `f,x,y` which are already allocated symbols, declares fresh `out = f(x,y)`. Note: this is the only operation checking if the input symbols are valid. Projection rules could introduce not-yet defined symbols, but it doesn't hurt logical soundness.
* **3 Rules about projections**.
  * For any symbols `a`, `b`, infer `a = X(a,b)`.
  * For any symbols `a`, `b`, infer `b = Y(a,b)`.
  * For any symbol `a`, infer `a = a(X,Y)`.
* **2 Substitution rules** The idea is that `x = t(u,v)` yields `x(a,b) = t(u(a,b), v(a,b))`
  for any `a,b`. However since there are no nested terms, the nested terms are represented with theorems.
  * Assume `x = t(u,v)`
  * Assume `û = u(a,b)`
  * Assume `v̂ = v(a,b)`
  * Then we get the equivalence `x̂ = x(a,b) <-> x̂ = t(û,v̂)`. The forward implication is first substitution rule, the backward implication is second substitution rule.

 <figure>
  <img src="images/subst_labels.svg" alt="Substitution rule" width="500">
  <figcaption>The substitution rule. We assume the middle three theorems, and then the top / bottom theorem provides the other.</figcaption>
</figure> 

Alright, and how am I supposed to build math out of these rules, you ask?
For a start, equality between symbols `u = v` can be represented with a theorem `u = v(X,Y)`, the rules can be used to perform symmetry / transitivity with such equality, or to substitute it inside a theorem.

A given set of axioms is considered contradictory, if they allow proving arbitrary equality, in particular this is equivalent to proving `X = Y` (or `true = false` under boolean axioms described later).

In essence, the foundational theory has first-order binary functions, can build terms of them, and can write equations with at most two variables.
Unary functions are represented with symbols `a` with a theorem `a = a(X,X)` -- that guarantees that `a` doesn't depend on its second argument. Similarly `a = a(Y,Y)` guarantees it doesn't depend on its first argument. When applying a unary function, the standard convention is to plug both arguments equal -- `a(t) = a(t,t)`.

## Printing options

A state of the kernel can be printed on various levels of readability. When you build a kernel dump, for example with
```
./build-axioms axioms.umd
./definitions/build-cantor-bernstein-challenge axioms.umd cantor-bernstein.umd
```
these `.umd` files can then be printed with
```
./print-dump --kernel cantor-bernstein.umd  # unreadable, but faithful kernel representation
...
./print-dump --math cantor-bernstein.umd  # mostly readable, but connection to kernel takes a while to explain
```

These `--kernel`, `--math` are in fact presets. All the presets can be shown by `./print-dump -h`. When checking a challenge, all that a checker sees is
```
./print-dump --checker cantor-bernstein.umd
```
It looks about the same with the exception that three more symbols got a name: `true`, `false`, and `challenge`. A challenge is considered proven, if there is a proof for `true = challenge X Y`, and disproven, if there a proof of `false = challenge a b` for some symbols `a`, `b`.

There are several ways to increase readability since:

Names option (`--names`)

1. `none`: symbols are just indexed (except `X`, `Y`), this is chosen by `--kernel`
2. `roles`: chosen by `--checker`
3. `all`: Every constant gets a name from metadata (if available)
4. `infix`: If a constant has infix notation in metadata, it is chosen. Note that a pair is infix denoted with comma: `(X, Y)`

Term printing option (`--terms`)
1. `raw`: Every kernel theorem written separately
2. `classified`: Each kernel theorem is automatically classified as `def`, or `axiom`. A theorem is `def` in case its head is newer than all symbols in its body, and the head was not defined before. Note that even theorems in a proven theory are denoted as axioms, as the printer cannot distinguish them. When a named symbol is used before it is defined (or if it is not defined), it prints `declare <symbol>`
3. `expanded`: Replaces unnamed defined symbols with their bodies. For example, instead of `s9 = not Y Y`, `s10 = and not s9`, `or = not s10 s10`, it writes `or = not (and not (not Y))`. Note that `not` is written as unary. At this level, the printer doesn't assume anything about the constants, but uses the following heuristics: Whenever a constant is applied to an argument twice (convention here to call unary functions), write it as a unary application (unless printed as infix operation). The leaves are implicitly still parametrized with `X`, `Y`.
4. `arity`: Reads each function's arity (0,1,2) from metadata. Unary function drops its second argument, constant printing ignores the arguments. This printing is safe under the assumption that the involved functions are indeed unary / constants.
5. `context`: Understand context & binders (from function metadata), explained in [Context management](#context-management).
6. `fullcontext`: More advanced context handling, explained in [More advanced context](#more-advanced-context).

Switches

* `--omit-true`: The standard way of writing that a statement is true is by equating `axiom true = some_expression`. If this option is on, it is then written only as `axiom some_expression`
* `--projections`: Explained in [Pairing & Boolean algebra](#pairing--boolean-algebra).
* `--numbers`: Explained in [Numeral representation](#numeral-representation).

The most low-level representation which is already readable is: `--kernel --names all --terms expanded` -- it names the constants, and expands unnamed terms, but doesn't do anything besides.

### On printer safety

The printer on higher levels is generally not considered fully trusted (at this point). While it does some basic checks for name collisions & validity, it is **not** expecting maliciously constructed metadata. In particular, the infix validity check is relatively crude, so `--names infix` is not guaranteed to protect against "infix injections".

On the other hand, while expecting "standard input", it is supposed to be safe (catch mistakes) in the
following sense. The procedure usually is:

Kernel state --(printer)--> String representation --(human interpretation)--> Mathematical representation

Then the interpreted mathematical representation is stronger (assuming generally more) than the kernel state. In other words:
* What could happen (with wrong metadata): Human reader thinks `challenge` is provable, while it is not due to a missing implicit assumption.
* What is guaranteed: As long as notation is unambiguous and its implicit assumptions are included in the mathematical interpretation, everything provable in the system, is also provable under that interpretation.

Consider for example `--terms arity`, where the symbol arities are taken from metadata (without the kernel state necessarily backing them). Assume there is a symbol `f`, where the metadata says it is unary. Then kernel stores a term `(f a b)`, while the printer only shows `(f a)`.

Printing `f` as unary with `--terms arity` immediately signals to the human reader: `f` is unary, it doesn't depend on the second argument, so the human imagines there is an assumption / theorem: `(f X Y) = (f X X) = (f X)` (which might not be present). Under this assumption, dropping `b` from `(f a b)` is valid.

## Pairing & Boolean algebra

Let's discuss the standard axiomatic foundations -- the theorems we put in. The first fragment covers booleans:
```
# try names all / infix, and terms expanded / arity
./build-axioms --fragment bool - | ./print-dump --kernel --names all --terms expanded -
```

Atomic boolean operations are `and` (binary), `not` (unary), and `false` (constant) satisfying
```
axiom X = not (not X)   -- double negation elimination
axiom X && Y = Y && X   -- and commutativity
axiom false = (not X) && X
axiom X = X && true
axiom ((A && B) && C) = (A && (B && C))  -- and associativity
axiom (A && (B || C)) = ((A && B) || (A && C)) -- and / or distributivity
```
where `||`, `true` are defined with
```
def true = not false
def (X || Y) = not (not X && not Y)
```

Other boolean operations are defined from them (`xor` and `iff` are not defined in the axioms, but in a subsequent library):
```
def (X => Y) = (not X || Y)
def (X ^^ Y) = ((X || Y) && (not (X && Y)))
def (X <=> Y) = not (X ^^ Y)
```

However, there are a few low-level nuances.
1. We do not explicitly assume that `not` is a unary function, it follows from the double negation elimination axiom `X = not (not X Y) (not X Y)` (exercise for the reader)
2. In fact, `false` is not an opaque constant, but a defined symbol `(false X) = (not X) && X`, and then it is axiomatically asserted that it doesn't depend on X.
3. The language doesn't natively support more than 2 variables in the equations (as we need for associativity & distributivity).

To circumvent the limitation of two variables, we declare a packing & unpacking constants: binary `pair X Y` (denoted `(X, Y)`), and unary `p0`, `p1` satisfying:
```
axiom X = p0 (pair X Y)
axiom Y = p1 (pair X Y)
```
Now, instead of `A`, `B`, `C` (for example in and-associativity), we use `p0 X`, `p1 X`, `Y` in the equation:
```
axiom (((p0 X) && (p1 X)) && Y) = ((p0 X) && ((p1 X) && Y))
```
To instantiate actual expressions `a`, `b`, `c`, we set `X := (a,b)`, `Y := c`.

Since this is a standard practice in Micromath to pack variables, printer prints them with `--projections` on (on by default). Then it replace `p0` / `p1` applied to a variable by just appending suffix `0` / `1` to that variable. That happens in opposite order, so for example `(p1 (p0 Y)) = Y01`. Similarly, bound variables (explained later) get a similar suffix.

Since we allow packing objects into pairs, and at the same time boolean operations, our objects cannot be just
`{ true, false }`, yet they must still satisfy all the boolean laws. But it is not a problem, there are many other boolean algebras.
Consider for example a domain `D`, and all the finite and cofinite (such that complement is finite) subsets of `D`.
There is a boolean algebra on such subsets where `and` behaves like intersection, and `not` as a complement.

Ultimately, the universe is supposed to represent a set-theoretical universe. We don't have a natural
complement on set-theoretical sets, since large sets (such as the set of all sets) are not allowed. Nevertheless, we can model a boolean algebra on all sets by taking a specific element (say empty set `∅`), and thinking of it as the switch. If `∅` is not there, we are describing the small sets. If `∅` is there, the other elements are only representing the missing elements in the otherwise full class. Boolean `not` is then only flipping the element `∅`. For sets `A`, `B` not containing `∅`, the boolean rules for AND are:

|     `a`   |     `b`   |    `a && b`   |
|-----------|-----------|---------------|
|     `A`   |     `B`   |    `A ∩ B`    |
|     `A`   | `{∅} ∪ B` |    `A \ B`    |
| `{∅} ∪ A` |     `B`   |    `B \ A`    |
| `{∅} ∪ A` | `{∅} ∪ B` | `{∅} ∪ A ∪ B` |

This model is possible for Micromath, but not axiomatically forced (except for constants `false` & `true`).

## Context management

```
# try terms: arity / context / fullcontext
./build-axioms --fragment context - | ./print-dump --kernel --names infix --terms arity -
```

In mathematics, we often need to introduce local variables, binders, ... or state a theorem generally about a formula scheme. In Micromath, we achieve this second-order reasoning by thinking of our objects as functions from an environment to a value `o = V -> V`, where `V` is the actual set-theoretical universe. This means that the full type of kernel functions is `(V -> V) -> (V -> V) -> (V -> V)`.

We think of most of the functions (`pair`, `and`, `not`, ...) as being applied pointwise for example: `pair f g := λ x. rawPair (f x) (g x)`, where `rawPair` is the pair on the underlying universe. This idea is axiomatized as follows:

We introduce two new symbols: constant `ctxId` (constant from the kernel's perspective, but interacting with the context), and binary `ctxComp` (denoted `X ** Y`), satisfying monoid laws:
```
ctxId ** X = X 
X ** ctxId = X 
(A ** B) ** C = A ** (B ** C)
```

The property of "standard constants are applied pointwise" is captured by propagation laws for function composition from the right:
```
axiom ((not X) ** Y) = not (X ** Y)
axiom ((X0 && X1) ** Y) = ((X0 ** Y) && (X1 ** Y))
axiom ((X0, X1) ** Y) = ((X0 ** Y), (X1 ** Y))
axiom (p0 X) ** Y = p0 (X ** Y)
axiom (p1 X) ** Y = p1 (X ** Y)
```

This low-level manipulation doesn't yet directly provide multiple variables at one context. For that, we combine the monoid & pairing machinery, and define `let`, `bvar0`, and `ctxLift` as
```
def bvar0 = p0 ctxId
def ctxTail = p1 ctxId
def (ctxLift X) = (X ** ctxTail)
def (let X Y) = (Y ** (X, ctxId))
```

`let` is a direct example of a second-order function. It can be thought of as a function taking one first-order argument `X : V`, and a second-order argument `Y : V -> V`, and plugs `X` into `Y`. It can be **proven** to satisfy the following:
```
let X bvar0 = X
let X (ctxLift Y) = Y
let X (f Y0 Y1) = f (let X Y0) (let X Y1) for any context-independent (pointwise) function f
```
So `ctxLift` makes its argument independent of the newest bound variable, while `bvar0` refers to that variable.
Such `let` expressions can be nested, for example the expression
```
let a := X; let b := Y; (a, b)
```
can be written using `bvar0` & `ctxLift` as
```
let X (let (ctxLift Y) (ctxLift bvar0, bvar0))
```

Similarly as `let`, some later constants will be considered second-order. With printer option `--terms context`, `--terms fullcontext`, they are displayed more naturally higher-order. Each constant keeps in its metadata if its argument is supposed to capture a bound variable, or not.

A standard function (except the context handling functions above) is considered pure first order,
if it satisfies the context propagation law above.
```
g A B ** X = g (A ** X) (B ** X)
```
Instead, it would be considered e.g. "capturing context variable in its second argument", if it satisfies
```
g A B ** X = g (A ** X) (B ** (bvar0, (ctxLift X)))
```
this would be an implicit assumption, if the printer prints `g` as `g expr1 (b0. expr2)` -- writing second argument of `g` as introducing a bound variable. Note that for all introduced functions in standard axioms, such context propagation is provable. The exact printing algorithm is:

While printing with `--terms context`,
* the printer remembers the current stack of bound variables
* entering a binder argument adds a new bound variable to the context, and prints that as a binder `(b1. argument_body)`
* when encountering `ctxLift` (and the context is nonempty), it doesn't print this function, only removes the last variable from the context
* when encountering `bvar0` (and the context is nonempty), prints the last variable from the context.
* when encountering a free variable (`X`, `Y`, or their projections) under context `b0, b1, .., bn`, we think of the variable as a function taking `n+1` arguments, and write `(X b0 b1 ... bn)`.
* when going inside `ctxComp`, reset the context in its left operand, and keep it in its right.

### More advanced context

While `bvar0`, and `ctxLift` are enough to state the axioms of ZFC, or any first-order statement with already established binders, there are second-order expressions where they are insufficient. Consider the Peano induction axiom (just an illustration, Micromath is based on sets, not Peano):
```
(P zero && all (x. P x => P (succ x))) => all (x. P x)
```
How do we write the `P (succ x)` there, where `P` is a kernel variable (a user name for `X`)? A natural attempt would be `let (succ x) X`, however under context `x`, this translates to `(P x (succ x))`. We would like to insert `ctxLift` somewhere, but wrapping `X` into `ctxLift` drops the argument `(succ x)`, not `x`. Wrapping the entire expressions into `ctxLift` makes `x` in `succ x` inaccessible.

We need to be able to erase the context on deeper levels than just its head. For this, we define (not included in axioms)
```
def (ctxKeep X) = (bvar0, (ctxLift X))
```
for editing the context under head. This definition is supplied on demand by the definition library. It temporarily removes the context head, applies the context transformation provided by its argument, and restores the head back. Together with context composition, and `ctxTail`, this is a standard way of deleting deeper context items:

| Current context        | Expression                                      | Meaning     |
|------------------------|-------------------------------------------------|-------------|
| `b0`, `b1`             | `X ** ctxTail`, `ctxLift X`                     | `(X b0)`    |
| `b0`, `b1`             | `X ** (ctxKeep ctxTail)`                        | `(X b1)`    |
| `b0`, `b1`, `b2`, `b3` | `X ** (ctxKeep (ctxKeep (ctxTail ** ctxTail)))` | `(X b2 b3)` |

With `--terms fullcontext`, the printer understands this representation, as well as `let` used for substitutions into a variable, so it would print
```
(let zero X && all (X => let (succ bvar0) (X ** (ctxKeep ctxTail)))) => all X
```
as the intended
```
((X zero) && (all (b0. (X b0) => (X (succ b0))))) => (all (b0. X b0))
```
Option `--terms context` leaves `ctxKeep` and `ctxTail` explicit; it only resets the printing context inside the argument of `ctxKeep`.

## Equality, ITE & rounding

```
./build-axioms --fragment equality - | ./print-dump --no-numbers -
```

First, we declare `ite C (A,B)` as something that returns `A` if `C` holds, and otherwise it returns `B`.
In theory, we could emulate `ite` by boolean operations as `(C && A) || (!C && B)`, however it remains in the
"fuzzy" boolean fragment.

The entire boolean algebra contains more than `true` & `false`, but we want `ite` to actually
evaluate the condition, and return `A` or `B` only (under a given context), nothing in between.

There should be a homomorphism of boolean algebras `roundBool : V -> {true, false}`. The basic axioms are:

```
axiom X0 = ite true (X0, X1)
axiom (ite (not X) (Y0, Y1)) = ite X (Y1, Y0)
axiom (ite (X0 && X1) (Y0, Y1)) = ite X0 ((ite X1 (Y0, Y1)), Y1)
def (roundBool X) = ite X (true, false)

axiom ((ite X0 X1) ** Y) = ite (X0 ** Y) (X1 ** Y) -- ite is first order, context independent
```

These axioms don't yet provide any guarantee that `roundBool` is not an identity function, the interpretation
```
roundBool X = X
ite C (A,B) = (C && A) || (!C && B)
```
still satisfies them.

The key is a second-order axiom (think of `Y : V -> V`)
```
axiom (Y (ite X0 (X10, X11))) = ite X0 ((Y X10), (Y X11))
```
this says that `ite` can propagate from arbitrary subterm outside. In Lean syntax,
think of something like
```
s!"c: {if c then "true" else "false"}"
```
being equivalent to
```
if c then "c: true" else "c: false"
```

Note: The presented axioms for `ite` are only shown for input that is a valid ordered pair for better readability. The actual axioms are stronger, taking the projections `p0`, `p1` to arbitrary input `A` in `ite C A`. These axioms become equivalent to the low-level axioms by assuming
```
ite C AB = ite C (p0 AB, p1 AB)
```
which can be proven for example from
```
ite (not C) AB = ite C (p1 AB, p0 AB)
```
(actual low-level negation rule)

Finally, we have equality as a relation. Its name is `eq`, its infix representation `(X = Y)`. Here we use `eq` here to distinguish from kernel equality.
Although there already is the equivalence relation `iff` that can provide kernel's `A = B` from `true = A <-> B`, equality must be exact. At a given context, equality returns `true` only if the compared elements are exactly equal, in all the other cases, it must return false. The axioms are:

```
axiom true = (eq X X)         -- introduction, reflexivity
axiom Y = ite (eq X Y) (X, Y) -- elimination through ite
axiom (eq X Y) = roundBool (eq X Y) -- equality must be true or false

axiom ((eq X0 X1) ** Y) = eq (X0 ** Y) (X1 ** Y) -- eq is first order, context independent
```

The most interesting axiom is elimination, connecting `eq` to `ite`. On one hand, (thanks to ite propagation)
this yields the standard Leibniz's law for a second-order `F`:
```
true = ((eq A B) -> (F A) -> (F B))
```
on the other hand, it allows translating `true = (eq a b)` (standard way of stating truthfullness in Micromath) into kernel `a = b`.

## Quantifiers

```
./build-axioms --fragment quantifiers - | ./print-dump -
```
Quantifiers are built using global choice function. It is just worth noting that the quantifier output is by definition always a (rounded) proposition.
The main construction is:
```
declare (choice (b0. X b0))
def (exists (b0. X b0)) = roundBool (X (choice (b0. X b0))) -- exists elimination
axiom true = ((roundBool (Y X)) => (exists (b0. Y b0)))     -- exists introduction
def (all (b0. X b0)) = not (exists (b0. not (X b0)))
```
Using words:
* **Introduction:** if `Y` holds for some `X`, then there exists `b0` for which it holds.
* **Elimination:** if there exists `b0` for which `X` holds, then it holds for an element specifically selected (by a choice function) to hold for `X`.

Besides that, there are helper axioms:
```
axiom (choice X Y) = choice (roundBool X) -- choice is unary & depends only on the input truth value
axiom ((choice X) ** Y) = choice (X ** (bvar0, (ctxLift Y))) -- context propagation
```

and since our functions are by default binary, we define binary versions for `exists`, and `all`
```
def (existsAnd (b0. X b0) (b0. Y b0)) = exists (b0. (X b0) && (Y b0))
def (allImpl (b0. X b0) (b0. Y b0)) = all (b0. (X b0) => (Y b0))
```

## Set theory axioms

```
# try print-dump with / without the switches
./build-axioms --fragment finitary - | ./print-dump --no-omit-true --no-numbers -
```

Set theory is based on the following atomic functions:
* `in X Y`: the main set membership. We (axiomatically) assume it returns a proposition, and propagates through context
* `upair X Y`: unordered `pair`, builds a set with at most two elements
* `powerset X`: (axiomatically) unary
* `iunion X (b0. (Y b0))`: union over an index set (second-order set constructor)

We don't need other context-propagation axioms, since the constructors build the sets exactly, and we assume set extensionality:
```
def (X ⊆ Y) = all (b0. (b0 ∈ X) -> (b0 ∈ Y))
axiom ((X ⊆ Y) && (Y ⊆ X)) = (X = Y)
```
The axioms uniquely defining these constructors then are:
```
axiom (Y ∈ (upair X0 X1)) = ((Y = X0) || (Y = X1))
axiom (Y ∈ (iunion X0 (b0. X1 b0))) = exists (b0. (b0 ∈ X0) && (Y ∈ (X1 b0)))
axiom (X ⊆ Y) = (X ∈ (powerset Y))
```
We assume `false` is the empty set, and `true` the set containing it.
```
axiom false = (X ∈ false)
def (singleton X) = upair X X
axiom true = singleton false
```
They are also denoted `0`, `1` with numeral representation on
```
axiom 0 = (X ∈ 0)
axiom 1 = upair 0 0
```

We also assume regularity: every nonempty set contains an element disjoint with it.
```
def (disjoint X Y) = not (exists (b0. (b0 ∈ X) && (b0 ∈ Y)))
axiom true = ((not (X = false)) => (exists (b0. (b0 ∈ X) && (disjoint b0 X))))
```
and the existence of transitive cover
```
def (bigunion X) = iunion X (b0. b0)
def (isTransitiveSet X) = (bigunion X ⊆ X)
axiom true = exists (b0. X ⊆ b0 && isTransitiveSet b0)
```
Transitive cover is the base for building transitive closure (by intersecting all possible covers).
In ZFC, the existence of a transitive closure is provable, but not without assuming infinity (which we don't necessarily assume). Regularity and the existence of a transitive closure / cover are together equivalent to membership induction
```
(all (b0. (all (b1. b1 ∈ b0 => (X b1))) => (X b0))) => all (b0. X b0)
```

Finally, we add a few standard definitions.
```
def (image X (b0. Y b0)) = iunion X (b0. singleton (Y b0))
def (X ∪ Y) = bigunion (upair X Y)
def two = upair false true
def (cartProd X Y) = iunion X (b0. image Y (b1. (b0, b1)))
```
Other standard definitions are excluded not needed by the axioms, so they are defined later.
```
def (select X (b0. Y b0)) = iunion X (b0. ite (Y b0) ((singleton b0), false))
def (X ∩ Y) = select X (b0. b0 ∈ Y)
```

## Universes

```
./build-axioms --universes 11 - | ./print-dump -
./build-axioms --universes w - | ./print-dump -
./build-axioms --universes V - | ./print-dump -
```

Micromath axiom generator allows setting the theory strength by choosing the number of universes. It can be
* 0, then the universe assumptions don't add any new strength (though it keeps the same skeleton), the theoretical strength is equiconsistent with Peano arithmetic
* 1, this essentially adds axiom of infinity, and makes the theory strength equiconsistent with ZFC
* any other finite number, the default is 999999 as my favorite choice 🙂. The clear advantage of choosing a big fixed number of universes is that it is easy to take a single step down (for example to prove consistency of almost the same theory).
* infinite, that is slightly stronger than systems with hierarchical universes like Lean, or Rocq.
* class-many, that is roughly equivalent to set-theoretic systems assuming that every set is in a Grothendieck universe, such as Mizar, or Megalodon

Now, how the universes are set up.
The idea is to define a single predicate `isUnivBase` (the only part depending on the settings), and then axiomatically introduce a unary, context-independent function `rawUniv X`. We assume that `rawUniv X` is always closed under the set-theoretical constructions (including opaque ordered pair), and is transitive:
```
axiom isTransitiveSet (rawUniv X)
axiom (((X0 ∈ (rawUniv Y)) && (X1 ∈ (rawUniv Y))) => ((X0, X1) ∈ (rawUniv Y)))
axiom (((X0 ∈ (rawUniv Y)) && (X1 ∈ (rawUniv Y))) => ((upair X0 X1) ∈ (rawUniv Y)))
axiom ((Y ∈ (rawUniv X)) => ((powerset Y) ∈ (rawUniv X)))
axiom (((X0 ∈ (rawUniv Y)) && (all (b0. (b0 ∈ X0) -> ((X1 b0) ∈ (rawUniv Y))))) => ((iunion X0 (b0. X1 b0)) ∈ (rawUniv Y)))
```
This means that `rawUniv X` should always form a Grothendieck universe. However, so far none of this guarantees that `rawUniv X` is nonempty, or that they should be distinct.

We define a predicate `isUnivBase`, and assume these properties for the inputs satisfying `isUnivBase`
```
axiom ((isUnivBase X) => (not ((rawUniv X) = 0))) -- nonempty
axiom ((((isUnivBase X) && (isUnivBase Y)) && ((rawUniv X) = (rawUniv Y))) => (X = Y)) -- injective
```

The reason why we call them "raw" is that we don't impose any order on the universes. In fact, Grothendieck universes must always form a linear chain on their own, but the assumption doesn't give anything else than their number.
Lastly, let's look how we build `isUnivBase` of the intended cardinalities.

When the number is finite N, we build a set of size N using `UBD0` & `UBD1` (universe base digit). The purpose of these functions is just to produce a set of size 2x, or 2x+1 from a set of size x. Together, they form a binary base to write the number of universes in, starting with the empty set (`false`, `0`).
```
def (UBD0 X) = cartProd 2 X
def (UBD1 X) = ((UBD0 X) ∪ (singleton (2, 0)))
def (isUnivBase X) = (X ∈ (UBD1 (UBD1 (UBD0 (UBD1 0))))) -- eleven universes
```

When we want omega-many universes, the definition is:
```
def (isUnivBase X) = ((X = 0) || (X ∈ (rawUniv 0)))
```
This definition does two things: first it guarantees that `rawUniv 0` is a nonempty Grothendieck universe.
Hence `rawUniv 0` must be infinite. The smallest nonempty Grothendieck universe is the countable set of all hereditarily finite sets. This guarantees that there are infinitely many universes.

Finally, to get class-many universes, the definition is simple
```
def (isUnivBase X) = true
```
Assuming axiom of global choice (which we assume), all proper classes are equipotent, so existence of class-many Grothendieck universes is equivalent to any unbounded class of universes, usually assumed with "every set is in a Grothendieck universe".

## Numeral representation

```
make definitions/number-demo
# Show a number literal 12345 as a term
./definitions/number-demo 12345 axioms.umd - | ./print-dump --sat -
# Show how number 12345 is built through gradual definitions
./definitions/number-demo 12345 axioms.umd - | ./print-dump --names infix --terms classified -
```

Numbers are already relatively far from axioms, and they have no special treatment from the axioms, nor from the kernel. First, the theory develops (transfinite) recursion, then weak recursion on natural numbers (finite ordinals), and then recursively defined addition & multiplication on integers (negative numbers `- n` represented as `singleton n`).
However, with `--numbers` option on (default), the printer prints numerals natively, so it might be worth explaining how numbers are usually represented, since it differs a bit from standard binary digits. In essence, a numeral is stored in a balanced binary tree of its binary digits, not a list. For example, consider the number 2026, in binary `11111101010`. These digits are grouped like this:
```(1 11) ((11 10) (10 10))```
and written as
```
(4 + (2+1)) * 256 +
  ( ((2+1) * 4 + 2) * 16 + (2 * 4 + 2) )
```
The recursive formula is: `0`,`1`,`2` are constants (also named `false`, `true` & `two` with `--numbers` off).
If the number `n` is higher, find the biggest `e` such that `n >= 2^(2^e)`, and write
```
n = a * 2^(2^e) + b
```
where both `a, b < 2^2^e`. Then write `2^2^e` as iterated squaring, call the representation recursively on `a`, `b`, and simplify in case `a = 1`, or `b = 0`. Furthermore, we define `digiCons_k(X,Y)` as `a * 2^2^k + b`, so the ultimate representation is:
```
digiCons3(  # 2026
  digiCons1(1, digiCons0(1,1)),    # 7
  digiCons2(  # 234
    digiCons1(digiCons0(1,1), 2),  # 14
    digiCons1(2, 2)  # 10
  )
```
The advantage of this representation is sharing common higher digits. We can think of the number as written in binary, but also as written in base 4, base 16, or even base 256 (collapsing the subexpressions). For proving addition & multiplication for digits in base 16 is cached, so the computation doesn't need to enter binary level.
