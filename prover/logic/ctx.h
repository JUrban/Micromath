#ifndef MICROMATH_PROVER_LOGIC_CTX_H
#define MICROMATH_PROVER_LOGIC_CTX_H

#include "prover/logic/bool.h"

/* A * B means A composed with B: (A * B)(rho) = A(B(rho)).
 * Kernel application f(X,Y) and this environment composition are distinct. */
Symbol ctx_comp(Symbol a, Symbol b);
Symbol ctx_extend(Symbol value); /* pair(value,ctxId) */
Symbol ctx_let(Symbol value, Symbol body);
Symbol ctx_lift(Symbol value);
Symbol ctx_keep(Symbol map); /* pair(bvar0,ctxLift(map)): preserve the head, map the tail */
Symbol ctx_bvar(unsigned index); /* bvar(n+1) = ctxLift(bvar(n)) */

Theorem ctx_left_identity(Symbol a);           /* ctxId * a = a */
Theorem ctx_right_identity(Symbol a);          /* a * ctxId = a */
Theorem ctx_associative(Symbol a, Symbol b, Symbol c);
/* (a*b)*c = a*(b*c) */
Theorem ctx_let_ite(Symbol c, Symbol a, Symbol b, Symbol body);
/* let(ite(c,a,b),body) = ite(c,let(a,body),let(b,body)).
 * This instantiates the single axiom used to derive ite congruences. */
/* keep below is the explicit pair(bvar0,ctxLift(env)), with no pair eta. */
Theorem ctx_let_context(Symbol a, Symbol body, Symbol env);
/* let(a,body) ** env = let(a ** env, body ** keep(env)). */
Theorem ctx_lift_context(Symbol body, Symbol env);
/* ctxLift(body) ** keep(env) = ctxLift(body ** env). */
Theorem ctx_false(Symbol env);                 /* False * env = False */
Theorem ctx_true(Symbol env);                  /* True * env = True */
Theorem ctx_transport(Theorem truth, Symbol env);
/* True=p(X,Y) -> True=(p * env)(X,Y). No invariance of p is assumed. */

/* Uniform pointwise propagation, including definitions built from pointwise
 * operations. These are not ite propagation laws. ctxId, ctxComp, let,
 * ctxLift, ctxKeep, and bvar0 are not pointwise operations in their formal arguments.
 * In particular, formal-constant metadata does NOT imply context stability. */
bool ctx_is_pointwise(Symbol f);
Theorem ctx_congruence(Symbol f, Symbol a, Symbol b, Symbol env);
/* f(a,b) * env = f(a*env,b*env) */
Theorem ctx_congruence_unary(Symbol f, Symbol a, Symbol env);
Theorem ctx_let_congruence(Symbol f, Symbol value, Symbol a, Symbol b);
/* let(value,f(a,b)) = f(let(value,a),let(value,b)); f must be pointwise. */

/* Push composition through supported operations, use monoid laws and
 * pairing, and expand binding definitions. Opaque expression leaves remain
 * composed with env; their environment dependence is never assumed away.
 * All results use the normal scratch lifetime. */
/* Derived cancellation on an explicit pair; the tail may be arbitrary. */
Theorem ctx_stack_projection(Symbol value, Symbol tail, bool second);
/* (second ? Tail : bvar0) * pair(value,tail) = (second ? tail : value) */
Theorem ctx_stack_lift_evaluated(Symbol body,Symbol value,Symbol tail,Theorem evaluated);
Theorem ctx_stack_lift(Symbol body, Symbol value, Symbol tail);
/* ctxLift(body) * pair(value,tail) = body * tail */
Theorem ctx_normalize(Symbol body, Symbol env);
Theorem ctx_assign(Symbol value, Symbol body);
/* let(value,body) = the expression obtained by composing body with
 * pair(value,ctxId) and normalizing. In particular:
 *   let(value,bvar0) = value
 *   let(value,ctxLift(free)) = free. */

#endif
