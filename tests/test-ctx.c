#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include "prover/logic/ctx.h"
#include "prover/logic/ite.h"

static unsigned checks;

static void equality(Theorem t, Symbol left, Symbol right) {
  ThmBody body = *get_thm(t);
  if (body.out != left || body.f != right || body.x != X || body.y != Y) {
    fprintf(stderr, "Unexpected context theorem %llu after %u checks: ", (unsigned long long)t, checks);
    print_thm(t);
    fprintf(stderr, "Expected symbol IDs %llu = %llu(X,Y)\n",
            (unsigned long long)left, (unsigned long long)right);
    if (theory_node(right).definition) print_thm(theory_node(right).definition);
    theory_require(false, "context theorem body");
  }
  ++checks;
}

static void propagation(Symbol f, Symbol a, Symbol b, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  theory_require(ctx_is_pointwise(f), "pointwise operation recognized");
  equality(ctx_congruence(f, a, b, env), ctx_comp(term(f, a, b), env),
           term(f, ctx_comp(a, env), ctx_comp(b, env)));
  theory_scratch_reset(mark);
}

static void assignment(Symbol value, Symbol body, Symbol expected) {
  ScratchMark mark = theory_scratch_mark();
  equality(ctx_assign(value, body), ctx_let(value, body), expected);
  theory_scratch_reset(mark);
}

static void substitutions(Symbol a, Symbol b, Symbol c) {
  ScratchMark mark = theory_scratch_mark();
  Symbol v0 = ctx_bvar(0), v1 = ctx_bvar(1), v2 = ctx_bvar(2);
  Symbol free = ctx_lift(b);
  assignment(a, v0, a);
  assignment(a, free, b);
  assignment(a, term(boolean.And, v0, free), term(boolean.And, a, b));

  /* Keep the equality guard inside ite; composition transforms it along
   * with the branches, without assuming any guard is rounded. */
  Symbol body = ite(term(equality_axioms.Eq, v0, free),
                    term(boolean.Pair, unary(boolean.Not, v0), free),
                    term(boolean.And, v0, free));
  Symbol expected = ite(term(equality_axioms.Eq, a, b),
                        term(boolean.Pair, unary(boolean.Not, a), b),
                        term(boolean.And, a, b));
  assignment(a, body, expected);

  /* Outer assignment binds bvar1 inside the inner body, while the inner
   * assignment binds bvar0. Its value is evaluated in the outer context. */
  assignment(a, ctx_let(free, term(boolean.Pair, v0, v1)), term(boolean.Pair, b, a));
  assignment(a, ctx_let(unary(boolean.Not, v0), term(boolean.Pair, v0, v1)),
             term(boolean.Pair, unary(boolean.Not, a), a));

  Symbol triple = term(boolean.Pair, v0, term(boolean.Pair, v1, v2));
  Symbol nested = ctx_let(ctx_lift(b), ctx_let(ctx_lift(ctx_lift(c)), triple));
  assignment(a, nested, term(boolean.Pair, c, term(boolean.Pair, b, a)));

  /* An opaque unlifted variable still observes the extended environment. */
  assignment(a, b, b == boolean.True || b == boolean.False ? b : ctx_comp(b, ctx_extend(a)));
  assignment(a, boolean.True, boolean.True);
  assignment(a, boolean.False, boolean.False);
  equality(ctx_normalize(context.Id, ctx_extend(a)),
           ctx_comp(context.Id, ctx_extend(a)), ctx_extend(a));
  theory_scratch_reset(mark);
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();

  Symbol a = theory_opaque("A"), b = theory_opaque("B"), c = theory_opaque("C");
  Symbol env = theory_opaque("environment");
  ScratchMark mark = theory_scratch_mark();
  Symbol keep = term(boolean.Pair, context.Bvar0, ctx_lift(env));
  equality(ctx_let_context(a, b, env), ctx_comp(ctx_let(a, b), env),
           ctx_let(ctx_comp(a, env), ctx_comp(b, keep)));
  equality(ctx_lift_context(a, env), ctx_comp(ctx_lift(a), keep),
           ctx_lift(ctx_comp(a, env)));
  equality(ctx_left_identity(a), ctx_comp(context.Id, a), a);
  equality(ctx_right_identity(a), ctx_comp(a, context.Id), a);
  equality(ctx_associative(a, b, c), ctx_comp(ctx_comp(a, b), c),
           ctx_comp(a, ctx_comp(b, c)));
  equality(ctx_stack_projection(a,env,false),ctx_comp(context.Bvar0,term(boolean.Pair,a,env)),a);
  equality(ctx_stack_projection(a,env,true),ctx_comp(context.Tail,term(boolean.Pair,a,env)),env);
  equality(ctx_stack_lift(b,a,env),ctx_comp(ctx_lift(b),term(boolean.Pair,a,env)),ctx_comp(b,env));
  equality(ctx_normalize(context.Bvar0,boolean.Pair),ctx_comp(context.Bvar0,boolean.Pair),X);
  equality(ctx_normalize(context.Tail,boolean.Pair),ctx_comp(context.Tail,boolean.Pair),Y);
  equality(ctx_normalize(ctx_lift(b),boolean.Pair),ctx_comp(ctx_lift(b),boolean.Pair),ctx_comp(b,Y));
  /* A dump may retain Lift(X,X) as a distinct node from unary Lift. */
  Theorem aliasDefinition=theory_reserve(1);
  Symbol liftAlias=new_node_def(context.Lift,X,X,aliasDefinition);
  theory_import_node(liftAlias,"oldLiftApplication",aliasDefinition);
  Symbol aliasEnvironment=ctx_extend(a);
  equality(ctx_normalize(liftAlias,aliasEnvironment),ctx_comp(liftAlias,aliasEnvironment),X);
  Symbol projectedAlias=unary(boolean.P0,liftAlias);
  equality(ctx_normalize(projectedAlias,aliasEnvironment),ctx_comp(projectedAlias,aliasEnvironment),boolean.P0);
  /* An arbitrary environment cannot be silently treated as a pair. */
  equality(ctx_normalize(context.Bvar0,env),ctx_comp(context.Bvar0,env),unary(boolean.P0,env));
  /* The new law also applies to opaque bodies. Its instantiation does not
   * assume that the body is a known pointwise syntactic operation. */
  equality(ctx_let_ite(c, a, b, env), ctx_let(ite(c, a, b), env),
           ite(c, ctx_let(a, env), ctx_let(b, env)));
  equality(ctx_let_ite(X, a, b, Y), ctx_let(ite(X, a, b), Y),
           ite(X, ctx_let(a, Y), ctx_let(b, Y)));
  equality(proof_equation(proof_app(context.Id, a, b)), context.Id, context.Id);
  equality(proof_equation(proof_app(context.Bvar0, a, b)), context.Bvar0, context.Bvar0);
  equality(proof_equation(proof_app(context.Tail, a, b)), context.Tail, context.Tail);
  equality(proof_equation(proof_app(context.Lift, a, b)), ctx_lift(a), ctx_lift(a));
  equality(proof_equation(proof_app(prover_ctx_keep(), a, b)), ctx_keep(a), ctx_keep(a));

  /* Mapping under a preserved head needs no pointwise law for the map,
   * and no pair eta law for the arbitrary ambient environment. */
  Symbol stack = term(boolean.Pair, b, env);
  equality(ctx_normalize(ctx_keep(a), stack), ctx_comp(ctx_keep(a), stack),
           term(boolean.Pair, b, ctx_comp(a, env)));
  Symbol erase = ctx_keep(context.Tail);
  stack = term(boolean.Pair, c, term(boolean.Pair, b, env));
  Symbol retained = term(boolean.Pair, c, env);
  equality(ctx_normalize(erase, stack), ctx_comp(erase, stack), retained);
  equality(ctx_normalize(ctx_comp(a, erase), stack), ctx_comp(ctx_comp(a, erase), stack),
           ctx_comp(a, retained));
  Symbol erase_two = ctx_keep(ctx_keep(ctx_comp(context.Tail, context.Tail)));
  stack = term(boolean.Pair, c, term(boolean.Pair, b,
          term(boolean.Pair, a, term(boolean.Pair, a, env))));
  retained = term(boolean.Pair, c, term(boolean.Pair, b, env));
  equality(ctx_normalize(erase_two, stack), ctx_comp(erase_two, stack), retained);
  equality(ctx_normalize(ctx_keep(context.Id), env), ctx_comp(ctx_keep(context.Id), env),
           term(boolean.Pair, unary(boolean.P0, env), unary(boolean.P1, env)));
  theory_scratch_reset(mark);

  Symbol composite = ite(X, boolean.And, unary(boolean.Not, Y));
  Symbol functions[] = { X, Y, boolean.True, boolean.False, boolean.Not, boolean.And,
    boolean.Pair, boolean.P0, boolean.P1, conditional.Ite, equality_axioms.Eq,
    boolean.Or, boolean.Impl, prover_iff(), prover_xor(), composite, ite_round(X) };
  for (size_t i = 0; i < sizeof(functions) / sizeof(functions[0]); ++i) {
    propagation(functions[i], a, b, env);
    propagation(functions[i], X, Y, ctx_extend(a));
  }
  Symbol nonpointwise[] = { context.Id, context.Comp, context.Bvar0, context.Tail,
                            context.Lift, prover_ctx_keep(), context.Let, a };
  for (size_t i = 0; i < sizeof(nonpointwise) / sizeof(nonpointwise[0]); ++i)
    theory_require(!ctx_is_pointwise(nonpointwise[i]), "context-dependent operations are not pointwise");
  theory_require(axioms_ctx_congruence(context.Comp) == 0 &&
                 axioms_ctx_congruence(boolean.Or) == 0,
                 "composition has no ite law; defined propagation has no extra axioms");

  mark = theory_scratch_mark();
  equality(ctx_normalize(ite(c, a, b), env), ctx_comp(ite(c, a, b), env),
           ite(ctx_comp(c, env), ctx_comp(a, env), ctx_comp(b, env)));
  equality(ctx_normalize(boolean.And, env), ctx_comp(boolean.And, env),
           term(boolean.And, ctx_comp(X, env), ctx_comp(Y, env)));
  equality(ctx_normalize(boolean.Not, env), ctx_comp(boolean.Not, env),
           unary(boolean.Not, ctx_comp(X, env)));
  theory_scratch_reset(mark);
  substitutions(a, b, c);
  substitutions(X, Y, c);
  substitutions(boolean.True, boolean.False, context.Id);

  /* Warm definitions above, then ensure repeated proofs retain no steps. */
  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (unsigned i = 0; i < 5; ++i) {
    substitutions(a, b, c);
    propagation(composite, a, b, env);
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols,
                 "context proofs retain no intermediate theorems");
  theory_require(theory_scratch_mark() == 0, "context scratch released");

  printf("Passed %u context theorem checks: composition, propagation, substitution, and nested bindings.\n", checks);
  printf("Repeated proofs add no reserved slots; peak live scratch = %zu slots.\n", theory_scratch_peak());
  return 0;
}
