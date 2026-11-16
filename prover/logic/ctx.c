#include "prover/core/library.h"
#include "prover/core/profile.h"
#include "prover/logic/ctx.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"

Symbol ctx_comp(Symbol a, Symbol b) { return term(context.Comp, a, b); }
Symbol ctx_extend(Symbol value) { return term(boolean.Pair, value, context.Id); }
Symbol ctx_let(Symbol value, Symbol body) { return term(context.Let, value, body); }
Symbol ctx_lift(Symbol value) { return unary(context.Lift, value); }
Symbol ctx_keep(Symbol map) { return unary(prover_ctx_keep(), map); }
Symbol ctx_bvar(unsigned index) {
  Symbol result = context.Bvar0;
  while (index--) result = ctx_lift(result);
  return result;
}

PROFILE_PROOF(ctx_left_identity, (Symbol a), (a)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
    proof_equation_symm(proof_instantiate(context.left_identity, a, Y)));
}

PROFILE_PROOF(ctx_right_identity, (Symbol a), (a)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
    proof_equation_symm(proof_instantiate(context.right_identity, a, Y)));
}

PROFILE_PROOF(ctx_associative, (Symbol a, Symbol b, Symbol c), (a, b, c)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
    proof_equation(proof_instantiate3(context.associative, a, b, c)));
}

PROFILE_PROOF(ctx_let_ite, (Symbol c, Symbol a, Symbol b, Symbol body), (c, a, b, body)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol arguments = term(boolean.Pair, c, term(boolean.Pair, a, b));
  return theory_scratch_return(mark,
    proof_equation(proof_instantiate(context.let_ite, arguments, body)));
}

bool ctx_is_pointwise(Symbol f) {
  if (f == X || f == Y || f == boolean.True || f == boolean.False ||
      axioms_ctx_congruence(f)) return true;
  Theorem definition = theory_node(f).definition;
  if (!definition) return false;
  ThmBody d = *get_thm(definition);
  return ctx_is_pointwise(d.f) && ctx_is_pointwise(d.x) && ctx_is_pointwise(d.y);
}

PROFILE_PROOF(ctx_congruence, (Symbol f, Symbol a, Symbol b, Symbol env), (f, a, b, env)) {
  ScratchMark mark = theory_scratch_mark();
  if (f == X || f == Y)
    return theory_scratch_return(mark, proof_refl(ctx_comp(f == X ? a : b, env)));
  if (f == boolean.False) return theory_scratch_return(mark, ctx_false(env));
  if (f == boolean.True) return theory_scratch_return(mark, ctx_true(env));
  Theorem primitive = axioms_ctx_congruence(f);
  if (primitive) {
    Theorem instance = theory_node(f).unary ? proof_instantiate(primitive, a, env)
                                          : proof_instantiate3(primitive, a, b, env);
    return theory_scratch_return(mark, proof_equation(instance));
  }
  theory_require(ctx_is_pointwise(f), "context propagation needs a pointwise definition or law");
  ThmBody d = *get_thm(theory_node(f).definition);
  Theorem result = proof_congruence(context.Comp, proof_expand_once(f, a, b), proof_refl(env));
  result = proof_trans(result, ctx_congruence(d.f, term(d.x, a, b), term(d.y, a, b), env));
  Theorem first = ctx_congruence(d.x, a, b, env);
  Theorem second = d.x == d.y ? first : ctx_congruence(d.y, a, b, env);
  result = proof_trans(result, proof_congruence(d.f, first, second));
  Theorem folded = proof_symm(proof_expand_once(f, ctx_comp(a, env), ctx_comp(b, env)));
  return theory_scratch_return(mark, proof_trans(result, folded));
}

PROFILE_PROOF(ctx_congruence_unary, (Symbol f, Symbol a, Symbol env), (f, a, env)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, ctx_congruence(f, a, a, env));
}

PROFILE_PROOF(ctx_let_congruence, (Symbol f, Symbol value, Symbol a, Symbol b), (f, value, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_expand(context.Let, value, term(f, a, b));
  result = proof_trans(result, ctx_congruence(f, a, b, ctx_extend(value)));
  Theorem first = proof_symm(proof_expand(context.Let, value, a));
  Theorem second = a == b ? first : proof_symm(proof_expand(context.Let, value, b));
  return theory_scratch_return(mark, proof_trans(result, proof_congruence(f, first, second)));
}

PROFILE_PROOF(ctx_false, (Symbol env), (env)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol a = context.Id, na = unary(boolean.Not, a), composed = ctx_comp(a, env);
  /* False = a and not(a); distribute composition and use complement again.
   * A formal constant alone would not justify context invariance. */
  Theorem complement = proof_equation(proof_instantiate(boolean.complement, a, Y));
  Theorem result = proof_congruence(context.Comp, complement, proof_refl(env));
  result = proof_trans(result, ctx_congruence(boolean.And, a, na, env));
  result = proof_trans(result, proof_congruence(boolean.And, proof_refl(composed),
                                              ctx_congruence_unary(boolean.Not, a, env)));
  complement = proof_equation(proof_instantiate(boolean.complement, composed, Y));
  return theory_scratch_return(mark, proof_trans(result, proof_symm(complement)));
}

PROFILE_PROOF(ctx_true, (Symbol env), (env)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = ctx_congruence_unary(boolean.Not, boolean.False, env);
  Theorem stable = ctx_false(env);
  return theory_scratch_return(mark,
    proof_trans(result, proof_congruence(boolean.Not, stable, stable)));
}

PROFILE_PROOF(ctx_transport, (Theorem truth, Symbol env), (truth, env)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(truth);
  theory_require(h.out == boolean.True && h.x == X && h.y == Y,
                 "context transport expects True=p(X,Y)");
  Theorem result = proof_trans(proof_symm(ctx_true(env)),
    proof_congruence(context.Comp, truth, proof_refl(env)));
  return theory_scratch_return(mark, result);
}

static Theorem stack_projection_derive(Symbol f, Symbol a, Symbol tail, Symbol unused) {
  (void)unused;
  ScratchMark mark=theory_scratch_mark();
  Symbol env=term(boolean.Pair,a,tail);
  Theorem result=ctx_congruence(f,context.Id,context.Id,env);
  Theorem identity=ctx_left_identity(env);
  return theory_scratch_return(mark,proof_trans(result,proof_congruence(f,identity,identity)));
}
Theorem ctx_stack_projection(Symbol value, Symbol tail, bool second) {
  ProofRecipe recipe={.name="schema context stack projection",.arity=2,.equation=true,
    .derive_for=stack_projection_derive,.parameter=second ? boolean.P1 : boolean.P0};
  return proof_recipe_apply(&recipe,value,tail,Y);
}
static Theorem stack_lift_derive(Symbol body, Symbol value, Symbol tail) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=term(boolean.Pair,value,tail);
  Theorem result=proof_congruence(context.Comp,proof_expand(context.Lift,body,body),proof_refl(env));
  result=proof_trans(result,ctx_associative(body,context.Tail,env));
  return theory_scratch_return(mark,proof_trans(result,
    proof_congruence(context.Comp,proof_refl(body),ctx_stack_projection(value,tail,true))));
}
Theorem ctx_stack_lift(Symbol body, Symbol value, Symbol tail) {
  static const ProofRecipe recipe={.name="schema context stack lift",.arity=3,
    .equation=true,.derive=stack_lift_derive};
  return proof_recipe_apply(&recipe,body,value,tail);
}

/* Transport an evaluated body across an extra binder. An older application
 * f(X,X) may precede registration of f's unary law, so align that alias by
 * its definition before composing the equations. */
Theorem ctx_stack_lift_evaluated(Symbol body,Symbol value,Symbol tail,Theorem evaluated) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=ctx_stack_lift(body,value,tail);
  if(get_thm(result)->f!=get_thm(evaluated)->out) {
    Theorem definition=theory_node(body).definition;
    theory_require(definition!=0,"lift body definition for unary alignment");
    Theorem bridge=proof_congruence(context.Comp,proof_equation(definition),proof_refl(tail));
    theory_require(get_thm(bridge)->out==get_thm(result)->f && get_thm(bridge)->f==get_thm(evaluated)->out,
      "lift unary alignment");
    result=proof_trans(result,bridge);
  }
  return theory_scratch_return(mark,proof_trans(result,evaluated));
}

static Theorem normalize_uncached(Symbol body, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  if (body == context.Id) return theory_scratch_return(mark, ctx_left_identity(env));
  if (env == context.Id) return theory_scratch_return(mark, ctx_right_identity(body));
  if (body == boolean.False) return theory_scratch_return(mark, ctx_false(env));
  if (body == boolean.True) return theory_scratch_return(mark, ctx_true(env));
  Theorem env_definition=theory_node(env).definition;
  ThmBody stack=env==boolean.Pair ? (ThmBody){env,env,X,Y} :
    env_definition ? *get_thm(env_definition) : (ThmBody){0};
  if (stack.f==boolean.Pair) {
    if (body==context.Bvar0 || body==context.Tail)
      return theory_scratch_return(mark,ctx_stack_projection(stack.x,stack.y,body==context.Tail));
    Theorem body_definition=theory_node(body).definition;
    if (body_definition && get_thm(body_definition)->f==context.Lift) {
      Symbol inner=get_thm(body_definition)->x;
      return theory_scratch_return(mark,ctx_stack_lift_evaluated(inner,stack.x,stack.y,ctx_normalize(inner,stack.y)));
    }
  }
  /* A bare primitive is also its application to the kernel projections;
   * unary primitives use the usual duplicated first argument. */
  if (axioms_ctx_congruence(body))
    return theory_scratch_return(mark,
      ctx_congruence(body, X, theory_node(body).unary ? X : Y, env));
  Theorem definition = theory_node(body).definition;
  if (definition) {
    ThmBody d = *get_thm(definition);
    if (d.f == context.Comp) {
      Theorem result = ctx_associative(d.x, d.y, env);
      Theorem inner = ctx_normalize(d.y, env);
      Symbol next = get_thm(inner)->f;
      result = proof_trans(result, proof_congruence(context.Comp, proof_refl(d.x), inner));
      return theory_scratch_return(mark, proof_trans(result, ctx_normalize(d.x, next)));
    }
    if (ctx_is_pointwise(d.f)) {
      Theorem result = ctx_congruence(d.f, d.x, d.y, env);
      Theorem first = ctx_normalize(d.x, env);
      Theorem second = d.x == d.y ? first : ctx_normalize(d.y, env);
      return theory_scratch_return(mark,
        proof_trans(result, proof_congruence(d.f, first, second)));
    }
    if (theory_node(d.f).definition) {
      /* Binding functions are not pointwise. Expand them to composition
       * before pushing the environment through the resulting expression. */
      Theorem expanded = proof_expand(d.f, d.x, d.y);
      Symbol next = get_thm(expanded)->f;
      Theorem result = proof_congruence(context.Comp, expanded, proof_refl(env));
      return theory_scratch_return(mark, proof_trans(result, ctx_normalize(next, env)));
    }
  }
  /* An arbitrary free leaf or unsupported opaque application can depend
   * on its environment. Leave its composition explicit. */
  return theory_scratch_return(mark, proof_refl(ctx_comp(body, env)));
}

PROFILE_PROOF(ctx_normalize, (Symbol body, Symbol env), (body, env)) {
  ProofCacheKey key={PROOF_CACHE_CONTEXT,body,env,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  result=normalize_uncached(body,env);
  /* Imported unary applications can predate the unary registration. The
   * fast rules use the canonical application, but callers compose equations
   * about the original node. Preserve that exact left endpoint. */
  Symbol requested=ctx_comp(body,env);
  if(get_thm(result)->out!=requested) {
    Theorem definition=theory_node(body).definition;
    theory_require(definition!=0,"context normalization input alias definition");
    Theorem bridge=proof_congruence(context.Comp,proof_equation(definition),proof_refl(env));
    theory_require(get_thm(bridge)->out==requested && get_thm(bridge)->f==get_thm(result)->out,
                   "context normalization input alias alignment");
    result=proof_trans(bridge,result);
  }
  proof_cache_put(key,result,started);
  return result;
}

PROFILE_PROOF(ctx_assign, (Symbol value, Symbol body), (value, body)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem expanded = proof_expand(context.Let, value, body);
  return theory_scratch_return(mark,
    proof_trans(expanded, ctx_normalize(body, ctx_extend(value))));
}

static Theorem lift_context_derive(Symbol a, Symbol env, Symbol unused) {
  (void)unused;
  Symbol keep = term(boolean.Pair, context.Bvar0, ctx_lift(env));
  Theorem left = proof_congruence(
      context.Comp, proof_expand(context.Lift, a, a), proof_refl(keep));
  left = proof_trans(left, ctx_associative(a, context.Tail, keep));
  left = proof_trans(
      left, proof_congruence(
                context.Comp, proof_refl(a),
                ctx_stack_projection(context.Bvar0, ctx_lift(env), true)));
  left =
      proof_trans(left, proof_congruence(context.Comp, proof_refl(a),
                                         proof_expand(context.Lift, env, env)));
  left = proof_trans(left, proof_symm(ctx_associative(a, env, context.Tail)));
  Symbol result = ctx_comp(a, env);
  return proof_trans(left,
                     proof_symm(proof_expand(context.Lift, result, result)));
}
Theorem ctx_lift_context(Symbol a, Symbol env) {
  static const ProofRecipe r = {.name = "lift preserved context.v1",
                                .arity = 2,
                                .derive = lift_context_derive,
                                .equation = true};
  return proof_recipe_apply(&r, a, env, Y);
}
static Theorem let_context_derive(Symbol a, Symbol b, Symbol env) {
  Symbol extension = ctx_extend(a),
         keep = term(boolean.Pair, context.Bvar0, ctx_lift(env)),
         ae = ctx_comp(a, env);
  Theorem l = proof_congruence(context.Comp, proof_expand(context.Let, a, b),
                               proof_refl(env));
  l = proof_trans(l, ctx_associative(b, extension, env));
  Theorem lm = ctx_congruence(boolean.Pair, a, context.Id, env);
  lm = proof_trans(lm, proof_congruence(boolean.Pair, proof_refl(ae),
                                        ctx_left_identity(env)));
  l = proof_trans(l, proof_congruence(context.Comp, proof_refl(b), lm));
  Theorem r = proof_expand(context.Let, ae, ctx_comp(b, keep));
  r = proof_trans(r, ctx_associative(b, keep, ctx_extend(ae)));
  Theorem rm = ctx_normalize(keep, ctx_extend(ae));
  r = proof_trans(r, proof_congruence(context.Comp, proof_refl(b), rm));
  return proof_trans(l, proof_symm(r));
}
Theorem ctx_let_context(Symbol a, Symbol body, Symbol env) {
  static const ProofRecipe recipe = {.name = "let composed context.v1",
                                     .arity = 3,
                                     .derive = let_context_derive,
                                     .equation = true};
  return proof_recipe_apply(&recipe, a, body, env);
}
