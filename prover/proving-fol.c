#include "proof-profile.h"
#include "proving-fol.h"
#include "proving-set-context.h"
#include "proof-cache.h"
#include "proof-recipes.h"

static ThmBody app(Symbol value, Symbol operation) {
  if (value == operation)
    return (ThmBody){value, operation, X, theory_node(operation).unary ? X : Y};
  Theorem d = theory_node(value).definition;
  theory_require(d != 0, "expected a quantified application");
  ThmBody h = *get_thm(d);
  theory_require(h.f == operation, "unexpected quantified operation");
  return h;
}

static Theorem quant_definition(Symbol formula, bool existential) {
  ScratchMark mark = theory_scratch_mark();
  Symbol unary_op = existential ? quantifiers.Exists : quantifiers.All;
  Symbol binary_op = existential ? quantifiers.ExistsAnd : quantifiers.AllImpl;
  if (formula == unary_op)
    return theory_scratch_return(mark, proof_refl(formula));
  if (formula == binary_op) {
    Theorem result = existential ? quant_exists_and_definition(X, Y) : quant_all_implies_definition(X, Y);
    return theory_scratch_return(mark, result);
  }
  Theorem d = theory_node(formula).definition;
  theory_require(d != 0, "expected a quantifier");
  ThmBody h = *get_thm(d);
  if (h.f == unary_op)
    return theory_scratch_return(mark, proof_refl(formula));
  theory_require(h.f == binary_op, "expected the requested quantifier");
  return theory_scratch_return(mark, existential ? quant_exists_and_definition(h.x, h.y)
                                                 : quant_all_implies_definition(h.x, h.y));
}

Symbol fol_body(Symbol quantified, bool existential) {
  Symbol unary_op=existential ? quantifiers.Exists : quantifiers.All;
  Symbol binary_op=existential ? quantifiers.ExistsAnd : quantifiers.AllImpl;
  Symbol connective=existential ? boolean.And : boolean.Impl;
  if (quantified==unary_op) return X;
  if (quantified==binary_op) return connective;
  Theorem definition=theory_node(quantified).definition;
  theory_require(definition!=0,"expected a quantifier");
  ThmBody h=*get_thm(definition);
  theory_require(h.f==unary_op || h.f==binary_op,"expected the requested quantifier");
  return h.f==unary_op ? h.x : term(connective,h.x,h.y);
}

Symbol fol_witness(Symbol quantified, bool existential) {
  Symbol body = fol_body(quantified, existential);
  return quant_choice(existential ? body : unary(boolean.Not, body));
}

/* All environments used here are actual finite stacks of bindings ending
 * in Id. Tail^depth is a checked left inverse; no pair eta law is used. */
static Symbol environment_inverse(Symbol env) {
  Symbol inverse = context.Id, tail = env;
  while (tail != context.Id) {
    ThmBody h = app(tail, boolean.Pair);
    tail = h.y;
    inverse = inverse == context.Id ? context.Tail : ctx_comp(context.Tail, inverse);
  }
  return inverse;
}

static bool connective(Symbol op) {
  return op == boolean.Not || op == boolean.And || op == boolean.Or || op == boolean.Impl ||
         op == boolean.Iff || op == boolean.Xor;
}

static Theorem evaluate_in(Symbol formula, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  if (env == context.Id)
    return theory_scratch_return(mark,ctx_right_identity(formula));
  if (formula == boolean.True || formula == boolean.False)
    return theory_scratch_return(mark, ctx_normalize(formula, env));
  ThmBody h;
  if (formula == quantifiers.All || formula == quantifiers.Exists || formula == quantifiers.AllImpl ||
      formula == quantifiers.ExistsAnd || connective(formula))
    h = (ThmBody){formula, formula, X, theory_node(formula).unary ? X : Y};
  else {
    Theorem d = theory_node(formula).definition;
    if (!d)
      return theory_scratch_return(mark, ctx_normalize(formula, env));
    h = *get_thm(d);
  }
  if (h.f == quantifiers.AllImpl || h.f == quantifiers.ExistsAnd) {
    Theorem expanded = quant_definition(formula, h.f == quantifiers.ExistsAnd);
    Symbol next = get_thm(expanded)->f;
    Theorem result = proof_congruence(context.Comp, expanded, proof_refl(env));
    return theory_scratch_return(mark, proof_trans(result, evaluate_in(next, env)));
  }
  if (h.f == quantifiers.All || h.f == quantifiers.Exists) {
    Symbol inverse = environment_inverse(env);
    Theorem law = ctx_normalize(inverse, env);
    return theory_scratch_return(mark, h.f == quantifiers.All ? quant_all_compose(h.x, env, inverse, law)
                                                              : quant_exists_compose(h.x, env, inverse, law));
  }
  if (h.f == context.Lift) {
    Theorem d=theory_node(env).definition;
    ThmBody stack=env==boolean.Pair ? (ThmBody){env,env,X,Y} : d ? *get_thm(d) : (ThmBody){0};
    if (stack.f==boolean.Pair)
      return theory_scratch_return(mark,proof_trans(ctx_stack_lift(h.x,stack.x,stack.y),evaluate_in(h.x,stack.y)));
    /* Remove one binding before evaluating the lifted expression. Pushing
     * it through ctx_normalize would expand an image to opaque iunion and
     * lose the set-context normalization needed under nested quantifiers. */
    Theorem expanded=proof_expand(context.Lift,h.x,h.y);
    Theorem result=proof_congruence(context.Comp,expanded,proof_refl(env));
    result=proof_trans(result,ctx_associative(h.x,context.Tail,env));
    Theorem tail=ctx_normalize(context.Tail,env);
    result=proof_trans(result,proof_congruence(context.Comp,proof_refl(h.x),tail));
    return theory_scratch_return(mark,proof_trans(result,evaluate_in(h.x,get_thm(tail)->f)));
  }
  if (h.f == sets.Image) {
    /* Images are not primitive pointwise operations. Transport them using
     * extensionality and the checked left inverse of the binding stack. */
    Symbol inverse = environment_inverse(env);
    Theorem result = set_image_compose(h.x,h.y,env,inverse,ctx_normalize(inverse,env));
    Symbol shifted = term(boolean.Pair,context.Bvar0,ctx_lift(env));
    Theorem first = evaluate_in(h.x,env), second = ctx_normalize(h.y,shifted);
    return theory_scratch_return(mark,proof_trans(result,proof_congruence(sets.Image,first,second)));
  }
  if (connective(h.f) || h.f == equality_axioms.Eq || h.f == sets.In) {
    Theorem result = ctx_congruence(h.f, h.x, h.y, env);
    Theorem first = evaluate_in(h.x, env), second = h.x == h.y ? first : evaluate_in(h.y, env);
    return theory_scratch_return(mark, proof_trans(result, proof_congruence(h.f, first, second)));
  }
  return theory_scratch_return(mark, ctx_normalize(formula, env));
}

static Theorem rounded_context_derive(Symbol f, Symbol a, Symbol b, Symbol env) {
  ScratchMark mark=theory_scratch_mark();
  if (f==equality_axioms.Eq || f==sets.In)
    return theory_scratch_return(mark,logic_round_result(ctx_congruence(f,a,b,env)));
  Theorem result=ite_rewrite(ctx_congruence(f,a,b,env),
    proof_refl(boolean.True),proof_refl(boolean.False));
  return theory_scratch_return(mark,proof_trans(result,
    ite_round_boolean(f,ctx_comp(a,env),ctx_comp(b,env))));
}
/* round(f(a,b) ** env) = f(round(a ** env),round(b ** env)) for
 * connectives; Eq/In have rounded outputs and leave their operands unrounded. */
static Theorem rounded_context(Symbol f, Symbol a, Symbol b, Symbol env) {
  ProofRecipe recipe={.name="schema rounded context",.arity=3,.equation=true,
    .derive_for=rounded_context_derive,.parameter=f};
  return proof_recipe_apply(&recipe,a,b,env);
}

/* Evaluate Boolean connectives already under roundBool. The children prove
 * their rounded evaluations, so the expanded result needs no second traversal
 * to establish that it is a proposition. Equality/membership operands use
 * ordinary evaluation: they are objects and need not be rounded. */
static Theorem evaluate_rounded_in(Symbol formula, Symbol env) {
  ScratchMark mark=theory_scratch_mark();
  if (formula==boolean.True || formula==boolean.False)
    return theory_scratch_return(mark,logic_round_result(evaluate_in(formula,env)));
  ThmBody h={0};
  if (connective(formula) || formula==equality_axioms.Eq || formula==sets.In)
    h=(ThmBody){formula,formula,X,theory_node(formula).unary ? X : Y};
  else if (theory_node(formula).definition)
    h=*get_thm(theory_node(formula).definition);
  if (connective(h.f) || h.f==equality_axioms.Eq || h.f==sets.In) {
    Theorem result=rounded_context(h.f,h.x,h.y,env);
    Theorem (*evaluate)(Symbol,Symbol)=connective(h.f) ? evaluate_rounded_in : evaluate_in;
    Theorem a=evaluate(h.x,env), b=h.x==h.y ? a : evaluate(h.y,env);
    result=proof_trans(result,proof_congruence(h.f,a,b));
    return theory_scratch_return(mark,result);
  }
  return theory_scratch_return(mark,logic_round_result(evaluate_in(formula,env)));
}

static Theorem evaluate_uncached(Symbol witness, Symbol body) {
  ScratchMark mark = theory_scratch_mark();
  Symbol original = body, env = ctx_extend(witness);
  Theorem result;
  Theorem d = theory_node(body).definition;
  bool rebased = false;
  if (d) {
    ThmBody h = *get_thm(d);
    if (h.f == context.Comp) {
      Theorem shifted = theory_node(h.y).definition;
      if (shifted) {
        ThmBody p = *get_thm(shifted);
        Theorem lifted = theory_node(p.y).definition;
        if (p.f == boolean.Pair && p.x == context.Bvar0 && lifted) {
          ThmBody l = *get_thm(lifted);
          if (l.f == context.Lift) {
            original = h.x;
            result = quant_rebase_at(witness, original, l.x);
            env = term(boolean.Pair, witness, l.x);
            rebased = true;
          }
        }
      }
    }
  }
  if (!rebased)
    result = proof_expand(context.Let, witness, body);
  result=ite_rewrite(result,proof_refl(boolean.True),proof_refl(boolean.False));
  return theory_scratch_return(mark,proof_trans(result,evaluate_rounded_in(original,env)));
}

PROFILE_PROOF(fol_evaluate, (Symbol witness, Symbol body), (witness, body)) {
  ProofCacheKey key={PROOF_CACHE_EVALUATE,witness,body,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  result=evaluate_uncached(witness,body);
  proof_cache_put(key,result,started);
  return result;
}

PROFILE_PROOF(fol_all_eliminate, (Theorem guarded, Symbol witness), (guarded, witness)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(guarded);
  Symbol body = fol_body(h.y, false);
  Theorem result = logic_rewrite(guarded, quant_definition(h.y, false));
  result = bool_implication_transitive(result, quant_all_eliminate(witness, body));
  return theory_scratch_return(mark, logic_rewrite(result, fol_evaluate(witness, body)));
}

PROFILE_PROOF(fol_all_intro, (Symbol quantified, Theorem at_counterexample), (quantified, at_counterexample)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = fol_body(quantified, false), witness = fol_witness(quantified, false);
  Theorem result = logic_rewrite_reverse(at_counterexample,fol_evaluate(witness, body));
  result = logic_rewrite_reverse(result,quant_all_counterexample(body));
  return theory_scratch_return(mark, logic_rewrite_reverse(result,quant_definition(quantified, false)));
}

PROFILE_PROOF(fol_exists_eliminate, (Theorem guarded), (guarded)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(guarded);
  Symbol body = fol_body(h.y, true), witness = fol_witness(h.y, true);
  Theorem result = logic_rewrite(guarded, quant_definition(h.y, true));
  result = logic_rewrite(result, quant_exists_witness(body));
  return theory_scratch_return(mark, logic_rewrite(result, fol_evaluate(witness, body)));
}

PROFILE_PROOF(fol_exists_intro, (Symbol quantified, Symbol witness, Theorem at_witness), (quantified, witness, at_witness)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = fol_body(quantified, true);
  Theorem result = logic_rewrite_reverse(at_witness,fol_evaluate(witness, body));
  result = bool_implication_transitive(result, quant_exists_intro(witness, body));
  return theory_scratch_return(mark, logic_rewrite_reverse(result,quant_definition(quantified, true)));
}

static unsigned quant_kind(Symbol formula) {
  Symbol op = formula;
  if (op != quantifiers.All && op != quantifiers.Exists && op != quantifiers.AllImpl &&
      op != quantifiers.ExistsAnd) {
    Theorem d = theory_node(formula).definition;
    if (!d)
      return 0;
    op = get_thm(d)->f;
  }
  return op == quantifiers.All || op == quantifiers.AllImpl        ? 1
         : op == quantifiers.Exists || op == quantifiers.ExistsAnd ? 2
                                                                   : 0;
}

/* Normalize an already rebased predicate without instantiating its binder.
 * Lifted leaves use the original finite environment, so even nonpointwise
 * images can use their checked transport laws. No pair eta law is used. */
static Theorem normalize_rebased(Symbol body, Symbol env) {
  ScratchMark mark=theory_scratch_mark();
  Symbol shifted=term(boolean.Pair,context.Bvar0,ctx_lift(env));
  Theorem d=theory_node(body).definition;
  if (d) {
    ThmBody h=*get_thm(d);
    if (h.f==context.Lift) {
      Theorem result=quant_rebase_lift(h.x,env);
      Theorem value=evaluate_in(h.x,env);
      return theory_scratch_return(mark,proof_trans(result,
        proof_congruence(context.Lift,value,value)));
    }
    if (connective(h.f) || h.f==equality_axioms.Eq || h.f==sets.In ||
        h.f==boolean.Pair || h.f==boolean.P0 || h.f==boolean.P1) {
      Theorem result=ctx_congruence(h.f,h.x,h.y,shifted);
      Theorem first=normalize_rebased(h.x,env);
      Theorem second=h.x==h.y ? first : normalize_rebased(h.y,env);
      return theory_scratch_return(mark,proof_trans(result,proof_congruence(h.f,first,second)));
    }
  }
  return theory_scratch_return(mark,ctx_normalize(body,shifted));
}

static bool binding_environment(Symbol env) {
  while (env!=context.Id) {
    Theorem d=theory_node(env).definition;
    if (!d) return false;
    ThmBody h=*get_thm(d);
    if (h.f!=boolean.Pair) return false;
    env=h.y;
  }
  return true;
}

static Theorem normalize_binder_body(Symbol body) {
  Theorem d=theory_node(body).definition;
  if (d) {
    ThmBody h=*get_thm(d);
    if (h.f==context.Comp && theory_node(h.y).definition) {
      ThmBody pair=*get_thm(theory_node(h.y).definition);
      if (pair.f==boolean.Pair && pair.x==context.Bvar0 && theory_node(pair.y).definition) {
        ThmBody lift=*get_thm(theory_node(pair.y).definition);
        if (lift.f==context.Lift && binding_environment(lift.x))
          return normalize_rebased(h.x,lift.x);
      }
    }
  }
  return proof_refl(body);
}

static Theorem equal_uncached(Symbol first, Symbol second) {
  ScratchMark mark = theory_scratch_mark();
  if (first == second)
    return theory_scratch_return(mark, proof_refl(first));
  unsigned kind = quant_kind(first);
  if (kind) {
    theory_require(quant_kind(second) == kind, "binder comparison quantifier mismatch");
    Theorem left=normalize_binder_body(fol_body(first,kind==2));
    Theorem right=normalize_binder_body(fol_body(second,kind==2));
    if (get_thm(left)->f==get_thm(right)->f) {
      Theorem body=proof_trans(left,proof_symm(right));
      Symbol op=kind==2 ? quantifiers.Exists : quantifiers.All;
      Theorem result=proof_trans(quant_definition(first,kind==2),proof_congruence(op,body,body));
      return theory_scratch_return(mark,proof_trans(result,proof_symm(quant_definition(second,kind==2))));
    }
    theory_scratch_reset(mark); /* Discard unsuccessful normalization proofs. */
    Theorem directions[2];
    for (unsigned i = 0; i < 2; ++i) {
      Symbol source = i ? second : first, target = i ? first : second;
      bool existential = kind == 2;
      Symbol w = fol_witness(existential ? source : target, existential);
      Theorem start = existential ? fol_exists_eliminate(logic_assume(source))
                                  : fol_all_eliminate(logic_assume(source), w);
      Symbol evaluated = get_thm(fol_evaluate(w, fol_body(target, existential)))->f;
      Theorem result = logic_rewrite(start, fol_equal(get_thm(start)->y, evaluated));
      directions[i] = existential ? fol_exists_intro(target, w, result) : fol_all_intro(target, result);
    }
    return theory_scratch_return(mark, bool_implies_antisymm(directions[0], directions[1]));
  }
  Theorem left = theory_node(first).definition, right = theory_node(second).definition;
  theory_require(left != 0 && right != 0, "binder comparison has different atomic propositions");
  ThmBody a = *get_thm(left), b = *get_thm(right);
  theory_require(a.f == b.f && connective(a.f), "binder comparison has different atoms or connectives");
  Theorem x = fol_equal(a.x, b.x), y = a.x == a.y && b.x == b.y ? x : fol_equal(a.y, b.y);
  return theory_scratch_return(mark, proof_congruence(a.f, x, y));
}

PROFILE_PROOF(fol_equal, (Symbol first, Symbol second), (first, second)) {
  if (first==second) return proof_refl(first);
  ProofCacheKey key={PROOF_CACHE_EQUAL,first,second,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  result=equal_uncached(first,second);
  proof_cache_put(key,result,started);
  return result;
}

Theorem fol_all_conjunction(Symbol first, Symbol second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=fol_body(first,false), b=fol_body(second,false);
  Theorem result=quant_all_and(a,b);
  return theory_scratch_return(mark,proof_trans(result,proof_congruence(boolean.And,
    proof_symm(quant_definition(first,false)),proof_symm(quant_definition(second,false)))));
}

/* Combine before elimination so evaluation shares the bound environment. */
PROFILE_PROOF(fol_all_eliminate_both, (Theorem conjunction, Symbol value), (conjunction,value)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(conjunction);
  theory_require(h.out==boolean.True && h.f==boolean.Impl,"guarded universal conjunction");
  Theorem definition=theory_node(h.y).definition;
  theory_require(definition!=0,"universal conjunction definition");
  ThmBody parts=*get_thm(definition);
  theory_require(parts.f==boolean.And,"universal conjunction shape");
  Theorem split=fol_all_conjunction(parts.x,parts.y);
  return theory_scratch_return(mark,fol_all_eliminate(logic_rewrite_reverse(conjunction,split),value));
}
