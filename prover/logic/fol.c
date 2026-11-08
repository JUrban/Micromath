#include "prover/core/library.h"
#include "prover/core/load-axioms.h"
#include <string.h>
#include "prover/core/profile.h"
#include "prover/logic/fol.h"
#include "prover/sets/context.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"

static Theorem unary_arguments(Symbol s) {
  TheoryNode node=theory_node(s);
  if(node.unary)return node.unary;
  if(node.constant)return node.constant;
  if(s==Y || (s!=X && !node.definition))return 0;
  Theorem t=theory_scratch_reserve(1);
  if(s==X){theory_require(rule_proj1(X,X,t),"unary argument projection");return t;}
  ThmBody h=*get_thm(node.definition);
  Theorem a=unary_arguments(h.x),b=h.x==h.y?a:unary_arguments(h.y);
  if(!a || !b)return 0;
  theory_require(rule_substitute2(node.definition,a,b,node.definition,t),"unary definition arguments");
  return t;
}
Theorem fol_prove_unary(Symbol operation) {
  Theorem unary_law=theory_node(operation).unary;
  if(unary_law) return unary_law;
  ScratchMark mark=theory_scratch_mark();
  Theorem direct=unary_arguments(operation);
  if(direct){direct=theory_keep(direct);theory_unary(operation,direct);theory_scratch_reset(mark);return direct;}
  Theorem first=proof_expand(operation,X,Y),second=proof_expand(operation,X,X);
  Theorem middle=fol_equal(get_thm(first)->f,get_thm(second)->f);
  Theorem result=proof_trans(proof_trans(first,middle),proof_symm(second));
  result=proof_as_application(result,operation,X,X);
  result=theory_keep(result);theory_unary(operation,result);
  theory_scratch_reset(mark);return result;
}

static FolFold *folds;
/* Definitions depend only on older symbols. While proving one transport
 * law, retain the folds for its dependencies, but never invoke itself. */
static Symbol deriving_fold;
void fol_fold_begin(FolFold *scope, Symbol operation) {
  fol_fold_binder_begin(scope,operation,0);
}
static void fold_begin(FolFold *scope, Symbol operation,unsigned binders) {
  theory_require(scope && operation>Y && theory_node(operation).definition,"defined folding operator");
  for (FolFold *f=folds;f;f=f->previous) theory_require(f!=scope,"distinct folding scope");
  /* Evaluation chooses a normal form using these folds. Exact comparisons
   * and kernel substitution results retain their meaning across scopes. */
  if (proof_cache_active()) proof_cache_invalidate(PROOF_CACHE_EVALUATE);
  *scope=(FolFold){operation,theory_retain(theory_node(operation).definition),folds,binders}; folds=scope;
}
void fol_fold_binder_begin(FolFold *scope, Symbol operation,unsigned binders) {
  theory_require(binders<4,"folding binder mask");
  fold_begin(scope,operation,binders);
}
void fol_fold_model_begin(FolFold *scope, Symbol operation,bool second) {
  fold_begin(scope,operation,second?8:4);
}
static Symbol model_rebase(Symbol value,Symbol env) {
  return term(boolean.Pair,ctx_comp(unary(boolean.P0,value),env),
              ctx_comp(unary(boolean.P1,value),ctx_keep(env)));
}
static Symbol rebase_argument(Symbol value,Symbol env,unsigned mask,bool second) {
  unsigned bit=second?2:1;
  if(mask&(bit<<2)) return model_rebase(value,env);
  return mask&bit?quant_rebase(value,env):ctx_comp(value,env);
}
void fol_fold_end(FolFold *scope) {
  theory_require(scope && folds==scope,"nested folding scopes");
  /* Evaluation chooses a normal form using these folds. Exact comparisons
   * and kernel substitution results retain their meaning across scopes. */
  if (proof_cache_active()) proof_cache_invalidate(PROOF_CACHE_EVALUATE);
  folds=scope->previous; theory_release(scope->definition);
}
/* While deriving a context law, process each named definition dependency
 * through its own law. Context maps have their own substitution rules. */
static bool context_dependency(Symbol operation,SymbolSyntax *syntax) {
  return deriving_fold && operation>Y && operation<deriving_fold &&
    !prover_foundation_symbol(operation) && !prover_library_matches(operation,LIB_KEEP) &&
    theory_node(operation).definition && prover_library_syntax(operation,syntax);
}
static bool folded(Symbol operation) {
  if (!deriving_fold || operation<deriving_fold) for (FolFold *f=folds;f;f=f->previous)
    if (f->operation==operation) return true;
  SymbolSyntax syntax;return context_dependency(operation,&syntax);
}
static unsigned folded_binders(Symbol operation) {
  for (FolFold *f=folds;f;f=f->previous)
    if (f->operation==operation) return f->binders;
  SymbolSyntax syntax;return context_dependency(operation,&syntax)?syntax.bind_mask:0;
}
static Theorem expand_folded(Symbol op,Symbol a,Symbol b) {
  Theorem definition=theory_node(op).definition;ThmBody h=*get_thm(definition);
  Theorem first=proof_template_substitute(h.x,a,b),second=h.x==h.y?first:proof_template_substitute(h.y,a,b);
  Theorem out=proof_app(h.f,get_thm(first)->out,get_thm(second)->out),t=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,first,second,out,t),"folded operator expansion");
  return proof_equation_symm(t);
}
static Theorem folded_context_derive(Symbol op, Symbol a, Symbol b, Symbol env) {
  const char *name=theory_node(op).name;
  proof_profile_enter("context theorem derivation");
  proof_profile_enter(name ? name : "anonymous context operator");
  unsigned binders=folded_binders(op);
  Symbol previous=deriving_fold; deriving_fold=op;
  Symbol first=rebase_argument(a,env,binders,false);
  Symbol second=rebase_argument(b,env,binders,true);
  Theorem left=proof_congruence(context.Comp,expand_folded(op,a,b),proof_refl(env));
  Theorem right=expand_folded(op,first,second);
  Theorem middle=fol_equal(get_thm(left)->f,get_thm(right)->f);
  Theorem result=proof_trans(proof_trans(left,middle),proof_symm(right));
  deriving_fold=previous;
  theory_require(result!=0,"proved context law for folded definition");
  proof_profile_leave();proof_profile_leave();
  return result;
}
static ProofRecipe context_recipe(Symbol op,unsigned binders) {
  static const char *names[]={"folded definition context.v1","folded definition binder1 context.v1","folded definition binder2 context.v1","folded definition binders context.v1",
    "folded definition model1 context.v1",NULL,NULL,NULL,"folded definition model2 context.v1"};
  theory_require(binders<9 && names[binders],"supported context argument shape");
  return (ProofRecipe){.name=names[binders],.arity=3,.equation=true,
    .parameter=op,.derive_for=folded_context_derive};
}
static Theorem definition_context(Symbol op,Symbol a,Symbol b,Symbol env,unsigned binders) {
  ProofRecipe recipe=context_recipe(op,binders);
  proof_recipe_library_template(&recipe);
  return proof_recipe_apply(&recipe,a,b,env);
}
Theorem fol_fold_context(Symbol op,Symbol a,Symbol b,Symbol env) {
  theory_require(folded(op),"registered context operator");
  return definition_context(op,a,b,env,folded_binders(op));
}
static Theorem folded_context(Symbol op,Symbol a,Symbol b,Symbol env) {
  return definition_context(op,a,b,env,folded_binders(op));
}
bool fol_fold_signature(Symbol op, unsigned *mask) {
  if (!folded(op))
    return false;
  *mask = folded_binders(op);
  return true;
}
/* A folding scope controls normal forms and which missing laws may be built.
 * An already proved transport law remains usable after that scope ends.
 * Ordinary matching may still unfold the operator when needed. */
static bool available_context(Symbol op,unsigned *binders) {
  if(deriving_fold && op>=deriving_fold) return false;
  if(folded(op)) { *binders=folded_binders(op);return true; }
  /* Ordinary expression nodes have neither a name nor library syntax.
   * Explicit scopes above also support anonymous operators. */
  SymbolSyntax syntax;
  if(op<=Y || (!theory_node(op).name && !prover_library_syntax(op,&syntax))) return false;
  for(unsigned mask=0;mask<9;++mask) {
    if(mask>4 && mask<8) continue;
    ProofRecipe recipe=context_recipe(op,mask);
    if(proof_recipe_find(&recipe)) { *binders=mask;return true; }
  }
  return false;
}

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

static bool connective(Symbol op) {
  return op == boolean.Not || op == boolean.And || op == boolean.Or || op == boolean.Impl ||
         prover_library_matches(op, LIB_IFF) || prover_library_matches(op, LIB_XOR);
}

static Theorem evaluate_in(Symbol formula, Symbol env);
static Theorem evaluate_rounded_in(Symbol formula, Symbol env);
static Theorem evaluate_pair(Symbol a, Symbol b, Symbol env) {
  Theorem result=set_upair_context(a,b,env);
  Theorem first=evaluate_in(a,env), second=a==b ? first : evaluate_in(b,env);
  return proof_trans(result,proof_congruence(sets.Upair,first,second));
}
static Theorem evaluate_subset(Symbol a, Symbol b, Symbol env) {
  Theorem result=set_subset_context(a,b,env);
  Theorem first=evaluate_in(a,env), second=a==b ? first : evaluate_in(b,env);
  return proof_trans(result,proof_congruence(sets.Subset,first,second));
}
static Theorem evaluate_bigunion(Symbol a, Symbol env) {
  Theorem result=set_bigunion_context(a,env);
  Theorem first=evaluate_in(a,env);
  return proof_trans(result,proof_congruence(sets.Bigunion,first,first));
}

static Theorem evaluate_in(Symbol formula, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  if (env == context.Id)
    return theory_scratch_return(mark,ctx_right_identity(formula));
  if (formula == boolean.True || formula == boolean.False)
    return theory_scratch_return(mark, ctx_normalize(formula, env));
  ThmBody h;
  if (formula == quantifiers.All || formula == quantifiers.Exists || formula == quantifiers.Choice || formula == quantifiers.AllImpl ||
      formula == quantifiers.ExistsAnd || (sets.Subset && formula==sets.Subset) || (sets.Bigunion && formula==sets.Bigunion) ||
      (sets.IsTransitiveSet && formula==sets.IsTransitiveSet) || (sets.Upair && formula==sets.Upair) || (sets.Singleton && formula==sets.Singleton) ||
      (sets.Union2 && formula==sets.Union2) || formula == conditional.RoundBool || connective(formula) || folded(formula))
    h = (ThmBody){formula, formula, X, theory_node(formula).unary ? X : Y};
  else {
    Theorem d = theory_node(formula).definition;
    if (!d)
      return theory_scratch_return(mark, ctx_normalize(formula, env));
    h = *get_thm(d);
  }
  if (folded(h.f)) {
    Theorem result=folded_context(h.f,h.x,h.y,env);
    unsigned binders=folded_binders(h.f);
    Theorem a=binders&5?proof_refl(rebase_argument(h.x,env,binders,false)):evaluate_in(h.x,env);
    Theorem b=binders&10?proof_refl(rebase_argument(h.y,env,binders,true)):evaluate_in(h.y,env);
    return theory_scratch_return(mark,proof_trans(result,proof_congruence(h.f,a,b)));
  }
  if (h.f == quantifiers.AllImpl || h.f == quantifiers.ExistsAnd) {
    Theorem expanded = quant_definition(formula, h.f == quantifiers.ExistsAnd);
    Symbol next = get_thm(expanded)->f;
    Theorem result = proof_congruence(context.Comp, expanded, proof_refl(env));
    return theory_scratch_return(mark, proof_trans(result, evaluate_in(next, env)));
  }
  if (h.f == quantifiers.All || h.f == quantifiers.Exists) {
    return theory_scratch_return(mark, h.f == quantifiers.All ? quant_all_context(h.x, env)
                                                              : quant_exists_context(h.x, env));
  }
  if (h.f==quantifiers.Choice)
    return theory_scratch_return(mark,quant_choice_context(h.x,env));
  if (h.f == context.Comp) {
    Theorem result=ctx_associative(h.x,h.y,env);
    Theorem map=evaluate_in(h.y,env);
    result=proof_trans(result,proof_congruence(context.Comp,proof_refl(h.x),map));
    return theory_scratch_return(mark,proof_trans(result,evaluate_in(h.x,get_thm(map)->f)));
  }
  if (h.f == context.Let) {
    Theorem expanded=proof_expand(context.Let,h.x,h.y);
    Theorem result=proof_congruence(context.Comp,expanded,proof_refl(env));
    result=proof_trans(result,ctx_associative(h.y,ctx_extend(h.x),env));
    Theorem map=ctx_congruence(boolean.Pair,h.x,context.Id,env);
    map=proof_trans(map,proof_congruence(boolean.Pair,evaluate_in(h.x,env),ctx_left_identity(env)));
    result=proof_trans(result,proof_congruence(context.Comp,proof_refl(h.y),map));
    return theory_scratch_return(mark,proof_trans(result,evaluate_in(h.y,get_thm(map)->f)));
  }
  if (h.f == context.Lift) {
    Theorem d=theory_node(env).definition;
    ThmBody stack=env==boolean.Pair ? (ThmBody){env,env,X,Y} : d ? *get_thm(d) : (ThmBody){0};
    if (stack.f==boolean.Pair) {
      return theory_scratch_return(mark,ctx_stack_lift_evaluated(h.x,stack.x,stack.y,
        evaluate_in(h.x,stack.y)));
    }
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
  if (h.f == conditional.RoundBool) {
    Symbol values=term(boolean.Pair,boolean.True,boolean.False);
    Theorem result=proof_congruence(context.Comp,ite_round_definition(h.x),proof_refl(env));
    result=proof_trans(result,ctx_congruence(conditional.Ite,h.x,values,env));
    result=proof_trans(result,proof_congruence(conditional.Ite,
      proof_refl(ctx_comp(h.x,env)),ctx_normalize(values,env)));
    return theory_scratch_return(mark,proof_trans(result,evaluate_rounded_in(h.x,env)));
  }
  if (sets.IsTransitiveSet && h.f==sets.IsTransitiveSet) {
    Theorem expanded=set_definition(h.f,h.x,h.y);
    Theorem result=proof_congruence(context.Comp,expanded,proof_refl(env));
    return theory_scratch_return(mark,proof_trans(result,evaluate_subset(set_bigunion(h.x),h.x,env)));
  }
  if (sets.Upair && h.f==sets.Upair) return theory_scratch_return(mark,evaluate_pair(h.x,h.y,env));
  if (sets.Subset && h.f==sets.Subset) return theory_scratch_return(mark,evaluate_subset(h.x,h.y,env));
  if (sets.Bigunion && h.f==sets.Bigunion) return theory_scratch_return(mark,evaluate_bigunion(h.x,env));
  if ((sets.Singleton && h.f==sets.Singleton) || (sets.Union2 && h.f==sets.Union2)) {
    Theorem expanded=set_definition(h.f,h.x,h.y);
    Theorem result=proof_congruence(context.Comp,expanded,proof_refl(env));
    Theorem next=(sets.Singleton && h.f==sets.Singleton) ? evaluate_pair(h.x,h.x,env) :
      evaluate_bigunion(set_upair(h.x,h.y),env);
    result=proof_trans(result,next);
    Symbol a=get_thm(evaluate_in(h.x,env))->f, b=h.x==h.y ? a : get_thm(evaluate_in(h.y,env))->f;
    return theory_scratch_return(mark,proof_trans(result,proof_symm(set_definition(h.f,a,b))));
  }
  if (sets.Image && h.f==sets.Image) {
    /* Images bind their second argument. Their unrestricted transport law
     * is derived from indexed union; no inverse of env is required. */
    Theorem result = set_image_context(h.x,h.y,env);
    Symbol shifted = term(boolean.Pair,context.Bvar0,ctx_lift(env));
    Theorem first = evaluate_in(h.x,env), second = ctx_normalize(h.y,shifted);
    return theory_scratch_return(mark,proof_trans(result,proof_congruence(sets.Image,first,second)));
  }
  if (prover_library_matches(h.f,LIB_SELECT)) {
    Theorem result=set_select_context(h.x,h.y,env);
    Theorem first=evaluate_in(h.x,env);
    return theory_scratch_return(mark,proof_trans(result,
      proof_congruence(h.f,first,proof_refl(quant_rebase(h.y,env)))));
  }
  if (connective(h.f) || h.f == equality_axioms.Eq || (sets.In && h.f==sets.In) || h.f==conditional.Ite || h.f==boolean.Pair) {
    Theorem result = ctx_congruence(h.f, h.x, h.y, env);
    Theorem first = evaluate_in(h.x, env), second = h.x == h.y ? first : evaluate_in(h.y, env);
    return theory_scratch_return(mark, proof_trans(result, proof_congruence(h.f, first, second)));
  }
  return theory_scratch_return(mark, ctx_normalize(formula, env));
}

static Theorem rounded_context_derive(Symbol f, Symbol a, Symbol b, Symbol env) {
  ScratchMark mark=theory_scratch_mark();
  if (f==equality_axioms.Eq || (sets.In && f==sets.In))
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
  if (connective(formula) || formula==equality_axioms.Eq || (sets.In && formula==sets.In))
    h=(ThmBody){formula,formula,X,theory_node(formula).unary ? X : Y};
  else if (theory_node(formula).definition)
    h=*get_thm(theory_node(formula).definition);
  if (connective(h.f) || h.f==equality_axioms.Eq || (sets.In && h.f==sets.In)) {
    Theorem result=rounded_context(h.f,h.x,h.y,env);
    Theorem (*evaluate)(Symbol,Symbol)=connective(h.f) ? evaluate_rounded_in : evaluate_in;
    Theorem a=evaluate(h.x,env), b=h.x==h.y ? a : evaluate(h.y,env);
    result=proof_trans(result,proof_congruence(h.f,a,b));
    return theory_scratch_return(mark,result);
  }
  Theorem evaluated=evaluate_in(formula,env);
  Theorem result=logic_proposition_available(get_thm(evaluated)->f) ? logic_round_result(evaluated) :
    ite_rewrite(evaluated,proof_refl(boolean.True),proof_refl(boolean.False));
  return theory_scratch_return(mark,result);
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

PROFILE_PROOF(fol_compose, (Symbol formula, Symbol environment), (formula,environment)) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,evaluate_in(formula,environment));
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

PROFILE_PROOF(fol_value, (Symbol witness, Symbol body), (witness,body)) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=proof_expand(context.Let,witness,body);
  return theory_scratch_return(mark,proof_trans(result,evaluate_in(body,ctx_extend(witness))));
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
  Theorem evaluated=fol_evaluate(witness,body);
  if (get_thm(at_counterexample)->y!=get_thm(evaluated)->f)
    at_counterexample=logic_rewrite(at_counterexample,fol_equal(get_thm(at_counterexample)->y,get_thm(evaluated)->f));
  Theorem result = logic_rewrite_reverse(at_counterexample,evaluated);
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
  Theorem evaluated=fol_evaluate(witness,body);
  if (get_thm(at_witness)->y!=get_thm(evaluated)->f)
    at_witness=logic_rewrite(at_witness,fol_equal(get_thm(at_witness)->y,get_thm(evaluated)->f));
  Theorem result = logic_rewrite_reverse(at_witness,evaluated);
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
    if (connective(h.f) || h.f==equality_axioms.Eq || (sets.In && h.f==sets.In) ||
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

/* Lazy exact comparison. Recognize standard operators before inspecting
 * their definitions; matching applications do not open their operator bodies.
 * Context reduction exposes one head at a time, leaving arguments untouched.
 * A bounded failed attempt returns no theorem, not an assumed equality. */
typedef struct { unsigned fuel; const FolMatchOptions *options; bool binders; } Match;
static bool match_guarded(Symbol s, const Match *m) {
  for (size_t i=0;i<m->options->boundary_count;++i)
    if (s==m->options->boundaries[i]) return true;
  return false;
}
static bool match_boundary(Symbol s, const Match *m) {
  const Symbol ops[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,boolean.Pair,
    boolean.P0,boolean.P1,boolean.True,boolean.False,context.Id,context.Comp,
    context.Let,context.Lift,context.Bvar0,context.Tail,conditional.Ite,
    conditional.RoundBool,equality_axioms.Eq,quantifiers.Choice,quantifiers.All,
    quantifiers.Exists,quantifiers.AllImpl,quantifiers.ExistsAnd,sets.In,
    sets.Upair,sets.Iunion,sets.Powerset,sets.Subset,sets.Singleton,sets.Bigunion,
    sets.Image,sets.Union2,sets.IsTransitiveSet};
  if (s<=Y || folded(s) || match_guarded(s,m) || prover_library_constructor(s)) return true;
  for (size_t i=0;i<sizeof(ops)/sizeof(*ops);++i) if (s==ops[i]) return true;
  return false;
}
static bool match_application(Symbol s, ThmBody *h, const Match *m) {
  if (s<=Y || (theory_node(s).constant && match_boundary(s,m))) return false;
  if (match_boundary(s,m)) {
    *h=(ThmBody){s,s,X,theory_node(s).unary ? X : Y};
    return true;
  }
  Theorem d=theory_node(s).definition;
  if (!d) return false;
  *h=*get_thm(d);
  return true;
}
static Theorem match_head(Symbol s, Match *m);
static Theorem match_context(Symbol body, Symbol env, Match *m) {
  if (env==context.Id) return ctx_right_identity(body);
  if (body==context.Id) return ctx_left_identity(env);
  if (body==boolean.True) return ctx_true(env);
  if (body==boolean.False) return ctx_false(env);
  ThmBody h, stack;
  bool pair=match_application(env,&stack,m) && stack.f==boolean.Pair;
  if (pair && (body==context.Bvar0 || body==context.Tail))
    return ctx_stack_projection(stack.x,stack.y,body==context.Tail);
  unsigned binders;
  if(available_context(body,&binders))
    return definition_context(body,X,theory_node(body).unary?X:Y,env,binders);
  if (!match_application(body,&h,m)) return 0;
  if(body!=h.f && h.x==X && (h.y==Y || (h.y==X && theory_node(h.f).unary))) {
    Theorem definition=theory_node(body).definition;
    if(definition) return proof_congruence(context.Comp,proof_equation(definition),proof_refl(env));
  }
  if (available_context(h.f,&binders)) return definition_context(h.f,h.x,h.y,env,binders);
  if (h.f==context.Lift && pair && stack.x==context.Bvar0) {
    ThmBody tail;
    if (match_application(stack.y,&tail,m) && tail.f==context.Lift)
      return quant_rebase_lift(h.x,tail.x);
  }
  if (pair && h.f==context.Lift) return ctx_stack_lift(h.x,stack.x,stack.y);
  if (h.f==context.Comp) return ctx_associative(h.x,h.y,env);
  if (h.f==quantifiers.All || h.f==quantifiers.Exists)
    return h.f==quantifiers.All ? quant_all_context(h.x,env) : quant_exists_context(h.x,env);
  if (h.f==quantifiers.Choice) return quant_choice_context(h.x,env);
  if (sets.Iunion && h.f==sets.Iunion) return set_iunion_context(h.x,h.y,env);
  if (sets.Image && h.f==sets.Image) return set_image_context(h.x,h.y,env);
  if (prover_library_matches(h.f,LIB_SELECT)) return set_select_context(h.x,h.y,env);
  if (sets.Upair && h.f==sets.Upair) return set_upair_context(h.x,h.y,env);
  if (sets.Subset && h.f==sets.Subset) return set_subset_context(h.x,h.y,env);
  if (sets.Bigunion && h.f==sets.Bigunion) return set_bigunion_context(h.x,env);
  if (!match_guarded(h.f,m) && ctx_is_pointwise(h.f)) return ctx_congruence(h.f,h.x,h.y,env);
  Theorem inner=match_head(body,m);
  if (inner) return proof_congruence(context.Comp,inner,proof_refl(env));
  return 0;
}
static Theorem match_head(Symbol s, Match *m) {
  if (!m->fuel) return 0;
  --m->fuel;
  ThmBody h;
  if (!match_application(s,&h,m) || match_guarded(h.f,m)) return 0;
  /* Imported definitions can retain an application that becomes a diagonal
   * alias after the operator's unary law has been proved. First bridge that
   * alias: unfolding the canonical call directly would have the wrong LHS. */
  if (s!=h.f && h.x==X && (h.y==Y || (h.y==X && theory_node(h.f).unary))) {
    Theorem d=theory_node(s).definition;
    if (d) return proof_equation(d);
  }
  if (h.f==conditional.Ite && h.y==term(boolean.Pair,boolean.True,boolean.False)) {
    ThmBody inner;
    if (match_application(h.x,&inner,m) && inner.f==conditional.Ite && inner.y==h.y)
      return ite_round_idempotent(inner.x);
    /* Evaluation can retain round(P) while a theorem uses P directly.
     * Remove the rounding only through a proved Boolean-valuedness law;
     * an arbitrary opaque term must remain rounded. */
    if (!m->options->boundary_count && logic_proposition_available(h.x))
      return proof_symm(logic_proposition(h.x));
  }
  if (h.f==context.Comp) {
    Theorem result=match_context(h.x,h.y,m);
    if (result) return result;
    /* Expose an environment only when a projection/lift needs its head. */
    result=match_head(h.y,m);
    if (result) return proof_congruence(context.Comp,proof_refl(h.x),result);
    return 0;
  }
  if (h.f==quantifiers.AllImpl || h.f==quantifiers.ExistsAnd)
    return quant_definition(s,h.f==quantifiers.ExistsAnd);
  if (h.f==context.Let || h.f==context.Lift || prover_library_matches(h.f,LIB_KEEP) ||
      (sets.Subset && h.f==sets.Subset) || (sets.Bigunion && h.f==sets.Bigunion) || (sets.Singleton && h.f==sets.Singleton) ||
      (sets.Union2 && h.f==sets.Union2) || (sets.IsTransitiveSet && h.f==sets.IsTransitiveSet) ||
      (!match_boundary(h.f,m) && theory_node(h.f).definition))
    return proof_expand_once(h.f,h.x,h.y);
  return 0;
}
static Theorem match_uncached(Symbol a,Symbol b,Match *m);
static Theorem match_lazy(Symbol a,Symbol b,Match *m) {
  if (a==b) return proof_refl(a);
  if (!m->fuel) return 0;
  /* Boundaries describe this search, so do not import cached unfoldings
   * across an explicitly requested boundary. */
  if (m->options->boundary_count) return match_uncached(a,b,m);
  ProofCacheKey key={PROOF_CACHE_EQUAL,a,b,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  result=match_uncached(a,b,m);
  theory_require(!result || (get_thm(result)->out==a && get_thm(result)->f==b),"exact match endpoints");
  if (result) proof_cache_put(key,result,started);
  return result;
}
static Theorem match_uncached(Symbol a, Symbol b, Match *m) {
  ScratchMark mark=theory_scratch_mark();
  if (a==b) return proof_refl(a);
  if (!m->fuel) return 0;
  --m->fuel;
  ThmBody x={0},y={0};
  bool ax=match_application(a,&x,m), by=match_application(b,&y,m);
  if (ax && by && x.f==y.f && (x.f!=context.Comp || x.x==y.x)) {
    /* With two changed operands, inspect the second first. In quantified
     * implication comparisons it is usually the body, and can reject a
     * mismatch before we derive an equality of the membership guards. */
    bool right_first=x.x!=x.y && y.x!=y.y && x.x!=y.x && x.y!=y.y;
    Theorem second=right_first ? match_lazy(x.y,y.y,m) : 0;
    Theorem first=right_first && !second ? 0 : match_lazy(x.x,y.x,m);
    if (first) {
      if (!right_first) second=x.x==x.y && y.x==y.y ? first : match_lazy(x.y,y.y,m);
      if (second) {
        Theorem result=proof_congruence(x.f,first,second);
        /* Imported aliases can have the same body but distinct IDs. */
        if (get_thm(result)->out!=a)
          result=proof_trans(proof_equation(theory_node(a).definition),result);
        if (get_thm(result)->f!=b)
          result=proof_trans(result,proof_equation_symm(theory_node(b).definition));
        return theory_scratch_return(mark,result);
      }
    }
    theory_scratch_reset(mark);
    /* Bodies can differ off genuine pair contexts. Compare their evaluated
     * values and apply proved binder extensionality; never assume pair eta. */
    if (m->binders && x.f==quantifiers.Choice && m->fuel) {
      Symbol body=eq_value(x.x,y.x),all=quant_all(body),w=fol_witness(all,false);
      Theorem left=fol_value(w,x.x),right=fol_value(w,y.x);
      Theorem same=match_lazy(get_thm(left)->f,get_thm(right)->f,m);
      if (same) {
        Theorem truth=proof_equation(eq_introduce(same));
        Theorem evaluated=fol_evaluate(w,body);
        Theorem align=match_lazy(get_thm(truth)->f,get_thm(evaluated)->f,m);
        if (align) {
          truth=proof_trans(truth,align);
          truth=logic_close(fol_all_intro(all,logic_from_truth(boolean.True,truth)));
          Theorem result=bool_apply_implication(quant_choice_equal_body(x.x,y.x),truth);
          return theory_scratch_return(mark,eq_eliminate(proof_as_application(result,equality_axioms.Eq,a,b)));
        }
      }
      theory_scratch_reset(mark);
    }
  }
  /* A defined binder may use its body only on extended pair contexts.
   * Equality there need not be equality on arbitrary environments. Expose
   * the definition when plain argument congruence cannot establish it. */
  if(ax && by && x.f==y.f && folded(x.f) && folded_binders(x.f) && m->binders && m->fuel) {
    Theorem left=expand_folded(x.f,x.x,x.y),right=expand_folded(y.f,y.x,y.y);
    Theorem same=match_lazy(get_thm(left)->f,get_thm(right)->f,m);
    if(same) return theory_scratch_return(mark,proof_trans(proof_trans(left,same),proof_symm(right)));
    theory_scratch_reset(mark);
  }
  unsigned kind=quant_kind(a);
  if (m->binders && m->fuel && kind && kind==quant_kind(b)) {
    Theorem directions[2]={0};
    for (unsigned i=0;i<2;++i) {
      Symbol source=i?b:a,target=i?a:b;
      bool exists=kind==2;
      Symbol w=fol_witness(exists?source:target,exists);
      Theorem start=exists?fol_exists_eliminate(logic_assume(source)):fol_all_eliminate(logic_assume(source),w);
      Symbol evaluated=get_thm(fol_evaluate(w,fol_body(target,exists)))->f;
      Theorem same=match_lazy(get_thm(start)->y,evaluated,m);
      if (!same) break;
      Theorem result=logic_rewrite(start,same);
      directions[i]=exists?fol_exists_intro(target,w,result):fol_all_intro(target,result);
    }
    if (directions[1]) return theory_scratch_return(mark,bool_implies_antisymm(directions[0],directions[1]));
    theory_scratch_reset(mark);
  }
  /* Reduce an explicit substitution before opening the matching named
   * operator on the other side. Do not search both unfolding orders. */
  bool right_first=by && y.f==context.Comp && (!ax || (x.f!=context.Comp && x.f!=context.Let));
  Theorem left=right_first ? 0 : match_head(a,m);
  if (left && get_thm(left)->f!=a) {
    Theorem rest=match_lazy(get_thm(left)->f,b,m);
    if (rest) return theory_scratch_return(mark,proof_trans(left,rest));
    theory_scratch_reset(mark);
    return 0;
  }
  theory_scratch_reset(mark);
  Theorem right=match_head(b,m);
  if (right && get_thm(right)->f!=b) {
    Theorem rest=match_lazy(a,get_thm(right)->f,m);
    if (rest) return theory_scratch_return(mark,proof_trans(rest,proof_symm(right)));
  }
  theory_scratch_reset(mark);
  return 0;
}
PROFILE_PROOF(fol_match, (Symbol first, Symbol second), (first,second)) {
  static const FolMatchOptions options={.work_limit=2048};
  return fol_match_with(first,second,&options);
}

Theorem fol_match_with(Symbol first, Symbol second, const FolMatchOptions *options) {
  theory_require(options && (!options->boundary_count || options->boundaries),"lazy matching options");
  Match m={.fuel=options->work_limit,.options=options,.binders=options->binders};
  return match_lazy(first,second,&m);
}

static Theorem equal_uncached(Symbol first, Symbol second) {
  ScratchMark mark = theory_scratch_mark();
  if (first == second)
    return theory_scratch_return(mark, proof_refl(first));
  Theorem matched=fol_match(first,second);
  if (!matched) {
    static const FolMatchOptions expected={.work_limit=32768};
    Match m={.fuel=expected.work_limit,.options=&expected,.binders=true};
    matched=match_lazy(first,second,&m);
  }
  if (matched) return theory_scratch_return(mark,matched);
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
  /* Recursive inclusive totals count a kernel step at every comparison
   * depth. This additional outer scope measures the actual union of work. */
  static unsigned depth;
  if (first==second) return proof_refl(first);
  ProofCacheKey key={PROOF_CACHE_EQUAL,first,second,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  if (!depth++) proof_profile_enter("fol_equal outer comparisons");
  result=equal_uncached(first,second);
  if (!--depth) proof_profile_leave();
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

Theorem fol_predicate_congruence(Theorem equality, Symbol predicate) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody guarded=*get_thm(equality);
  theory_require(guarded.out==boolean.True && guarded.f==boolean.Impl,"guarded predicate equality");
  ThmBody eq=app(guarded.y,equality_axioms.Eq);
  Theorem result=bool_implication_transitive(equality,eq_let_substitution(eq.x,eq.y,predicate));
  result=logic_eq_congruence(conditional.RoundBool,result,result);
  Theorem first=proof_trans(ite_round_definition(ctx_let(eq.x,predicate)),fol_evaluate(eq.x,predicate));
  Theorem second=proof_trans(ite_round_definition(ctx_let(eq.y,predicate)),fol_evaluate(eq.y,predicate));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,first,second));
  return theory_scratch_return(mark,result);
}
Theorem fol_object_congruence(Theorem equality, Symbol body) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody guarded=*get_thm(equality);
  theory_require(guarded.out==boolean.True && guarded.f==boolean.Impl,"guarded object equality");
  ThmBody eq=app(guarded.y,equality_axioms.Eq);
  Theorem result=bool_implication_transitive(equality,eq_let_substitution(eq.x,eq.y,body));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,fol_value(eq.x,body),fol_value(eq.y,body)));
  return theory_scratch_return(mark,result);
}

static Theorem folded_ite_argument(Symbol op,Symbol c,Symbol branches,Symbol fixed,bool second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=unary(boolean.P0,branches),b=unary(boolean.P1,branches);
  if (ctx_is_pointwise(op)) {
    Theorem diagonal=proof_symm(ite_diagonal(c,fixed)),selected=proof_refl(ite(c,a,b));
    Theorem t=proof_congruence(op,second?diagonal:selected,second?selected:diagonal);
    t=proof_trans(t,ite_congruence(op,c,second?fixed:a,second?fixed:b,second?a:fixed,second?b:fixed));
    return theory_scratch_return(mark,t);
  }
  FolFold scope;fol_fold_begin(&scope,op);Symbol free=ctx_lift(fixed);
  Symbol body=term(op,second?free:context.Bvar0,second?context.Bvar0:free);
  Theorem t=proof_symm(fol_value(ite(c,a,b),body));
  t=proof_trans(t,ctx_let_ite(c,a,b,body));
  t=proof_trans(t,ite_rewrite(proof_refl(c),fol_value(a,body),fol_value(b,body)));
  fol_fold_end(&scope);return theory_scratch_return(mark,t);
}
static Theorem folded_ite_first(Symbol op,Symbol c,Symbol branches,Symbol fixed) { return folded_ite_argument(op,c,branches,fixed,false); }
static Theorem folded_ite_second(Symbol op,Symbol c,Symbol branches,Symbol fixed) { return folded_ite_argument(op,c,branches,fixed,true); }
Theorem fol_ite_argument(Symbol op,Symbol c,Symbol a,Symbol b,Symbol fixed,bool second) {
  ProofRecipe recipe={.name=second?"folded ite second argument.v1":"folded ite first argument.v1",.arity=3,.equation=true,.parameter=op,.derive_for=second?folded_ite_second:folded_ite_first};
  return proof_recipe_apply(&recipe,c,term(boolean.Pair,a,b),fixed);
}
