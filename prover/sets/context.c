#include "prover/core/library.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/sets/context.h"
#include "prover/logic/guarded.h"
#include "prover/logic/fol.h"

static Theorem membership_extensionality_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=args[0], b=args[1];
  Theorem first=set_definition(sets.Subset,a,b), second=set_definition(sets.Subset,b,a);
  Theorem result=fol_all_conjunction(get_thm(first)->f,get_thm(second)->f);
  result=proof_trans(result,proof_congruence(boolean.And,proof_symm(first),proof_symm(second)));
  return theory_scratch_return(mark,proof_trans(result,set_extensionality(a,b)));
}

PROFILE_PROOF(set_equal_membership_fact, (Symbol a, Symbol b, SetMembershipProof prove, void *data), (a, b, prove, data)) {
  ScratchMark mark=theory_scratch_mark();
  static const ProofRecipe recipe={.name="schema membership extensionality",.arity=2,
    .equation=true,.derive_many=membership_extensionality_derive};
  const Symbol args[]={a,b};
  Theorem extensionality=proof_recipe_apply_many(&recipe,args);
  Symbol quantified=get_thm(extensionality)->out, w=fol_witness(quantified,false);
  Theorem equal=prove(w,data);
  if(!equal){theory_scratch_reset(mark);return 0;}
  ThmBody h=*get_thm(equal);
  theory_require(h.out==set_in(w,a) && h.f==set_in(w,b) && h.x==X && h.y==Y,
    "membership equivalence callback mismatch");
  Theorem forward=logic_rewrite(logic_assume(set_in(w,a)),equal);
  Theorem backward=logic_rewrite_reverse(logic_assume(set_in(w,b)),equal);
  Theorem both=proof_trans(proof_symm(bool_and_idempotent(boolean.True)),
    proof_congruence(boolean.And,proof_equation(forward),proof_equation(backward)));
  Theorem all=logic_close(fol_all_intro(quantified,logic_from_truth(boolean.True,both)));
  return theory_scratch_return(mark,proof_trans(all,extensionality));
}
Theorem set_equal_membership(Symbol a,Symbol b,SetMembershipProof prove,void *data) {
  Theorem fact=set_equal_membership_fact(a,b,prove,data);
  return fact?eq_eliminate(proof_as_application(fact,equality_axioms.Eq,a,b)):0;
}

static Symbol shifted(Symbol env) { return term(boolean.Pair, context.Bvar0, ctx_lift(env)); }

static void check_inverse(Symbol env, Symbol inverse, Theorem law) {
  ThmBody h = *get_thm(law);
  theory_require(h.out == ctx_comp(inverse, env) && h.f == context.Id && h.x == X && h.y == Y,
                 "set context substitution needs a proved left inverse");
}

static Theorem restore(Symbol value, Symbol env, Symbol inverse, Theorem law) {
  ScratchMark mark = theory_scratch_mark();
  check_inverse(env, inverse, law);
  Theorem result = ctx_associative(value, inverse, env);
  result = proof_trans(result, proof_congruence(context.Comp, proof_refl(value), law));
  return theory_scratch_return(mark, proof_trans(result, ctx_right_identity(value)));
}

static Theorem rebase_member(Symbol a, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = ctx_congruence(sets.In, context.Bvar0, ctx_lift(a), shifted(env));
  return theory_scratch_return(mark, proof_trans(result, proof_congruence(sets.In,
    ctx_normalize(context.Bvar0, shifted(env)), quant_rebase_lift(a, env))));
}

static Theorem subset_definition(Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_trans(set_definition(sets.Subset, a, b),
    quant_all_implies_definition(set_in(context.Bvar0, ctx_lift(a)), set_in(context.Bvar0, ctx_lift(b)))));
}

RECIPE3(set_subset_context) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=c;
  Symbol p=set_in(context.Bvar0,ctx_lift(a)), q=set_in(context.Bvar0,ctx_lift(b));
  Symbol body=term(boolean.Impl,p,q);
  Theorem result=proof_congruence(context.Comp,subset_definition(a,b),proof_refl(env));
  result=proof_trans(result,quant_all_context(body,env));
  Theorem rebased=ctx_congruence(boolean.Impl,p,q,shifted(env));
  rebased=proof_trans(rebased,proof_congruence(boolean.Impl,rebase_member(a,env),rebase_member(b,env)));
  result=proof_trans(result,proof_congruence(quantifiers.All,rebased,rebased));
  return theory_scratch_return(mark,proof_trans(result,
    proof_symm(subset_definition(ctx_comp(a,env),ctx_comp(b,env)))));
}

RECIPE2(set_bigunion_context) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=b;
  Theorem result=proof_congruence(context.Comp,set_definition(sets.Bigunion,a,a),proof_refl(env));
  result=proof_trans(result,set_iunion_context(a,context.Bvar0,env));
  Theorem head=ctx_stack_projection(context.Bvar0,ctx_lift(env),false);
  result=proof_trans(result,proof_congruence(sets.Iunion,proof_refl(ctx_comp(a,env)),head));
  return theory_scratch_return(mark,proof_trans(result,
    proof_symm(set_definition(sets.Bigunion,ctx_comp(a,env),ctx_comp(a,env)))));
}

typedef struct { Symbol a,b,env,inverse; Theorem law; } PairCompose;
static Theorem pair_compose_member(Symbol element, void *data) {
  PairCompose *p=data;
  Symbol back=ctx_comp(element,p->inverse), original=set_upair(p->a,p->b);
  Theorem restored=restore(element,p->env,p->inverse,p->law);
  Theorem left=ctx_congruence(sets.In,back,original,p->env);
  left=proof_trans(left,proof_congruence(sets.In,restored,proof_refl(ctx_comp(original,p->env))));
  Theorem right=proof_congruence(context.Comp,set_upair_membership(back,p->a,p->b),proof_refl(p->env));
  right=proof_trans(right,ctx_congruence(boolean.Or,eq_value(back,p->a),eq_value(back,p->b),p->env));
  Theorem first=ctx_congruence(equality_axioms.Eq,back,p->a,p->env);
  first=proof_trans(first,proof_congruence(equality_axioms.Eq,restored,proof_refl(ctx_comp(p->a,p->env))));
  Theorem second=ctx_congruence(equality_axioms.Eq,back,p->b,p->env);
  second=proof_trans(second,proof_congruence(equality_axioms.Eq,restored,proof_refl(ctx_comp(p->b,p->env))));
  right=proof_trans(right,proof_congruence(boolean.Or,first,second));
  right=proof_trans(right,proof_symm(set_upair_membership(element,ctx_comp(p->a,p->env),ctx_comp(p->b,p->env))));
  return proof_trans(proof_symm(left),right);
}
Theorem set_upair_compose(Symbol a, Symbol b, Symbol env, Symbol inverse, Theorem law) {
  ScratchMark mark=theory_scratch_mark();
  check_inverse(env,inverse,law);
  PairCompose data={a,b,env,inverse,law};
  Theorem result=set_equal_membership(ctx_comp(set_upair(a,b),env),
    set_upair(ctx_comp(a,env),ctx_comp(b,env)),pair_compose_member,&data);
  return theory_scratch_return(mark,result);
}

PROFILE_PROOF(set_subset_compose, (Symbol a, Symbol b, Symbol env, Symbol inverse, Theorem law), (a, b, env, inverse, law)) {
  ScratchMark mark = theory_scratch_mark();
  check_inverse(env, inverse, law);
  Symbol p = set_in(context.Bvar0, ctx_lift(a)), q = set_in(context.Bvar0, ctx_lift(b));
  Symbol body = term(boolean.Impl, p, q);
  Theorem result = proof_congruence(context.Comp, subset_definition(a, b), proof_refl(env));
  result = proof_trans(result, quant_all_compose(body, env, inverse, law));
  Theorem rebased = ctx_congruence(boolean.Impl, p, q, shifted(env));
  rebased = proof_trans(rebased, proof_congruence(boolean.Impl, rebase_member(a, env), rebase_member(b, env)));
  result = proof_trans(result, proof_congruence(quantifiers.All, rebased, rebased));
  return theory_scratch_return(mark,
    proof_trans(result, proof_symm(subset_definition(ctx_comp(a, env), ctx_comp(b, env)))));
}

typedef struct { Symbol a, body, env, inverse; Theorem law; bool image; } Compose;

static Theorem composed_membership(Symbol element, void *data) {
  ScratchMark mark = theory_scratch_mark();
  Compose *c = data;
  Symbol a = c->a, body = c->body, env = c->env;
  Symbol pulled = ctx_comp(element, c->inverse);
  Symbol original = c->image ? set_image(a, body) : set_select(a, body);
  Theorem restored = restore(element, env, c->inverse, c->law);
  Theorem membership = c->image ? set_image_membership(pulled, a, body) : set_select_membership(pulled, a, body);
  Theorem lhs = ctx_congruence(sets.In, pulled, original, env);
  lhs = proof_trans(lhs, proof_congruence(sets.In, restored, proof_refl(ctx_comp(original, env))));
  Theorem result = proof_trans(proof_symm(lhs),
    proof_congruence(context.Comp, membership, proof_refl(env)));
  if (!c->image) {
    result = proof_trans(result, ctx_congruence(boolean.And,
      set_in(pulled, a), ite_round(ctx_let(pulled, body)), env));
    Theorem member = ctx_congruence(sets.In, pulled, a, env);
    member = proof_trans(member, proof_congruence(sets.In, restored, proof_refl(ctx_comp(a, env))));
    Theorem evaluated = quant_let_compose(pulled, body, env);
    evaluated = proof_trans(evaluated, proof_congruence(context.Let, restored, proof_refl(quant_rebase(body, env))));
    Theorem test = proof_trans(quant_round_compose(ctx_let(pulled, body), env),
      ite_rewrite(evaluated, proof_refl(boolean.True), proof_refl(boolean.False)));
    result = proof_trans(result, proof_congruence(boolean.And, member, test));
    result = proof_trans(result, proof_symm(set_select_membership(element, ctx_comp(a, env), quant_rebase(body, env))));
  } else {
    Symbol p = set_in(context.Bvar0, ctx_lift(a)), q = eq_value(ctx_lift(pulled), body);
    Symbol conjunction = term(boolean.And, p, q);
    result = proof_trans(result, proof_congruence(context.Comp, quant_exists_and_definition(p, q), proof_refl(env)));
    result = proof_trans(result, quant_exists_compose(conjunction, env, c->inverse, c->law));
    Theorem selector = ctx_congruence(equality_axioms.Eq, ctx_lift(pulled), body, shifted(env));
    Theorem lifted = quant_rebase_lift(pulled, env);
    lifted = proof_trans(lifted, proof_congruence(context.Lift, restored, restored));
    selector = proof_trans(selector,
      proof_congruence(equality_axioms.Eq, lifted, proof_refl(quant_rebase(body, env))));
    Theorem rebased = ctx_congruence(boolean.And, p, q, shifted(env));
    rebased = proof_trans(rebased, proof_congruence(boolean.And, rebase_member(a, env), selector));
    result = proof_trans(result, proof_congruence(quantifiers.Exists, rebased, rebased));
    Symbol target_member = set_in(context.Bvar0, ctx_lift(ctx_comp(a, env)));
    Symbol target_selector = eq_value(ctx_lift(element), quant_rebase(body, env));
    result = proof_trans(result, proof_symm(quant_exists_and_definition(target_member, target_selector)));
    result = proof_trans(result, proof_symm(set_image_membership(element, ctx_comp(a, env), quant_rebase(body, env))));
  }
  return theory_scratch_return(mark, result);
}

static Theorem select_compose_derive(Symbol a, Symbol predicate, Symbol env, Symbol inverse, Theorem law) {
  ScratchMark mark = theory_scratch_mark();
  check_inverse(env, inverse, law);
  Compose data = { a, predicate, env, inverse, law, false };
  return theory_scratch_return(mark, set_equal_membership(ctx_comp(set_select(a, predicate), env),
    set_select(ctx_comp(a, env), quant_rebase(predicate, env)), composed_membership, &data));
}

static Theorem image_compose_derive(Symbol a, Symbol body, Symbol env, Symbol inverse, Theorem law) {
  ScratchMark mark = theory_scratch_mark();
  check_inverse(env, inverse, law);
  Compose data = { a, body, env, inverse, law, true };
  return theory_scratch_return(mark, set_equal_membership(ctx_comp(set_image(a, body), env),
    set_image(ctx_comp(a, env), quant_rebase(body, env)), composed_membership, &data));
}

static Theorem compose_binding(bool image, bool two, const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=two ? term(boolean.Pair,args[2],ctx_extend(args[3])) : ctx_extend(args[2]);
  Symbol inverse=two ? ctx_comp(context.Tail,context.Tail) : context.Tail;
  Theorem law=ctx_normalize(inverse,env);
  Theorem result=image ? image_compose_derive(args[0],args[1],env,inverse,law)
                       : select_compose_derive(args[0],args[1],env,inverse,law);
  return theory_scratch_return(mark,result);
}
static Theorem image_one(const Symbol *args) { return compose_binding(true,false,args); }
static Theorem image_two(const Symbol *args) { return compose_binding(true,true,args); }
static Theorem select_one(const Symbol *args) { return compose_binding(false,false,args); }
static Theorem select_two(const Symbol *args) { return compose_binding(false,true,args); }

static Theorem compose_shared(bool image, Symbol a, Symbol body, Symbol env, Symbol inverse, Theorem law) {
  check_inverse(env,inverse,law);
  Theorem d=theory_node(env).definition;
  if (d) {
    ThmBody h=*get_thm(d);
    if (h.f==boolean.Pair) {
      if (h.y==context.Id && inverse==context.Tail) {
        const ProofRecipe recipe={.name=image ? "schema image one binding" : "schema select one binding",
          .arity=3,.equation=true,.derive_many=image ? image_one : select_one};
        const Symbol args[]={a,body,h.x};
        return proof_recipe_apply_many(&recipe,args);
      }
      d=theory_node(h.y).definition;
      if (d) {
        ThmBody tail=*get_thm(d);
        if (tail.f==boolean.Pair && tail.y==context.Id && inverse==ctx_comp(context.Tail,context.Tail)) {
          const ProofRecipe recipe={.name=image ? "schema image two bindings" : "schema select two bindings",
            .arity=4,.equation=true,.derive_many=image ? image_two : select_two};
          const Symbol args[]={a,body,h.x,tail.x};
          return proof_recipe_apply_many(&recipe,args);
        }
      }
    }
  }
  return image ? image_compose_derive(a,body,env,inverse,law) : select_compose_derive(a,body,env,inverse,law);
}

PROFILE_PROOF(set_select_compose, (Symbol a, Symbol predicate, Symbol env, Symbol inverse, Theorem law), (a, predicate, env, inverse, law)) {
  return compose_shared(false,a,predicate,env,inverse,law);
}
PROFILE_PROOF(set_image_compose, (Symbol a, Symbol body, Symbol env, Symbol inverse, Theorem law), (a, body, env, inverse, law)) {
  return compose_shared(true,a,body,env,inverse,law);
}

PROFILE_PROOF(set_difference_compose, (Symbol a, Symbol b, Symbol env, Symbol inverse, Theorem law), (a, b, env, inverse, law)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol member = set_in(context.Bvar0, ctx_lift(b));
  Theorem result = set_select_compose(a, unary(boolean.Not, member), env, inverse, law);
  Theorem predicate = ctx_congruence_unary(boolean.Not, member, shifted(env));
  Theorem rebased = rebase_member(b, env);
  predicate = proof_trans(predicate, proof_congruence(boolean.Not, rebased, rebased));
  return theory_scratch_return(mark,
    proof_trans(result, proof_congruence(prover_select(), proof_refl(ctx_comp(a, env)), predicate)));
}

/* Membership characterizations contain quantifiers as well as pointwise
 * operations. Normalize their context maps without unfolding set objects
 * or assuming that a map has an inverse. */
static Theorem membership_normalize(Symbol value);
static Theorem membership_transport(Symbol value, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  Theorem normalized_env = membership_normalize(env);
  if (get_thm(normalized_env)->f != env) {
    Theorem result = proof_congruence(context.Comp, proof_refl(value), normalized_env);
    result = proof_trans(result, membership_transport(value, get_thm(normalized_env)->f));
    return theory_scratch_return(mark, result);
  }
  if (env == context.Id) return theory_scratch_return(mark, ctx_right_identity(value));
  /* These are the two formal object parameters of the three-variable schema,
   * not projections of the environment being transported. */
  if (value == boolean.P0 || value == boolean.P1)
    return theory_scratch_return(mark, proof_refl(ctx_comp(value, env)));
  Theorem definition = theory_node(value).definition;
  ThmBody h = definition ? *get_thm(definition) : (ThmBody){0};
  Theorem result;
  if (definition && h.f == quantifiers.Exists) {
    result = quant_exists_context(h.x, env);
    Theorem body = membership_normalize(quant_rebase(h.x, env));
    result = proof_trans(result, proof_congruence(quantifiers.Exists, body, body));
  } else if (definition && h.f == context.Comp) {
    result = ctx_associative(h.x, h.y, env);
    Theorem map = ctx_normalize(h.y, env);
    result = proof_trans(result, proof_congruence(context.Comp, proof_refl(h.x), map));
    result = proof_trans(result, membership_transport(h.x, get_thm(map)->f));
  } else if (definition && h.f == context.Lift) {
    result = proof_congruence(context.Comp, proof_expand(context.Lift, h.x, h.y), proof_refl(env));
    result = proof_trans(result, membership_transport(ctx_comp(h.x, context.Tail), env));
  } else if (definition && h.f == sets.Subset) {
    result = set_subset_context(h.x,h.y,env);
    Theorem first=membership_transport(h.x,env),second=membership_transport(h.y,env);
    result=proof_trans(result,proof_congruence(sets.Subset,first,second));
  } else if (definition && (h.f == sets.In || h.f == equality_axioms.Eq || h.f == boolean.And || h.f == boolean.Or)) {
    result = ctx_congruence(h.f, h.x, h.y, env);
    Theorem first = membership_transport(h.x, env), second = membership_transport(h.y, env);
    result = proof_trans(result, proof_congruence(h.f, first, second));
  } else {
    result = ctx_normalize(value, env);
  }
  return theory_scratch_return(mark, result);
}

static Theorem membership_normalize(Symbol value) {
  ScratchMark mark = theory_scratch_mark();
  Theorem definition = theory_node(value).definition;
  ThmBody h = definition ? *get_thm(definition) : (ThmBody){0};
  Theorem result = proof_refl(value);
  if (definition && h.f == context.Comp) {
    result = membership_transport(h.x, h.y);
  } else if (definition && h.f == context.Lift) {
    result = proof_trans(proof_expand(context.Lift, h.x, h.y), membership_transport(h.x, context.Tail));
  } else if (definition && h.f == quantifiers.ExistsAnd) {
    result = quant_exists_and_definition(h.x, h.y);
    result = proof_trans(result, membership_normalize(get_thm(result)->f));
  } else if (definition && h.f == quantifiers.Exists) {
    /* A binder observes only pair-shaped contexts; do not assume pair eta.
     * Normalize the body on those contexts using propagation at ctxId. */
    result = proof_trans(proof_symm(ctx_right_identity(value)), quant_exists_context(h.x, context.Id));
    Theorem body = membership_normalize(quant_rebase(h.x, context.Id));
    result = proof_trans(result, proof_congruence(quantifiers.Exists, body, body));
  } else if (definition && (h.f == sets.In || h.f == equality_axioms.Eq ||
                           h.f == boolean.And || h.f == boolean.Pair)) {
    Theorem first = membership_normalize(h.x);
    Theorem second = h.x == h.y ? first : membership_normalize(h.y);
    result = proof_congruence(h.f, first, second);
  }
  return theory_scratch_return(mark, result);
}

/* Close the membership axiom over its element BEFORE composing with an
 * arbitrary map. Otherwise only elements of the form z ** env would be
 * covered, which is the reason the old helpers needed a left inverse. */
static Symbol iunion_characterization(Symbol index, Symbol body) {
  Symbol head = context.Bvar0;
  Symbol skip = term(boolean.Pair, head, ctx_comp(context.Tail, context.Tail));
  Symbol member = set_in(head, ctx_lift(set_iunion(index, body)));
  Symbol indexed = set_in(head, ctx_lift(ctx_lift(index)));
  Symbol contains = set_in(ctx_lift(head), ctx_comp(body, skip));
  return eq_value(member, quant_exists(term(boolean.And, indexed, contains)));
}

static Theorem iunion_characterization_all(Symbol index, Symbol body) {
  ScratchMark mark = theory_scratch_mark();
  Symbol predicate = iunion_characterization(index, body);
  Symbol witness = quant_choice(unary(boolean.Not, predicate));
  Theorem member = set_iunion_membership(witness, index, body);
  member = proof_trans(member, membership_normalize(get_thm(member)->f));
  Theorem truth = proof_equation(eq_introduce(member));
  Theorem evaluation = proof_trans(proof_expand(context.Let, witness, predicate),
                                   membership_transport(predicate, ctx_extend(witness)));
  truth = proof_trans(truth, proof_symm(evaluation));
  Theorem rounded = ite_rewrite(truth, proof_refl(boolean.True), proof_refl(boolean.False));
  rounded = proof_trans(proof_symm(ite_true(boolean.True, boolean.False)), rounded);
  return theory_scratch_return(mark,
    proof_trans(rounded, proof_symm(quant_all_counterexample(predicate))));
}

/* The same universally closed characterization argument for unordered
 * pairs. Closing over the element first removes the inverse requirement. */
typedef struct { Symbol a,b,env,predicate; Theorem all; } UpairContext;
static Theorem upair_context_member(Symbol element, void *data) {
  UpairContext *c=data;
  Symbol rebased=quant_rebase(c->predicate,c->env);
  Theorem truth=bool_apply_implication(quant_all_eliminate(element,rebased),c->all);
  Theorem evaluated=quant_rebase_at(element,c->predicate,c->env);
  evaluated=proof_trans(evaluated,membership_transport(c->predicate,term(boolean.Pair,element,c->env)));
  ThmBody eq=*get_thm(theory_node(get_thm(evaluated)->f).definition);
  theory_require(eq.f==equality_axioms.Eq,"transported pair membership equality");
  truth=proof_trans(truth,ite_rewrite(evaluated,proof_refl(boolean.True),proof_refl(boolean.False)));
  truth=proof_trans(truth,proof_symm(eq_proposition(eq.x,eq.y)));
  Theorem result=eq_eliminate(proof_as_application(truth,equality_axioms.Eq,eq.x,eq.y));
  return proof_trans(result,proof_symm(set_upair_membership(element,ctx_comp(c->a,c->env),ctx_comp(c->b,c->env))));
}
static Theorem upair_context_schema(void) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=boolean.P0,b=boolean.P1,env=Y;
  Symbol predicate=eq_value(set_in(context.Bvar0,ctx_lift(set_upair(a,b))),
    term(boolean.Or,eq_value(context.Bvar0,ctx_lift(a)),eq_value(context.Bvar0,ctx_lift(b))));
  Symbol witness=quant_choice(unary(boolean.Not,predicate));
  Theorem truth=proof_equation(eq_introduce(set_upair_membership(witness,a,b)));
  Theorem evaluated=proof_trans(proof_expand(context.Let,witness,predicate),
    membership_transport(predicate,ctx_extend(witness)));
  truth=proof_trans(truth,proof_symm(evaluated));
  truth=ite_rewrite(truth,proof_refl(boolean.True),proof_refl(boolean.False));
  truth=proof_trans(proof_symm(ite_true(boolean.True,boolean.False)),truth);
  Theorem all=proof_trans(truth,proof_symm(quant_all_counterexample(predicate)));
  all=ctx_transport(all,env);
  all=proof_trans(all,quant_all_context(predicate,env));
  UpairContext data={a,b,env,predicate,all};
  return theory_scratch_return(mark,set_equal_membership(ctx_comp(set_upair(a,b),env),
    set_upair(ctx_comp(a,env),ctx_comp(b,env)),upair_context_member,&data));
}
static Theorem upair_context_derive(Symbol a, Symbol b, Symbol env) {
  ScratchMark mark=theory_scratch_mark();
  Theorem schema=upair_context_schema();
  if (a==boolean.P0 && b==boolean.P1 && env==Y) return theory_scratch_return(mark,schema);
  Theorem result=proof_equation(proof_instantiate3(schema,a,b,env));
  result=proof_trans(result,proof_expand(get_thm(schema)->f,term(boolean.Pair,a,b),env));
  return theory_scratch_return(mark,result);
}
Theorem set_upair_context(Symbol a, Symbol b, Symbol env) {
  static const ProofRecipe recipe={.name="upair context propagation",.arity=3,
    .equation=true,.derive=upair_context_derive};
  return proof_recipe_apply(&recipe,a,b,env);
}

typedef struct { Symbol index, body, env, predicate; Theorem all; } IunionContext;
static Theorem iunion_context_member(Symbol element, void *data) {
  ScratchMark mark = theory_scratch_mark();
  IunionContext *c = data;
  Symbol rebased = quant_rebase(c->predicate, c->env);
  Theorem truth = bool_apply_implication(quant_all_eliminate(element, rebased), c->all);
  Theorem evaluate = quant_rebase_at(element, c->predicate, c->env);
  evaluate = proof_trans(evaluate,
    membership_transport(c->predicate, term(boolean.Pair, element, c->env)));
  ThmBody equal = *get_thm(theory_node(get_thm(evaluate)->f).definition);
  theory_require(equal.f == equality_axioms.Eq, "transported membership characterization is an equality");
  truth = proof_trans(truth, ite_rewrite(evaluate, proof_refl(boolean.True), proof_refl(boolean.False)));
  truth = proof_trans(truth, proof_symm(eq_proposition(equal.x, equal.y)));
  Theorem result = eq_eliminate(proof_as_application(truth, equality_axioms.Eq, equal.x, equal.y));
  Theorem target = set_iunion_membership(element, ctx_comp(c->index, c->env), quant_rebase(c->body, c->env));
  target = proof_trans(target, membership_normalize(get_thm(target)->f));
  return theory_scratch_return(mark, proof_trans(result, proof_symm(target)));
}

static Theorem iunion_context_schema(void) {
  ScratchMark mark = theory_scratch_mark();
  /* Three independent parameters, with no syntax-specific assumptions. */
  Symbol index = boolean.P0, body = boolean.P1, env = Y;
  Symbol predicate = iunion_characterization(index, body);
  Theorem all = proof_congruence(context.Comp, iunion_characterization_all(index, body), proof_refl(env));
  all = proof_trans(proof_symm(ctx_true(env)), all);
  all = proof_trans(all, quant_all_context(predicate, env));
  IunionContext data = {index, body, env, predicate, all};
  Theorem result = set_equal_membership(ctx_comp(set_iunion(index, body), env),
    set_iunion(ctx_comp(index, env), quant_rebase(body, env)), iunion_context_member, &data);
  return theory_scratch_return(mark, result);
}

static Theorem iunion_context_derive(Symbol index, Symbol body, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  Theorem schema = iunion_context_schema();
  if (index == boolean.P0 && body == boolean.P1 && env == Y)
    return theory_scratch_return(mark, schema);
  Theorem result = proof_equation(proof_instantiate3(schema, index, body, env));
  result = proof_trans(result, proof_expand(get_thm(schema)->f, term(boolean.Pair, index, body), env));
  return theory_scratch_return(mark, result);
}

Theorem set_iunion_context(Symbol index, Symbol body, Symbol env) {
  static const ProofRecipe recipe = {.name="iunion context propagation", .arity=3,
    .equation=true, .derive=iunion_context_derive};
  return proof_recipe_apply(&recipe, index, body, env);
}
RECIPE2(set_singleton_context) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=proof_congruence(context.Comp,set_definition(sets.Singleton,a,a),proof_refl(b));
  result=proof_trans(result,set_upair_context(a,a,b));
  return theory_scratch_return(mark,proof_trans(result,proof_symm(set_definition(sets.Singleton,ctx_comp(a,b),ctx_comp(a,b)))));
}
RECIPE3(set_image_context) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=c;
  Theorem result=proof_congruence(context.Comp,set_definition(sets.Image,a,b),proof_refl(env));
  result=proof_trans(result,set_iunion_context(a,set_singleton(b),env));
  result=proof_trans(result,proof_congruence(sets.Iunion,proof_refl(ctx_comp(a,env)),set_singleton_context_derive(b,shifted(env))));
  return theory_scratch_return(mark,proof_trans(result,proof_symm(set_definition(sets.Image,ctx_comp(a,env),quant_rebase(b,env)))));
}
RECIPE3(set_select_context) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=c,sub=shifted(env),one=set_singleton(context.Bvar0),body=ite(b,one,boolean.False);
  Theorem result=proof_congruence(context.Comp,set_definition(prover_select(),a,b),proof_refl(env));
  result=proof_trans(result,set_iunion_context(a,body,env));
  Symbol branches=term(boolean.Pair,one,boolean.False);
  Theorem children=ctx_congruence(boolean.Pair,one,boolean.False,sub);
  Theorem head=proof_trans(set_singleton_context_derive(context.Bvar0,sub),
    proof_congruence(sets.Singleton,ctx_stack_projection(context.Bvar0,ctx_lift(env),false),ctx_stack_projection(context.Bvar0,ctx_lift(env),false)));
  children=proof_trans(children,proof_congruence(boolean.Pair,head,ctx_false(sub)));
  Theorem mapped=ctx_congruence(conditional.Ite,b,branches,sub);
  mapped=proof_trans(mapped,proof_congruence(conditional.Ite,proof_refl(quant_rebase(b,env)),children));
  result=proof_trans(result,proof_congruence(sets.Iunion,proof_refl(ctx_comp(a,env)),mapped));
  return theory_scratch_return(mark,proof_trans(result,proof_symm(set_definition(prover_select(),ctx_comp(a,env),quant_rebase(b,env)))));
}

/* Close the membership characterization before composing the environment.
 * This needs no inverse of the context map and adds no opaque assumptions. */
typedef struct {Symbol a,env,predicate;Theorem all;} PowersetContext;
static Theorem powerset_context_member(Symbol element,void *data) {
  PowersetContext *c=data;Symbol rebased=quant_rebase(c->predicate,c->env);
  Theorem truth=bool_apply_implication(quant_all_eliminate(element,rebased),c->all);
  Theorem evaluated=proof_trans(quant_rebase_at(element,c->predicate,c->env),membership_transport(c->predicate,term(boolean.Pair,element,c->env)));
  ThmBody eq=*get_thm(theory_node(get_thm(evaluated)->f).definition);
  theory_require(eq.f==equality_axioms.Eq,"transported powerset characterization");
  truth=proof_trans(truth,ite_rewrite(evaluated,proof_refl(boolean.True),proof_refl(boolean.False)));
  truth=proof_trans(truth,proof_symm(eq_proposition(eq.x,eq.y)));
  Theorem equality=eq_eliminate(proof_as_application(truth,equality_axioms.Eq,eq.x,eq.y));
  return proof_trans(equality,set_powerset_membership(element,ctx_comp(c->a,c->env)));
}
static Theorem powerset_context_schema(void) {
  ScratchMark mark=theory_scratch_mark();Symbol a=X,env=Y;
  Symbol predicate=eq_value(set_in(context.Bvar0,ctx_lift(unary(sets.Powerset,a))),set_subset(context.Bvar0,ctx_lift(a)));
  Symbol witness=quant_choice(unary(boolean.Not,predicate));
  Theorem truth=proof_equation(eq_introduce(proof_symm(set_powerset_membership(witness,a))));
  Theorem evaluated=proof_trans(proof_expand(context.Let,witness,predicate),membership_transport(predicate,ctx_extend(witness)));
  truth=proof_trans(truth,proof_symm(evaluated));
  truth=ite_rewrite(truth,proof_refl(boolean.True),proof_refl(boolean.False));
  truth=proof_trans(proof_symm(ite_true(boolean.True,boolean.False)),truth);
  Theorem all=proof_trans(truth,proof_symm(quant_all_counterexample(predicate)));
  all=ctx_transport(all,env);
  all=proof_trans(all,quant_all_context(predicate,env));
  PowersetContext data={a,env,predicate,all};
  return theory_scratch_return(mark,set_equal_membership(ctx_comp(unary(sets.Powerset,a),env),unary(sets.Powerset,ctx_comp(a,env)),powerset_context_member,&data));
}

RECIPE2(set_powerset_context) {
  ScratchMark mark=theory_scratch_mark();Theorem schema=powerset_context_schema();
  if(a==X && b==Y)return theory_scratch_return(mark,schema);
  Theorem result=proof_equation(proof_instantiate(schema,a,b));
  result=proof_trans(result,proof_expand(get_thm(schema)->f,a,b));
  return theory_scratch_return(mark,result);
}
