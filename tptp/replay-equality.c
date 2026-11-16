#include "replay-internal.h"
typedef struct {
  WalkMemo left,right,proofs;
} ObjectCongruence;

static Theorem replay_congruence_match(Replay *replay, Symbol a, Symbol b);
static Theorem replay_imp_trans(Replay *replay, Theorem a, Theorem b);
static Symbol replay_congruence_value(Replay *replay, Symbol s,Symbol argument,Symbol fixed,WalkMemo *memo);
static Theorem replay_node_congruence(Replay *replay, ThmBody h, Symbol a, Symbol b, Symbol fixed,ObjectCongruence *plan);
static Theorem replay_expression_congruence_uncached(Replay *replay, Symbol s, Symbol a, Symbol b,
                                     Symbol fixed,ObjectCongruence *plan);
static Theorem replay_expression_congruence(Replay *replay, Symbol s,Symbol a,Symbol b,Symbol fixed,ObjectCongruence *plan);
static Theorem replay_operator_meet_congruence(Replay *replay, Symbol op, Symbol a, Symbol b,
                                        Symbol fixed);
static Theorem replay_congruence(Symbol op, Theorem a, Theorem b);
static Theorem replay_unchanged(Replay *replay, Symbol guard, Symbol value);
static uint64_t replay_motive_hash(uint64_t h,uint64_t value);
static Theorem replay_cached_motive(Replay *replay, IrNode *n,IrNode *v,Theorem equality,bool proposition,
                            bool project,bool native);
static Theorem replay_motive(Replay *replay, IrNode *n,IrNode *v,Theorem e,bool proposition,bool project);
static Theorem replay_native_motive(Replay *replay, IrNode *n,IrNode *v,Theorem e,bool proposition,bool project);
static Theorem replay_motive_tuple(Replay *replay, IrNode **nodes, size_t n, IrNode *v,
                            Theorem equality);
static Theorem replay_pack_equalities(Replay *replay, Theorem *values, size_t n, Symbol guard);
static Theorem replay_lift_operation(Symbol op, Symbol a, Symbol b);
static Theorem replay_lift_equality_law(Symbol guard, Symbol a, Symbol b);
static Theorem replay_lift_equality(Replay *replay, Theorem equality);
static Theorem replay_quantified_equality_law(Symbol op,Symbol a,Symbol b,Symbol unused);
static Theorem replay_close_motive_binder(Replay *replay, Symbol op,Symbol guard,Theorem body);
static Theorem replay_quantified_motive(Replay *replay, IrNode *n,IrNode *v,Theorem equality,bool native);
static Theorem replay_motive_uncached(Replay *replay, IrNode *n, IrNode *v, Theorem equality, bool proposition,
                      bool project);
static Theorem replay_native_motive_tuple(Replay *replay, IrNode **nodes, size_t n, IrNode *v,
                            Theorem equality);
static Theorem replay_native_pack_equalities(Theorem *values, size_t n, Symbol guard);
static Theorem replay_native_motive_uncached(Replay *replay, IrNode *n, IrNode *v, Theorem equality, bool proposition,
                      bool project);
static Theorem replay_unit_evidence(Replay *replay, IrNode *n, Symbol guard, unsigned depth);
/* Congruence preparation already exposes definitions syntactically. Align
 * its result with a folded operator by opening that operator explicitly,
 * without changing the quantifier evaluator's normal form. */
static Theorem replay_congruence_match(Replay *replay, Symbol a, Symbol b) {
  Theorem same = fol_match(a, b);
  if (same)
    return same;
  ThmBody x, y;
  if (replay_defined_head(replay, a, &x) && replay_defined_head(replay, b, &y)) {
    if (x.f == y.f)
      return proof_congruence(x.f, replay_congruence_match(replay, x.x, y.x),
                              replay_congruence_match(replay, x.y, y.y));
    for (size_t i = replay->fold_count; i--;) {
      if (y.f == replay->folds[i].operation) {
        Theorem expanded = replay_expand_operator(replay, y.f, y.x, y.y);
        return proof_trans(replay_congruence_match(replay, a, get_thm(expanded)->f),
                           proof_symm(expanded));
      }
      if (x.f == replay->folds[i].operation) {
        Theorem expanded = replay_expand_operator(replay, x.f, x.x, x.y);
        return proof_trans(expanded, replay_congruence_match(replay, get_thm(expanded)->f, b));
      }
    }
  }
  return fol_equal(a, b);
}
static Theorem replay_imp_trans(Replay *replay, Theorem a, Theorem b) {
  if (get_thm(a)->y != get_thm(b)->x)
    a = logic_rewrite(a, replay_congruence_match(replay, get_thm(a)->y, get_thm(b)->x));
  return bool_implication_transitive(a, b);
}
/* Plan the substituted expression, without proving applications which are
 * used only to inspect their output. Actual congruence and refolding below
 * still establish every equality used by the kernel. */
static Symbol replay_congruence_value(Replay *replay, Symbol s,Symbol argument,Symbol fixed,WalkMemo *memo) {
  uint64_t found=replay_walk_entry(replay, memo,s)->value;
  if(found)return found-1;
  TheoryNode node=theory_node(s);Symbol value;
  if(proof_template_constructor(s) || node.constant || !node.definition)
    value=term(s,argument,fixed);
  else {
    ThmBody h=*get_thm(node.definition);
    Symbol a=replay_congruence_value(replay, h.x,argument,fixed,memo),
           b=h.x==h.y?a:replay_congruence_value(replay, h.y,argument,fixed,memo);
    value=term(h.f,a,b);
  }
  replay_walk_entry(replay, memo,s)->value=value+1;return value;
}
static Theorem replay_node_congruence(Replay *replay, ThmBody h, Symbol a, Symbol b, Symbol fixed,ObjectCongruence *plan) {
  Symbol e = eq_value(a, b);
  Symbol x=replay_congruence_value(replay, h.x,a,fixed,&plan->left),xx=replay_congruence_value(replay, h.x,b,fixed,&plan->right),
         y=replay_congruence_value(replay, h.y,a,fixed,&plan->left),yy=replay_congruence_value(replay, h.y,b,fixed,&plan->right);
  if (x == xx && y == yy)
    return logic_from_truth(e, proof_equation(eq_reflexive(term(h.f, x, y))));
  if(ctx_is_pointwise(h.f) && x==xx)
    return replay_imp_trans(replay, replay_expression_congruence(replay, h.y,a,b,fixed,plan),eq_right_congruence(h.f,y,yy,x));
  Theorem first = replay_expression_congruence(replay, h.x, a, b, fixed,plan);
  if (h.f == context.Let) {
    replay_require(replay, y == yy, "function-body substitution is not object congruence");
    return replay_imp_trans(replay, first, eq_let_substitution(x, xx, y));
  }
  if (ctx_is_pointwise(h.f)) {
    if(y==yy)return replay_imp_trans(replay, first,eq_pointwise_congruence(h.f,x,xx,y));
    Theorem second =
        h.x == h.y ? first : replay_expression_congruence(replay, h.y, a, b, fixed,plan);
    return logic_eq_congruence(h.f, first, second);
  }
  replay_require(replay, y == yy, "unsupported varying interpretation argument");
  return replay_imp_trans(replay, first, replay_operator_congruence(replay, h.f, x, xx, y));
}
static Theorem replay_expression_congruence_uncached(Replay *replay, Symbol s, Symbol a, Symbol b,
                                     Symbol fixed,ObjectCongruence *plan) {
  Symbol left = replay_congruence_value(replay, s,a,fixed,&plan->left),
         right = replay_congruence_value(replay, s,b,fixed,&plan->right),
         e = eq_value(a, b);
  if (left == right)
    return logic_from_truth(e, proof_equation(eq_reflexive(left)));
  if (s == X)
    return logic_assume(e);
  if (ctx_is_pointwise(s))
    return eq_pointwise_congruence(s,a,b,fixed);
  Theorem d = theory_node(s).definition;
  replay_require(replay, d != 0, "unsupported opaque varying expression");
  ThmBody h = *get_thm(d);
  if (h.f == X || h.f == Y)
    return replay_expression_congruence(replay, h.f == X ? h.x : h.y, a, b, fixed,plan);
  Theorem t = replay_node_congruence(replay, h, a, b, fixed,plan);
  ThmBody eq = *get_thm(theory_node(get_thm(t)->y).definition);
  Theorem l = replay_congruence_match(replay, eq.x, left), r = replay_congruence_match(replay, eq.y, right);
  return logic_rewrite(t, proof_congruence(equality_axioms.Eq, l, r));
}
static Theorem replay_expression_congruence(Replay *replay, Symbol s,Symbol a,Symbol b,Symbol fixed,ObjectCongruence *plan) {
  Theorem t=replay_walk_entry(replay, &plan->proofs,s)->value;
  if(t)return t;
  t=replay_expression_congruence_uncached(replay, s,a,b,fixed,plan);
  replay_walk_entry(replay, &plan->proofs,s)->value=t;return t;
}
Theorem replay_expand_operator(Replay *replay, Symbol op, Symbol a, Symbol b) {
  if(!theory_node(op).definition)return proof_equation_symm(proof_app(op,a,b));
  ThmBody h = *get_thm(theory_node(op).definition);
  ModelSubstitution *sub=replay->model_substitution && b==replay->model_data?replay->model_substitution:NULL;
  if(!sub && replay->use_split_model && b==replay_baseline_data())sub=model_baseline_substitution();
  Theorem x = sub?model_substitution_term_at(sub,h.x,a):proof_template_substitute(h.x, a, b),
          y = h.x == h.y ? x : (sub?model_substitution_term_at(sub,h.y,a):proof_template_substitute(h.y, a, b)),
          out = proof_app(h.f, get_thm(x)->out, get_thm(y)->out),
          t = theory_scratch_reserve(1);
  replay_require(replay, rule_substitute2(theory_node(op).definition, x, y, out, t),
          "operator expansion");
  return proof_equation_symm(t);
}
Theorem replay_operator_congruence_derive(Replay *replay, Symbol op, Symbol a, Symbol b,
                                          Symbol fixed) {
  Decl *decl = replay_operator_decl(replay, op);
  /* A binder inside an abbreviation is not a pointwise operation on its
   * body. Use substitution through the folded operator, just as for a
   * Skolem function; the resulting first-argument law is cached once. */
  if ((decl && decl->skolem) || (replay_abbreviation_operator(replay, op) && replay_quantified_part(replay, op))) {
    Symbol data =
        term(boolean.Pair, ctx_lift(unary(boolean.P0, fixed)),
             ctx_comp(unary(boolean.P1, fixed), ctx_keep(context.Tail)));
    Symbol body = term(op, context.Bvar0, data);
    Theorem t = fol_object_congruence(logic_assume(eq_value(a, b)), body);
    ThmBody eq = *get_thm(theory_node(get_thm(t)->y).definition);
    Theorem left=0,right=0;
    {
      if(!replay->extra_model)replay->extra_model=extra_model_begin(replay->C,replay->model_data?replay->model_data:Y,replay_callback_expand_operator,fol_equal,replay_callback_operator_congruence);
      Theorem x=extra_model_normal(replay->extra_model,eq.x),y=extra_model_normal(replay->extra_model,eq.y);
      ThmBody hx=*get_thm(theory_node(get_thm(x)->f).definition),hy=*get_thm(theory_node(get_thm(y)->f).definition);
      Theorem lx=replay_canonical_model_at(replay, get_thm(x)->f,hx,false,fixed),ry=replay_canonical_model_at(replay, get_thm(y)->f,hy,false,fixed);
      if(lx)left=proof_trans(x,proof_trans(lx,fol_equal(get_thm(lx)->f,term(op,a,fixed))));
      if(ry)right=proof_trans(y,proof_trans(ry,fol_equal(get_thm(ry)->f,term(op,b,fixed))));
    }
    if(!left)left=fol_equal(eq.x,term(op,a,fixed));
    if(!right)right=fol_equal(eq.y,term(op,b,fixed));
    return logic_rewrite(t, proof_congruence(equality_axioms.Eq, left, right));
  }

  Theorem d = theory_node(op).definition;
  replay_require(replay, d != 0, "defined first-argument congruence required");
  ThmBody h = *get_thm(d);
  ObjectCongruence plan={0};
  Theorem t = (h.f == X || h.f == Y)
                  ? replay_expression_congruence(replay, h.f == X ? h.x : h.y, a, b, fixed,&plan)
                  : replay_node_congruence(replay, h, a, b, fixed,&plan);
  free(plan.left.entries);free(plan.right.entries);free(plan.proofs.entries);
  Theorem refold=proof_congruence(equality_axioms.Eq,
                          proof_symm(replay_expand_operator(replay, op, a, fixed)),
                          proof_symm(replay_expand_operator(replay, op, b, fixed)));
  refold=proof_trans(replay_congruence_match(replay, get_thm(t)->y,get_thm(refold)->out),refold);
  return logic_rewrite(t,refold);
}
Theorem replay_operator_congruence(Replay *replay, Symbol op, Symbol a, Symbol b,
                                   Symbol fixed) {
  replay_callbacks_require(replay);
  ProofRecipe r = {.name = "TPTP first argument equality.v1",
                   .arity = 3,
                   .parameter = op,
                   .derive_for = replay_callback_operator_congruence_derive};
  return proof_recipe_apply(&r, a, b, fixed);
}
Theorem replay_operator_meet_derive(Replay *replay, Symbol op, Symbol a, Symbol b,
                                    Symbol fixed) {
  return meet_from_implication(replay_operator_congruence_derive(replay, op, a, b, fixed));
}
static Theorem replay_operator_meet_congruence(Replay *replay, Symbol op, Symbol a, Symbol b,
                                        Symbol fixed) {
  replay_callbacks_require(replay);
  ProofRecipe r = {.name = "TPTP first argument meet equality.v1",
                   .arity = 3,
                   .parameter = op,
                   .derive_for = replay_callback_operator_meet_derive};
  return proof_recipe_apply(&r, a, b, fixed);
}
static Theorem replay_congruence(Symbol op, Theorem a, Theorem b) {
  return meet_eq_congruence(op, a, b);
}
static Theorem replay_unchanged(Replay *replay, Symbol guard, Symbol value) {
  return replay_from_truth(replay, guard, proof_equation(eq_reflexive(value)));
}
static uint64_t replay_motive_hash(uint64_t h,uint64_t value) {
  return (h^value)*UINT64_C(1099511628211);
}
void replay_clear_motives(Replay *replay) {
  for(size_t i=0;i<replay->motive_capacity;++i)
    for(MotiveMemo *m=replay->motive_table[i],*next;m;m=next) {
      next=m->next;theory_release(m->proof);free(m->values);free(m);
    }
  free(replay->motive_table);replay->motive_table=NULL;replay->motive_capacity=replay->motive_count=0;
}
static Theorem replay_cached_motive(Replay *replay, IrNode *n,IrNode *v,Theorem equality,bool proposition,
                            bool project,bool native) {
  if(n==v) {
    replay_require(replay, !proposition,"object motive variable used as proposition");
    return equality;
  }
  ThmBody h=*get_thm(equality);
  TermSupport support=term_support(replay->layouts,n);
  Symbol *values=replay_allocate(replay, support.count*2,sizeof(*values));
  size_t count=0;bool dependent=false;
  unsigned mode=(unsigned)proposition|((unsigned)project<<1)|((unsigned)native<<2);
  uint64_t hash=replay_motive_hash(replay_motive_hash(n->id,v->id),mode);
  hash=replay_motive_hash(replay_motive_hash(hash,replay->model_data),replay->C);
  hash=replay_motive_hash(hash,replay->context_depth);
  hash=replay_motive_hash(replay_motive_hash(replay_motive_hash(replay_motive_hash(hash,h.out),h.f),h.x),h.y);
  for(size_t i=0;i<support.count;++i) {
    if(support.variables[i]==v){dependent=true;continue;}
    Binding *b=replay_binding(replay, support.variables[i],true);
    values[count++]=b->value;values[count++]=b->depth;
    hash=replay_motive_hash(replay_motive_hash(hash,b->value),b->depth);
  }
  if(replay->motive_capacity)
    for(MotiveMemo *m=replay->motive_table[hash&(replay->motive_capacity-1)];m;m=m->next)
      if(m->hash==hash && m->term==n && m->variable==v && m->mode==mode &&
         m->data==replay->model_data && m->condition==replay->C && m->depth==replay->context_depth &&
         !memcmp(&m->equality,&h,sizeof(h)) && m->count==count &&
         !memcmp(m->values,values,count*sizeof(*values))) {
        ++replay->motive_hits;free(values);return m->proof;
      }
  Theorem result;
  if(!dependent) {
    Symbol value=proposition?replay_formula(replay, n):replay_object(replay, n,project);
    result=native?proof_refl(value):replay_unchanged(replay, h.x,value);
  } else result=native?replay_native_motive_uncached(replay, n,v,equality,proposition,project):
                       replay_motive_uncached(replay, n,v,equality,proposition,project);
  ThmBody result_body=*get_thm(result);
  if(native && result_body.out==result_body.f && result_body.x==X && result_body.y==Y) {
    /* In particular X/Y identities are borrowed from the enclosing scratch
     * cache. They are already cheap and must not acquire a shorter owner. */
    free(values);return result;
  }
  if(replay->motive_count==replay->motive_capacity) {
    size_t cap=replay->motive_capacity?replay->motive_capacity*2:128;
    replay_require(replay, cap>replay->motive_capacity,"motive cache size");
    MotiveMemo **table=replay_allocate(replay, cap,sizeof(*table));
    for(size_t i=0;i<replay->motive_capacity;++i)
      for(MotiveMemo *m=replay->motive_table[i],*next;m;m=next) {
        next=m->next;size_t j=m->hash&(cap-1);m->next=table[j];table[j]=m;
      }
    free(replay->motive_table);replay->motive_table=table;replay->motive_capacity=cap;
  }
  /* Some primitive results are borrowed permanent reservations, rather
   * than reference-owned cache entries. Give those an independent lifetime. */
  if(theory_is_reserved(result)) {
    ThmBody body=*get_thm(result);
    Theorem x=proof_refl(body.x),y=proof_refl(body.y),out=proof_refl(body.out);
    Theorem owned=theory_scratch_reserve(1);
    replay_require(replay, rule_substitute1(result,x,y,out,owned),"retain motive theorem");
    result=owned;
  }
  size_t slot=hash&(replay->motive_capacity-1);
  MotiveMemo *m=replay_allocate(replay, 1,sizeof(*m));
  *m=(MotiveMemo){n,v,h,replay->model_data,replay->C,replay->context_depth,mode,count,hash,values,
                  theory_retain(result),replay->motive_table[slot]};
  replay->motive_table[slot]=m;++replay->motive_count;++replay->motive_builds;return m->proof;
}
static Theorem replay_motive(Replay *replay, IrNode *n,IrNode *v,Theorem e,bool proposition,bool project) {
  return replay_cached_motive(replay, n,v,e,proposition,project,false);
}
static Theorem replay_native_motive(Replay *replay, IrNode *n,IrNode *v,Theorem e,bool proposition,bool project) {
  return replay_cached_motive(replay, n,v,e,proposition,project,true);
}
static Theorem replay_motive_tuple(Replay *replay, IrNode **nodes, size_t n, IrNode *v,
                            Theorem equality) {
  if (n == 1)
    return replay_motive(replay, *nodes, v, equality, false, false);
  size_t k = (n + 1) / 2;
  return replay_congruence(boolean.Pair, replay_motive_tuple(replay, nodes, k, v, equality),
                           replay_motive_tuple(replay, nodes + k, n - k, v, equality));
}
static Theorem replay_pack_equalities(Replay *replay, Theorem *values, size_t n, Symbol guard) {
  if (!n)
    return replay_unchanged(replay, guard, X);
  if (n == 1)
    return values[0];
  size_t k = (n + 1) / 2;
  return replay_congruence(boolean.Pair, replay_pack_equalities(replay, values, k, guard),
                           replay_pack_equalities(replay, values + k, n - k, guard));
}
/* Pointwise lifting, with the operands kept opaque. */
static Theorem replay_lift_operation(Symbol op, Symbol a, Symbol b) {
  Theorem t = proof_expand(context.Lift, term(op,a,b), term(op,a,b));
  t = proof_trans(t, ctx_congruence(op,a,b,context.Tail));
  return proof_trans(t, proof_congruence(op,
      proof_symm(proof_expand(context.Lift,a,a)),
      proof_symm(proof_expand(context.Lift,b,b))));
}
static Theorem replay_lift_equality_law(Symbol guard, Symbol a, Symbol b) {
  Theorem t = replay_lift_operation(boolean.And,guard,eq_value(a,b));
  return proof_trans(t,proof_congruence(boolean.And,proof_refl(ctx_lift(guard)),
                                      replay_lift_operation(equality_axioms.Eq,a,b)));
}
static Theorem replay_lift_equality(Replay *replay, Theorem equality) {
  ThmBody h=*get_thm(equality), e;
  replay_require(replay, h.out==h.x && h.f==boolean.And && replay_defined_head(replay, h.y,&e) &&
          e.f==equality_axioms.Eq,"guarded equality under binder");
  static const ProofRecipe law={.name="TPTP lift meet equality.v1",.arity=3,
                               .derive=replay_lift_equality_law,.equation=true};
  Theorem t=proof_diagonal_congruence(context.Lift,proof_equation(equality));
  t=proof_trans(t,proof_recipe_apply(&law,h.x,e.x,e.y));
  return proof_as_application(t,boolean.And,ctx_lift(h.x),
                             eq_value(ctx_lift(e.x),ctx_lift(e.y)));
}
static Theorem replay_quantified_equality_law(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  BinderPropagation binder={op,op==quantifiers.All?quant_all_context(X,Y):
                                                 quant_exists_context(X,Y)};
  return meet_from_implication(binder_extensionality(binder,a,b));
}
/* lift(M)<=eq(P,Q) gives M<=all(eq(P,Q)), then quantified extensionality.
 * Evaluate only the outer And and rounding at the counterexample: P and Q
 * stay opaque, so the bridge has constant cost irrespective of body size. */
static Theorem replay_close_motive_binder(Replay *replay, Symbol op,Symbol guard,Theorem body) {
  ThmBody h=*get_thm(body),e;
  replay_require(replay, h.out==ctx_lift(guard) && h.f==boolean.And && h.x==h.out &&
          replay_defined_head(replay, h.y,&e) && e.f==equality_axioms.Eq,
          "quantified motive guard");
  Symbol all=quant_all(h.y),w=fol_witness(all,false);
  Theorem lifted=ctx_assign(w,h.x);
  Theorem t=proof_congruence(context.Let,proof_refl(w),proof_equation(body));
  t=proof_trans(proof_symm(lifted),t);
  t=proof_trans(t,ctx_let_congruence(boolean.And,w,h.x,h.y));
  Theorem proposition=proof_trans(logic_proposition(h.y),
                                  proof_symm(ite_round_definition(h.y)));
  Theorem rounded=proof_congruence(context.Let,proof_refl(w),proposition);
  rounded=proof_trans(rounded,ctx_let_congruence(conditional.RoundBool,w,h.y,h.y));
  rounded=proof_trans(rounded,ite_round_definition(ctx_let(w,h.y)));
  rounded=proof_trans(rounded,proof_symm(quant_all_counterexample(h.y)));
  t=proof_trans(t,proof_congruence(boolean.And,lifted,rounded));
  t=proof_as_application(t,boolean.And,guard,all);
  ProofRecipe law={.name="TPTP quantified meet equality.v1",.arity=2,
                  .parameter=op,.derive_for=replay_quantified_equality_law};
  return meet_chain(t,proof_recipe_apply(&law,e.x,e.y,Y));
}
/* Only the changing hole is lifted under a native rewrite. The quantified
 * body is a kernel term, so quantifier congruence itself needs no context
 * propagation, extensionality, or introduction/elimination reasoning. */
static Theorem replay_quantified_motive(Replay *replay, IrNode *n,IrNode *v,Theorem equality,bool native) {
  QuantBlock q=replay_quant_block(replay, n);
  Binding *saved=replay->bindings,*bs=replay_allocate(replay, q.count,sizeof(*bs));
  Symbol *values=replay_allocate(replay, q.count,sizeof(*values));
  replay_selectors(context.Bvar0,values,q.count);
  Symbol guard=native?0:get_thm(equality)->x;
  Theorem inside=native?proof_diagonal_congruence(context.Lift,equality):
                         replay_lift_equality(replay, equality);
  ++replay->context_depth;
  for(size_t i=0;i<q.count;++i) {
    IrNode *b=q.binders[i];
    replay_require(replay, ir_is(b,":",2) && ir_is(b->args[0],"$BOUND",1) &&
            ir_is(b->args[1],"$i",0),"individual rewrite quantifier binder");
    for(size_t j=0;j<i;++j)
      replay_require(replay, bs[j].name!=b->args[0],"duplicate rewrite quantifier binder");
    bs[i]=(Binding){.name=b->args[0],.value=values[i],.object=true,
                    .depth=replay->context_depth,.next=replay->bindings};
    replay_binding_push(replay, bs+i);
  }
  Theorem body=native?replay_native_motive(replay, q.body,v,inside,true,false):
                       replay_motive(replay, q.body,v,inside,true,false);
  --replay->context_depth;replay_binding_restore(replay, saved);
  free(values);free(bs);free(q.binders);
  Symbol op=q.exists?quantifiers.Exists:quantifiers.All;
  return native?proof_diagonal_congruence(op,body):replay_close_motive_binder(replay, op,guard,body);
}
static Theorem replay_motive_uncached(Replay *replay, IrNode *n, IrNode *v, Theorem equality, bool proposition,
                      bool project) {
  Symbol guard = get_thm(equality)->x;
  if (n == v) {
    replay_require(replay, !proposition, "object motive variable used as proposition");
    return equality;
  }
  if (ir_is(n, "$VAR", 1) || ir_is(n, "$inhabited", 1))
    return replay_unchanged(replay, guard, replay_object(replay, n, project));
  if (ir_is(n, "$true", 0) || ir_is(n, "$false", 0))
    return replay_unchanged(replay, guard, replay_formula(replay, n));
  if (ir_is(n, "~", 1)) {
    Theorem t = replay_motive(replay, n->args[0], v, equality, true, false);
    return replay_congruence(boolean.Not, t, t);
  }
  if (ir_is(n, "$=", 3))
    return replay_congruence(equality_axioms.Eq,
                             replay_motive(replay, n->args[1], v, equality, false, true),
                             replay_motive(replay, n->args[2], v, equality, false, true));
  if (ir_is(n,"!",2) || ir_is(n,"?",2))
    return replay_quantified_motive(replay, n,v,equality,false);
  Symbol op=replay_formula_connective(n);
  if (op) {
    Theorem first=replay_motive(replay, n->args[0],v,equality,true,false);
    Theorem second=replay_motive(replay, n->args[1],v,equality,true,false);
    return replay_congruence(op,first,second);
  }
  Decl *d = replay_declaration(replay, n->name, n->n, proposition);
  if (!n->n)
    return replay_unchanged(replay,
        guard, d->abbreviation ? (proposition ? replay_formula(replay, n) : replay_object(replay, n, project))
                               : unary(d->op, replay_model(replay)));
  Theorem t;
  if (d->abbreviation) {
    Symbol *positions = replay_allocate(replay, d->slots, sizeof(*positions));
    Theorem *values = replay_allocate(replay, d->slots, sizeof(*values));
    replay_selectors(X, positions, d->slots);
    for (size_t i = 0; i < d->slots; ++i) {
      values[i] = replay_unchanged(replay, guard, positions[i]);
      for (size_t j = 0; j < d->arity; ++j)
        if (positions[i] == d->layout[j]) {
          values[i] = replay_motive(replay, n->args[j], v, equality, false, false);
          break;
        }
    }
    t = replay_pack_equalities(replay, values, d->slots, guard);
    free(positions);
    free(values);
  } else
    t = replay_motive_tuple(replay, n->args, n->n, v, equality);
  ThmBody parts = *get_thm(theory_node(get_thm(t)->y).definition);
  return meet_chain(t, replay_operator_meet_congruence(replay, d->op, parts.x, parts.y, replay_model(replay)));
}
static Theorem replay_native_motive_tuple(Replay *replay, IrNode **nodes, size_t n, IrNode *v,
                            Theorem equality) {
  if (n == 1)
    return replay_native_motive(replay, *nodes, v, equality, false, false);
  size_t k = (n + 1) / 2;
  return proof_congruence(boolean.Pair, replay_native_motive_tuple(replay, nodes, k, v, equality),
                           replay_native_motive_tuple(replay, nodes + k, n - k, v, equality));
}
static Theorem replay_native_pack_equalities(Theorem *values, size_t n, Symbol guard) {
  if (!n)
    return proof_refl( X);
  if (n == 1)
    return values[0];
  size_t k = (n + 1) / 2;
  return proof_congruence(boolean.Pair, replay_native_pack_equalities(values, k, guard),
                           replay_native_pack_equalities(values + k, n - k, guard));
}
static Theorem replay_native_motive_uncached(Replay *replay, IrNode *n, IrNode *v, Theorem equality, bool proposition,
                      bool project) {
  Symbol guard = replay->C; /* Only passed to the tuple helper. */
  if (n == v) {
    replay_require(replay, !proposition, "object motive variable used as proposition");
    return equality;
  }
  if (ir_is(n, "$VAR", 1) || ir_is(n, "$inhabited", 1))
    return proof_refl( replay_object(replay, n, project));
  if (ir_is(n, "$true", 0) || ir_is(n, "$false", 0))
    return proof_refl( replay_formula(replay, n));
  if (ir_is(n, "~", 1)) {
    Theorem t = replay_native_motive(replay, n->args[0], v, equality, true, false);
    return proof_congruence(boolean.Not, t, t);
  }
  if (ir_is(n, "$=", 3))
    return proof_congruence(equality_axioms.Eq,
                             replay_native_motive(replay, n->args[1], v, equality, false, true),
                             replay_native_motive(replay, n->args[2], v, equality, false, true));
  if (ir_is(n,"!",2) || ir_is(n,"?",2))
    return replay_quantified_motive(replay, n,v,equality,true);
  Symbol op=replay_formula_connective(n);
  if (op) {
    Theorem first=replay_native_motive(replay, n->args[0],v,equality,true,false);
    Theorem second=replay_native_motive(replay, n->args[1],v,equality,true,false);
    return proof_congruence(op,first,second);
  }
  Decl *d = replay_declaration(replay, n->name, n->n, proposition);
  if (!n->n)
    return proof_refl( d->abbreviation ? (proposition ? replay_formula(replay, n) : replay_object(replay, n, project))
                               : unary(d->op, replay_model(replay)));
  Theorem t;
  if (d->abbreviation) {
    Symbol *positions = replay_allocate(replay, d->slots, sizeof(*positions));
    Theorem *values = replay_allocate(replay, d->slots, sizeof(*values));
    replay_selectors(X, positions, d->slots);
    for (size_t i = 0; i < d->slots; ++i) {
      values[i] = proof_refl( positions[i]);
      for (size_t j = 0; j < d->arity; ++j)
        if (positions[i] == d->layout[j]) {
          values[i] = replay_native_motive(replay, n->args[j], v, equality, false, false);
          break;
        }
    }
    t = replay_native_pack_equalities(values, d->slots, guard);
    free(positions);
    free(values);
  } else
    t = replay_native_motive_tuple(replay, n->args, n->n, v, equality);
  return proof_congruence(d->op,t,proof_refl(replay_model(replay)));
}
/* Preserve the weakest known guard: weakening a model-global equality to
 * local hypotheses would hide the common-fallback shortcut. */
static Theorem replay_unit_evidence(Replay *replay, IrNode *n, Symbol guard, unsigned depth) {
  replay_require(replay, depth < replay->proof_depth_limit, "unit equality evidence nesting limit (--proof-depth)");
  if(ir_is(n,"h",1)) return replay_expose_formula(replay, replay_binding(replay, n,false)->proof);
  if(ir_is(n,"app",3) && ir_is(n->args[0],"$sym",0)) {
    IrNode *ts=n->args[1],*ps=n->args[2];
    replay_require(replay, !strcmp(ts->name, "[]") && ts->n == 3 &&
                ir_is(ts->args[0], "$i", 0) && !strcmp(ps->name, "[]") &&
                ps->n == 1,
            "unit equality symmetry signature");
    Symbol a=replay_object(replay, ts->args[1],true),b=replay_object(replay, ts->args[2],true);
    Theorem t =
        replay_change(replay, replay_unit_evidence(replay, ps->args[0], guard, depth + 1), eq_value(a, b));
    return meet_rewrite(t,eq_symmetric_values(a,b));
  }
  return replay_expose_formula(replay, replay_eval(replay, n,guard,depth+1));
}
Theorem replay_rewritten(Replay *replay, IrNode *n, Symbol guard, unsigned depth) {
  /* Both models share native unit rewriting; this never changes model data. */
  IrNode *b = n->args[0];
  replay_require(replay, ir_is(b, ":", 2) && ir_is(b->args[0], "$VAR", 1) &&
              ir_is(b->args[1], "$i", 0),
          "individual rewrite motive binder expected");
  for (Binding *p = replay->bindings; p; p = p->next)
    replay_require(replay, p->name != b->args[0], "rewrite motive captures a variable");
  Theorem e = replay->native_equalities
                  ? replay_unit_evidence(replay, n->args[2], guard, depth + 1)
                  : replay_expose_formula(replay, replay_eval(replay, n->args[2], guard, depth + 1)),
          m = replay_eval(replay, n->args[3], guard, depth + 1);
  ThmBody h;
  replay_require(replay, replay_defined_head(replay, get_thm(e)->y, &h) && h.f == equality_axioms.Eq,
          "rewrite needs equality evidence");
  if (replay->native_equalities) {
    if(!replay->extra_model)replay->extra_model=extra_model_begin(replay->C,replay->model_data?replay->model_data:Y,replay_callback_expand_operator,fol_equal,replay_callback_operator_congruence);
    Theorem exact=extra_model_exact(replay->extra_model,e);
    if(exact) {
      Theorem transport=replay_native_motive(replay, n->args[1],b->args[0],exact,true,false);
      m=replay_change(replay, m,get_thm(transport)->out);
      ++replay->native_rewrites;
      return replay_encode_meet(replay, meet_rewrite(replay_positive_meet(m),transport));
    }
    e=replay_weaken(replay, e,guard);
  }
  Theorem transported = replay_motive(replay, n->args[1], b->args[0], e, true, false);
  ThmBody endpoints = *get_thm(theory_node(get_thm(transported)->y).definition);
  m = replay_change(replay, m, endpoints.x);
  return replay_encode_meet(replay, meet_eq_rewrite(replay_positive_meet(m), transported));
}
