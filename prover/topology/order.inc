/* Ordered-field consequences; no Dedekind or complex representation unfolds. */




static Theorem real_use(const char *name,Symbol a,Symbol b,Theorem premise) {
  Theorem t=real_truth(topology_state,name,a,b);ThmBody d=topology_application(get_thm(t)->f,boolean.Impl);
  return bool_implication_transitive(topology_matched(premise,d.x),proof_as_application(t,boolean.Impl,d.x,d.y));
}
static Theorem zero_normalized(void) {
  Symbol to=require_to_real(topology_state),real=require_real(topology_state),z=boolean.False;
  return topology_chain(topology_opened(to,z,z),ite_diagonal(unary(real,z),z));
}
Theorem topology_transitive(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc) {
  return real_use("real-le-transitive",term(boolean.Pair,a,b),c,bool_implications_conjoin(ab,bc));
}
static Theorem max_second_normalized(Symbol a,Symbol b) {
  Symbol to=require_to_real(topology_state);
  Theorem t=real_eq("real-max-comm",a,unary(to,b));
  t=topology_chain(t,real_max_normalized_first(topology_state,b,a));
  return topology_chain(t,real_eq("real-max-comm",b,a));
}
/* a <= max(a,b), as a global truth. */
static Theorem max_bound_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol max=require_real_max(topology_state),le=require_real_le(topology_state),m=term(max,a,b);
  Theorem t=proof_symm(real_eq("real-max-assoc",term(boolean.Pair,a,a),b));
  t=topology_chain(t,proof_congruence(max,real_eq("real-max-idempotent",a,a),proof_refl(b)));
  t=topology_chain(t,real_max_normalized_first(topology_state,a,b));
  t=topology_chain(t,proof_symm(real_operation_normalized(topology_state,max,a,b)));
  return topology_chain(proof_equation(eq_introduce(t)),proof_symm(topology_opened(le,a,m)));
}
static Theorem max_bound(Symbol a,Symbol b,bool second) {
  const ProofRecipe r={.library=true,.name="topology maximum bound.v1",.arity=3,.equation=true,.derive=max_bound_schema};
  Theorem t=proof_recipe_apply(&r,second?b:a,second?a:b,Y);
  if(second)t=topology_chain(t,proof_congruence(require_real_le(topology_state),proof_refl(b),real_eq("real-max-comm",b,a)));
  return t;
}
/* Under a common guard, a<=c and b<=c give max(a,b)<=c. */
static Theorem max_upper_schema(Symbol a,Symbol b,Symbol c) {
  Symbol max=require_real_max(topology_state),le=require_real_le(topology_state);
  FolFold fold;fol_fold_begin(&fold,max);
  Symbol ac=term(le,a,c),bc=term(le,b,c),g=term(boolean.And,ac,bc);
  Theorem first=logic_rewrite(logic_extract(g,ac),topology_opened(le,a,c));
  Theorem second=logic_rewrite(logic_extract(g,bc),topology_opened(le,b,c));
  Theorem t=topology_exact_under(g,real_eq("real-max-assoc",term(boolean.Pair,a,b),c));
  t=topology_equal_chain(t,fol_object_congruence(second,term(max,ctx_lift(a),context.Bvar0)));
  t=topology_equal_chain(t,topology_exact_under(g,max_second_normalized(a,c)));
  t=topology_equal_chain(t,first);
  t=logic_rewrite_reverse(t,topology_opened(le,term(max,a,b),c));fol_fold_end(&fold);return t;
}
static Theorem max_upper(Symbol a,Symbol b,Symbol c,Theorem ac,Theorem bc) {
  const ProofRecipe r={.library=true,.name="topology maximum upper bound.v1",.arity=3,.derive=max_upper_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);
  return bool_implication_transitive(topology_matched(bool_implications_conjoin(ac,bc),get_thm(law)->x),law);
}
static Theorem sum_order(Symbol a,Symbol b,Symbol c,Symbol d,Theorem ab,Theorem cd) {
  Symbol add=require_real_add(topology_state),le=require_real_le(topology_state);
  Theorem first=real_order_add(topology_state,a,b,c,ab),second=real_order_add(topology_state,c,d,b,cd);
  second=logic_rewrite(second,proof_congruence(le,real_eq("real-add-comm",c,b),real_eq("real-add-comm",d,b)));
  return topology_transitive(term(add,a,c),term(add,b,c),term(add,b,d),first,second);
}
static Theorem abs_bound(Symbol a,bool negative) {
  Symbol abs=require_real_abs(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state);
  Theorem t=max_bound(a,unary(neg,a),negative);
  return topology_chain(t,proof_congruence(le,proof_refl(negative?unary(neg,a):a),proof_symm(topology_opened(abs,a,a))));
}
static Theorem abs_triangle_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol abs=require_real_abs(topology_state),neg=require_real_neg(topology_state),add=require_real_add(topology_state);
  Symbol aa=unary(abs,a),bb=unary(abs,b),sum=term(add,a,b),bound=term(add,aa,bb);
  Theorem upper[2];
  for(unsigned i=0;i<2;++i) {
    upper[i]=sum_order(i?unary(neg,a):a,aa,i?unary(neg,b):b,bb,
      logic_from_truth(boolean.True,abs_bound(a,i)),logic_from_truth(boolean.True,abs_bound(b,i)));
    if(i)upper[i]=logic_rewrite_reverse(upper[i],proof_congruence(require_real_le(topology_state),real_eq("real-neg-add",a,b),proof_refl(bound)));
  }
  Theorem t=max_upper(sum,unary(neg,sum),bound,upper[0],upper[1]);
  return topology_chain(logic_close(t),proof_congruence(require_real_le(topology_state),proof_symm(topology_opened(abs,sum,sum)),proof_refl(bound)));
}
static Theorem abs_triangle(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="topology absolute value triangle.v1",.arity=3,.equation=true,.derive=abs_triangle_schema};
  return proof_recipe_apply(&r,a,b,Y);
}

static Theorem abs_nonnegative_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol le=require_real_le(topology_state),neg=require_real_neg(topology_state),z=boolean.False,aa=unary(require_real_abs(topology_state),a);
  Symbol forward=term(le,z,a),backward=term(le,a,z);
  Theorem cases=logic_from_truth(boolean.True,real_truth(topology_state,"real-le-linear",z,a)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol g=term(boolean.And,boolean.True,i?backward:forward);
    Theorem small=logic_extract(g,i?backward:forward);
    if(i) {
      small=real_order_negated(topology_state,a,z,small);
      small=logic_rewrite(small,proof_congruence(le,real_negative_zero(topology_state),proof_refl(unary(neg,a))));
    }
    branches[i]=topology_transitive(z,i?unary(neg,a):a,aa,small,logic_from_truth(g,abs_bound(a,i)));
  }
  return logic_close(logic_or_cases(cases,branches[0],branches[1]));
}
static Theorem abs_nonnegative(Symbol a) {
  const ProofRecipe r={.library=true,.name="topology absolute value nonnegative.v1",.arity=3,.equation=true,.derive=abs_nonnegative_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem abs_normalized(Symbol a) {
  Symbol abs=require_real_abs(topology_state),max=require_real_max(topology_state),neg=require_real_neg(topology_state),to=require_to_real(topology_state);
  Theorem t=proof_diagonal_congruence(to,topology_opened(abs,a,a));
  t=topology_chain(t,real_operation_normalized(topology_state,max,a,unary(neg,a)));
  return topology_chain(t,proof_symm(topology_opened(abs,a,a)));
}
static Theorem abs_input_normalized(Symbol a) {
  Symbol abs=require_real_abs(topology_state),max=require_real_max(topology_state),neg=require_real_neg(topology_state),to=require_to_real(topology_state),normal=unary(to,a);
  Theorem t=topology_opened(abs,normal,normal);
  t=topology_chain(t,proof_congruence(max,proof_refl(normal),real_neg_input_normalized(topology_state,a)));
  t=topology_chain(t,real_max_normalized_first(topology_state,a,unary(neg,a)));
  return topology_chain(t,proof_symm(topology_opened(abs,a,a)));
}
static Theorem abs_zero_value(void) {
  Symbol abs=require_real_abs(topology_state),max=require_real_max(topology_state),z=boolean.False;
  Theorem t=topology_chain(topology_opened(abs,z,z),proof_congruence(max,proof_refl(z),real_negative_zero(topology_state)));
  return topology_chain(topology_chain(t,real_eq("real-max-idempotent",z,z)),zero_normalized());
}
/* abs(a)=0 -> toReal(a)=0, with the caller's guard. */
static Theorem abs_zero_eliminate(Symbol a,Theorem zero) {
  Symbol le=require_real_le(topology_state),neg=require_real_neg(topology_state),z=boolean.False,g=get_thm(zero)->x;
  Theorem upper=logic_eq_rewrite(logic_from_truth(g,abs_bound(a,false)),topology_guarded_argument(le,zero,a,true));
  Theorem lower=logic_eq_rewrite(logic_from_truth(g,abs_bound(a,true)),topology_guarded_argument(le,zero,unary(neg,a),true));
  lower=real_order_negated(topology_state,unary(neg,a),z,lower);
  lower=logic_rewrite(lower,proof_congruence(le,real_negative_zero(topology_state),real_negation_twice(topology_state,a)));
  /* Normalize the upper side too; le ignores normalization. */
  Symbol to=require_to_real(topology_state);
  Theorem normalized=topology_chain(topology_opened(le,unary(to,a),z),proof_congruence(equality_axioms.Eq,real_max_normalized_first(topology_state,a,z),proof_refl(unary(to,z))));
  normalized=topology_chain(normalized,proof_symm(topology_opened(le,a,z)));
  upper=logic_rewrite_reverse(upper,normalized);
  Theorem both=bool_implications_conjoin(upper,lower);
  Theorem eq=logic_rewrite(both,real_eq("real-le-antisymmetric",unary(to,a),z));
  return topology_equal_chain(topology_equal_chain(topology_exact_under(g,proof_symm(real_eq("real-normalize-idempotent",a,a))),eq),topology_exact_under(g,zero_normalized()));
}
static Theorem sum_cancel(Symbol a,Symbol b) {
  Symbol add=require_real_add(topology_state),neg=require_real_neg(topology_state);
  Theorem t=real_eq("real-add-assoc",term(boolean.Pair,a,b),unary(neg,b));
  t=topology_chain(t,proof_congruence(add,proof_refl(a),real_eq("real-add-inverse",b,b)));
  return topology_chain(t,real_eq("real-add-zero",a,a));
}
static Theorem strict_add_schema(Symbol a,Symbol b,Symbol c) {
  Symbol add=require_real_add(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state);
  Symbol ac=term(add,a,c),bc=term(add,b,c),reverse=term(le,bc,ac);
  Theorem t=real_order_add(topology_state,bc,ac,unary(neg,c),logic_assume(reverse));
  t=logic_rewrite(t,proof_congruence(le,sum_cancel(b,c),sum_cancel(a,c)));
  t=logic_rewrite(t,real_comparison_inputs_normalized(topology_state,le,b,a));
  t=topology_chain(proof_equation(t),bool_implies_contrapositive(reverse,term(le,b,a)));
  t=topology_chain(t,proof_congruence(boolean.Impl,proof_symm(topology_opened(lt,a,b)),proof_symm(topology_opened(lt,ac,bc))));
  return proof_as_application(t,boolean.Impl,term(lt,a,b),term(lt,ac,bc));
}
static Theorem strict_add(Symbol a,Symbol b,Symbol c,Theorem order) {
  const ProofRecipe r={.library=true,.name="topology strict translation.v1",.arity=3,.derive=strict_add_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);
  return bool_implication_transitive(topology_matched(order,get_thm(law)->x),law);
}
Theorem topology_strict_add(Symbol a,Symbol b,Symbol c,Theorem order) {
  return strict_add(a,b,c,order);
}
static Theorem weak_strict_schema(Symbol a,Symbol b,Symbol c) {
  Symbol le=require_real_le(topology_state),lt=require_real_less(topology_state);
  Symbol ab=term(le,a,b),bc=term(lt,b,c),ca=term(le,c,a),g=term(boolean.And,ab,bc),h=term(boolean.And,g,ca);
  Theorem cb=topology_transitive(c,a,b,logic_extract(h,ca),logic_extract(h,ab));
  Theorem denied=logic_rewrite(logic_extract(h,bc),topology_opened(lt,b,c));
  Theorem contradiction=logic_contradiction(cb,denied,boolean.False);
  Theorem t=logic_curry(contradiction);
  Theorem negation=topology_chain(proof_expand(boolean.Impl,ca,boolean.False),bool_or_false(unary(boolean.Not,ca)));
  return logic_rewrite(t,topology_chain(negation,proof_symm(topology_opened(lt,a,c))));
}
Theorem topology_weak_strict(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc) {
  const ProofRecipe r={.library=true,.name="topology weak strict transitivity.v1",.arity=3,.derive=weak_strict_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);
  return bool_implication_transitive(topology_matched(bool_implications_conjoin(ab,bc),get_thm(law)->x),law);
}
static Theorem comparison_second_normalized(Symbol op,Symbol a,Symbol b) {
  Symbol le=require_real_le(topology_state),to=require_to_real(topology_state);
  Theorem t;
  if(op==le) {
    t=topology_chain(topology_opened(le,a,unary(to,b)),proof_congruence(equality_axioms.Eq,max_second_normalized(a,b),real_eq("real-normalize-idempotent",b,b)));
    return topology_chain(t,proof_symm(topology_opened(le,a,b)));
  }
  t=topology_chain(topology_opened(le,unary(to,b),a),proof_congruence(equality_axioms.Eq,real_max_normalized_first(topology_state,b,a),proof_refl(unary(to,a))));
  t=topology_chain(t,proof_symm(topology_opened(le,b,a)));
  return topology_chain(topology_chain(topology_opened(op,a,unary(to,b)),proof_diagonal_congruence(boolean.Not,t)),proof_symm(topology_opened(op,a,b)));
}
static Theorem strict_weak_schema(Symbol a,Symbol b,Symbol c) {
  Symbol le=require_real_le(topology_state),lt=require_real_less(topology_state);
  Symbol ab=term(lt,a,b),bc=term(le,b,c),ca=term(le,c,a),g=term(boolean.And,ab,bc),h=term(boolean.And,g,ca);
  Theorem ba=topology_transitive(b,c,a,logic_extract(h,bc),logic_extract(h,ca));
  Theorem denied=logic_rewrite(logic_extract(h,ab),topology_opened(lt,a,b));
  Theorem t=logic_curry(logic_contradiction(ba,denied,boolean.False));
  Theorem negation=topology_chain(proof_expand(boolean.Impl,ca,boolean.False),bool_or_false(unary(boolean.Not,ca)));
  return logic_rewrite(t,topology_chain(negation,proof_symm(topology_opened(lt,a,c))));
}
Theorem topology_strict_weak(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc) {
  const ProofRecipe r={.library=true,.name="topology strict weak transitivity.v1",.arity=3,.derive=strict_weak_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);
  return bool_implication_transitive(topology_matched(bool_implications_conjoin(ab,bc),get_thm(law)->x),law);
}
static Theorem min_bound(Symbol a,Symbol b,bool second) {
  Symbol neg=require_real_neg(topology_state),min=require_real_min(topology_state),max=require_real_max(topology_state),le=require_real_le(topology_state);
  Symbol na=unary(neg,a),nb=unary(neg,b),m=term(max,na,nb);
  Theorem t=real_order_negated(topology_state,second?nb:na,m,logic_from_truth(boolean.True,max_bound(na,nb,second)));
  Theorem ends=proof_congruence(le,proof_symm(topology_opened(min,a,b)),real_negation_twice(topology_state,second?b:a));
  ends=topology_chain(ends,comparison_second_normalized(le,term(min,a,b),second?b:a));
  return logic_close(logic_rewrite(t,ends));
}
static Theorem min_lower_strict(Symbol lower,Symbol a,Symbol b,Theorem pa,Theorem pb) {
  Symbol le=require_real_le(topology_state),lt=require_real_less(topology_state),min=require_real_min(topology_state),z=lower,g=get_thm(pa)->x;
  Theorem cases=logic_from_truth(g,real_truth(topology_state,"real-le-linear",a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol small=i?b:a,large=i?a:b,order=term(le,small,large),h=term(boolean.And,g,order);
    Theorem selected=logic_rewrite(logic_extract(h,order),real_eq("real-le-min",small,large));
    if(i)selected=topology_equal_chain(topology_exact_under(h,real_eq("real-min-comm",a,b)),selected);
    Theorem positive=logic_weaken(h,i?pb:pa);
    positive=logic_rewrite_reverse(positive,comparison_second_normalized(lt,z,small));
    branches[i]=logic_eq_rewrite(positive,topology_guarded_argument(lt,logic_eq_symmetry(selected),z,true));
  }
  (void)min;return logic_or_cases(cases,branches[0],branches[1]);
}

static Theorem min_positive(Symbol a,Symbol b,Theorem pa,Theorem pb) {
  return min_lower_strict(boolean.False,a,b,pa,pb);
}

Theorem le_reflexive(Symbol x) {
  return topology_chain(real_truth(topology_state,"real-le-linear",x,x),bool_or_idempotent(term(require_real_le(topology_state),x,x)));
}

static Theorem le_first_normalized(Symbol x,Symbol y) {
  Symbol le=require_real_le(topology_state),to=require_to_real(topology_state);
  Theorem t=topology_opened(le,unary(to,x),y);
  t=topology_chain(t,proof_congruence(equality_axioms.Eq,real_max_normalized_first(topology_state,x,y),proof_refl(unary(to,y))));
  return topology_chain(t,proof_symm(topology_opened(le,x,y)));
}

static Theorem lt_first_normalized(Symbol a,Symbol b) {
  Symbol lt=require_real_less(topology_state),le=require_real_le(topology_state),to=require_to_real(topology_state);
  Theorem t=topology_opened(lt,unary(to,a),b);
  t=topology_chain(t,proof_diagonal_congruence(boolean.Not,comparison_second_normalized(le,b,a)));
  return topology_chain(t,proof_symm(topology_opened(lt,a,b)));
}
/* A strict upper bound of a maximum is precisely a bound of both inputs. */
static Theorem maximum_strict_upper_schema(Symbol a,Symbol b,Symbol r) {
  Symbol max=require_real_max(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),m=term(max,a,b),g=term(lt,m,r),h=term(boolean.And,term(lt,a,r),term(lt,b,r));
  Theorem forward=bool_implications_conjoin(topology_weak_strict(a,m,r,logic_from_truth(g,max_bound(a,b,false)),logic_assume(g)),topology_weak_strict(b,m,r,logic_from_truth(g,max_bound(a,b,true)),logic_assume(g)));
  Theorem cases=logic_from_truth(h,real_truth(topology_state,"real-le-linear",a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol small=i?b:a,large=i?a:b,order=term(le,small,large),k=term(boolean.And,h,order);
    Theorem selected=logic_rewrite(logic_extract(k,order),topology_opened(le,small,large));
    if(i)selected=topology_equal_chain(topology_exact_under(k,real_eq("real-max-comm",a,b)),selected);
    Theorem bound=logic_rewrite_reverse(logic_extract(k,term(lt,large,r)),lt_first_normalized(large,r));
    branches[i]=logic_eq_rewrite(bound,topology_guarded_argument(lt,logic_eq_symmetry(selected),r,false));
  }
  return bool_implies_antisymm(forward,logic_or_cases(cases,branches[0],branches[1]));
}
static Theorem maximum_strict_upper(Symbol a,Symbol b,Symbol r) {
  const ProofRecipe recipe={.library=true,.name="topology maximum strict upper bound.v1",.arity=3,.equation=true,.derive=maximum_strict_upper_schema};
  return proof_recipe_apply(&recipe,a,b,r);
}
static Theorem absolute_strict_upper(void) {
  const char *deps[]={"real-le-linear","real-le-transitive","real-max-comm"};
  for(unsigned i=0;i<3;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  Symbol abs=require_real_abs(topology_state),lt=require_real_less(topology_state),neg=require_real_neg(topology_state);
  Symbol ops[]={require_real_max(topology_state),require_to_real(topology_state),lt,require_real_le(topology_state),neg,abs};FolFold folds[6];
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem result=topology_chain(proof_congruence(lt,topology_opened(abs,X,X),proof_refl(Y)),maximum_strict_upper(X,unary(neg,X),Y));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return eq_introduce(result);
}

static Theorem min_lower_schema(Symbol a,Symbol b,Symbol c) {
  Symbol neg=require_real_neg(topology_state),min=require_real_min(topology_state),max=require_real_max(topology_state),le=require_real_le(topology_state),na=unary(neg,a),nb=unary(neg,b),nc=unary(neg,c),m=term(max,na,nb);
  Symbol g=term(boolean.And,term(le,c,a),term(le,c,b));Theorem given=logic_assume(g);
  Theorem upper=max_upper(na,nb,nc,real_order_negated(topology_state,c,a,logic_and_left(given)),real_order_negated(topology_state,c,b,logic_and_right(given)));
  Theorem result=real_order_negated(topology_state,m,nc,upper);
  Theorem shape=proof_congruence(le,real_negation_twice(topology_state,c),proof_symm(topology_opened(min,a,b)));
  shape=topology_chain(shape,le_first_normalized(c,term(min,a,b)));
  return logic_rewrite(result,shape);
}
static Theorem min_lower(Symbol a,Symbol b,Symbol c,Theorem ca,Theorem cb) {
  const ProofRecipe r={.library=true,.name="topology minimum lower bound.v1",.arity=3,.derive=min_lower_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);
  return bool_implication_transitive(topology_matched(bool_implications_conjoin(ca,cb),get_thm(law)->x),law);
}

Theorem topology_strict_first_normalized(Symbol a,Symbol b) { return lt_first_normalized(a,b); }

Theorem topology_absolute_upper(Symbol a,Symbol bound,Theorem upper,Theorem negativeUpper) {
  Symbol neg=require_real_neg(topology_state),abs=require_real_abs(topology_state),le=require_real_le(topology_state);
  Theorem t=max_upper(a,unary(neg,a),bound,upper,negativeUpper);
  return fol_rewrite_reverse(t,proof_congruence(le,topology_opened(abs,a,a),proof_refl(bound)));
}

Theorem topology_maximum_upper(Symbol a,Symbol b,Symbol c,Theorem ac,Theorem bc){return max_upper(a,b,c,ac,bc);}

Theorem topology_maximum_bound(Symbol a,Symbol b,bool second) {return max_bound(a,b,second);}

Theorem topology_absolute_bound(Symbol a,bool negative) {return abs_bound(a,negative);}

Theorem topology_zero_normalized(void){return zero_normalized();}

Theorem topology_minimum_bound(Symbol a,Symbol b,bool second){return min_bound(a,b,second);}
Theorem topology_minimum_positive(Symbol a,Symbol b,Theorem pa,Theorem pb){return min_positive(a,b,pa,pb);}
