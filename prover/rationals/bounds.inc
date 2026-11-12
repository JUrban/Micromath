/* Order bounds that keep the rational representation opaque. */
static Theorem positive_part_upper_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol min=require_rational_min(state),pos=require_rational_pos(state),le=require_rational_le(state);
  Theorem t=proof_symm(proof_congruence(min,proof_refl(a),rational_maximum_zero(state,a)));
  t=rational_chain(t,rational_exact("rat-min-absorption",a,boolean.False));
  return rational_chain(proof_equation(eq_introduce(t)),proof_symm(opened(le,a,un(pos,a))));
}
static Theorem positive_part_nonnegative(Symbol a) {
  Symbol le=require_rational_le(state),pos=require_rational_pos(state),zero=boolean.False;
  Theorem t=opened(le,zero,un(pos,a));
  t=rational_chain(t,proof_congruence(equality_axioms.Eq,rational_exact("rat-pos-nonnegative",a,a),rational_constant_totalized(zero)));
  return rational_chain(proof_equation(eq_reflexive(zero)),proof_symm(t));
}
static Theorem nonnegative_part_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol min=require_rational_min(state),pos=require_rational_pos(state),le=require_rational_le(state),to=require_to_rat(state),sub=require_rational_sub(state),add=require_rational_add(state);
  Symbol zero=boolean.False,p=un(pos,a),ta=un(to,a),g=term(le,zero,a);
  Theorem selected=rational_order_rewrite(logic_assume(g),opened(le,zero,a));
  selected=rational_guarded_chain(guarded_exact(g,rational_exact("rat-min-comm",a,zero)),selected);
  selected=rational_guarded_chain(selected,guarded_exact(g,rational_constant_totalized(zero)));
  Theorem difference=proof_congruence(sub,proof_refl(ta),rational_constant_totalized(zero));
  difference=rational_chain(difference,rational_sub_zero(ta));
  difference=rational_chain(difference,rational_exact("to-rat-idempotent",a,a));
  Theorem part=proof_diagonal_congruence(pos,difference);
  part=rational_chain(part,proof_symm(rational_exact("rat-pos-normalize",a,a)));
  Theorem expanded=rational_chain(opened(min,a,zero),proof_congruence(sub,proof_refl(ta),part));
  selected=rational_guarded_chain(guarded_exact(g,proof_symm(expanded)),selected);
  selected=folded_binary_argument(add,selected,p,false);
  Theorem left=rational_chain(rational_exact("rat-sub-add",ta,p),rational_exact("to-rat-idempotent",a,a));
  Theorem right=rational_chain(rational_exact("rat-add-comm",zero,p),rational_exact("rat-add-zero",p,p));
  right=rational_chain(right,rational_closed_identity("rat-pos-closed",pos,a,a));
  selected=rational_guarded_chain(guarded_exact(g,proof_symm(left)),selected);
  return logic_eq_symmetry(rational_guarded_chain(selected,guarded_exact(g,right)));
}
static Theorem scale_nonnegative_schema(Symbol a,Symbol b,Symbol c) {
  Symbol le=require_rational_le(state),mul=require_rational_mul(state),g=and(term(le,a,b),term(le,boolean.False,c));
  const ProofRecipe r={.library=true,.name="rational nonnegative positive part.v1",.arity=1,.derive=nonnegative_part_schema};
  Theorem identity=use(proof_recipe_apply(&r,c,Y,Y),logic_and_right(logic_assume(g)));
  Theorem scaled=use(rational_template_rule("rat-le-scale",term(boolean.Pair,a,b),c),logic_and_left(logic_assume(g)));
  Theorem lhs=folded_binary_argument(mul,identity,a,true),rhs=folded_binary_argument(mul,identity,b,true);
  lhs=rational_guarded_chain(lhs,guarded_exact(g,rational_order_totalized_second(mul,a,c,"rat-mul-comm")));
  rhs=rational_guarded_chain(rhs,guarded_exact(g,rational_order_totalized_second(mul,b,c,"rat-mul-comm")));
  Theorem change=rational_binary_congruence(le,lhs,rhs);
  return logic_eq_rewrite(matched(scaled,app(get_thm(change)->y,equality_axioms.Eq).x),change);
}
static Theorem product_upper_schema(Symbol bounds,Symbol u,Symbol v) {
  Symbol a=un(boolean.P0,bounds),b=un(boolean.P1,bounds),le=require_rational_le(state),mul=require_rational_mul(state),pos=require_rational_pos(state);
  Symbol pa=un(pos,a),pb=un(pos,b),g=and(and(term(le,u,a),term(le,v,b)),term(le,boolean.False,v));
  Theorem ua=rational_le_chain(u,a,pa,logic_extract(g,term(le,u,a)),logic_from_truth(g,proof_equation(rational_positive_part_upper(state,a))));
  Theorem vb=rational_le_chain(v,b,pb,logic_extract(g,term(le,v,b)),logic_from_truth(g,proof_equation(rational_positive_part_upper(state,b))));
  Theorem first=rational_scale_nonnegative(state,u,pa,v,ua,logic_extract(g,term(le,boolean.False,v)));
  Theorem second=use(rational_template_rule("rat-le-scale",term(boolean.Pair,v,pb),a),vb);
  second=rational_order_rewrite(second,proof_congruence(le,rational_exact("rat-mul-comm",v,pa),rational_exact("rat-mul-comm",pb,pa)));
  return rational_le_chain(term(mul,u,v),term(mul,pa,v),term(mul,pa,pb),first,second);
}
static Theorem positive_product_nonnegative_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol le=require_rational_le(state),pos=require_rational_pos(state),pb=un(pos,b),pa=un(pos,a);
  Theorem t=use(rational_template_rule("rat-le-scale",term(boolean.Pair,boolean.False,pb),a),logic_from_truth(boolean.True,positive_part_nonnegative(b)));
  Theorem zero=rational_chain(rational_exact("rat-mul-comm",boolean.False,pa),rational_exact("rat-mul-zero",pa,pa));
  t=rational_order_rewrite(t,proof_congruence(le,zero,rational_exact("rat-mul-comm",pb,pa)));
  return logic_close(t);
}

/* Positive values are nonzero after totalization. Keep this independent of
 * fraction coordinates so ordered-field clients never reopen their codes. */
static Theorem positive_nonzero_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol less=require_rational_less(state),to=require_to_rat(state),zero=boolean.False;
  Symbol g=term(less,zero,a),e=eq_value(un(to,a),zero),h=and(g,e);
  Theorem expand=proof_symm(rational_comparison_normalized(state,less,zero,a));
  expand=rational_chain(expand,proof_congruence(less,rational_constant_totalized(zero),proof_refl(un(to,a))));
  Theorem positive=rational_order_rewrite(logic_extract(h,g),expand);
  Theorem change=folded_binary_argument(less,logic_extract(h,e),zero,true);
  positive=logic_eq_rewrite(matched(positive,app(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem denied=logic_from_truth(h,rational_truth(state,"rat-less-irreflexive",zero,zero));
  return rational_deny(logic_contradiction(matched(positive,term(less,zero,zero)),matched(denied,un(boolean.Not,term(less,zero,zero))),boolean.False));
}
static Theorem positive_nonzero(Symbol a,Theorem positive) {
  const ProofRecipe r={.library=true,.name="rational positive nonzero.v1",.arity=1,.derive=positive_nonzero_schema};
  return use(proof_recipe_apply(&r,a,Y,Y),positive);
}
static Theorem rational_inverse_positive(void) {
  Symbol a=X,zero=boolean.False,one=boolean.True,inv=require_rational_inv(state),less=require_rational_less(state),le=require_rational_le(state),mul=require_rational_mul(state),pos=require_rational_pos(state);
  Symbol ia=un(inv,a),g=term(less,zero,a),opposite=term(le,ia,zero),h=and(g,opposite);
  Theorem positive=logic_extract(h,g),nonnegative=use(rational_template_rule("rat-less-le",zero,a),positive);
  const ProofRecipe r={.library=true,.name="rational nonnegative positive part.v1",.arity=1,.derive=nonnegative_part_schema};
  Theorem fixed=use(proof_recipe_apply(&r,a,Y,Y),nonnegative);
  Theorem product=use(rational_template_rule("rat-mul-inv",a,a),positive_nonzero(a,positive));
  product=rational_guarded_chain(guarded_exact(h,rational_exact("rat-mul-comm",ia,a)),product);
  Theorem scaled=use(rational_template_rule("rat-le-scale",term(boolean.Pair,ia,zero),a),logic_extract(h,opposite));
  Theorem left=folded_binary_argument(mul,fixed,ia,true);
  left=rational_guarded_chain(left,guarded_exact(h,rational_order_totalized_second(mul,ia,a,"rat-mul-comm")));
  left=rational_guarded_chain(left,product);
  Theorem right=rational_chain(rational_exact("rat-mul-comm",zero,un(pos,a)),rational_exact("rat-mul-zero",un(pos,a),un(pos,a)));
  Theorem change=rational_binary_congruence(le,left,guarded_exact(h,right));
  scaled=logic_eq_rewrite(matched(scaled,app(get_thm(change)->y,equality_axioms.Eq).x),change);
  RationalCalculator *calculator=rational_calculator_begin(state);
  Theorem impossible=logic_from_truth(h,rational_natural_not_le_zero(calculator,one));
  Theorem result=rational_deny(logic_contradiction(matched(scaled,term(le,one,zero)),matched(impossible,un(boolean.Not,term(le,one,zero))),boolean.False));
  result=rational_order_rewrite(result,proof_symm(opened(less,zero,ia)));
  rational_calculator_end(calculator);return proof_equation(result);
}
static Theorem rational_inverse_antitone(void) {
  Symbol a=X,b=Y,zero=boolean.False,inv=require_rational_inv(state),less=require_rational_less(state),le=require_rational_le(state),mul=require_rational_mul(state);
  Symbol ia=un(inv,a),ib=un(inv,b),g=and(and(term(less,zero,a),term(less,zero,b)),term(le,a,b));
  Theorem pa=logic_extract(g,term(less,zero,a)),pb=logic_extract(g,term(less,zero,b));
  Theorem pia=use(rational_template_rule("rat-inv-positive",a,a),pa),pib=use(rational_template_rule("rat-inv-positive",b,b),pb);
  Theorem na=use(rational_template_rule("rat-less-le",zero,ia),pia),nb=use(rational_template_rule("rat-less-le",zero,ib),pib);
  Theorem order=rational_scale_nonnegative(state,a,b,ia,logic_extract(g,term(le,a,b)),na);
  order=rational_scale_nonnegative(state,term(mul,a,ia),term(mul,b,ia),ib,order,nb);
  Theorem ua=use(rational_template_rule("rat-mul-inv",a,a),positive_nonzero(a,pa));
  Theorem ub=use(rational_template_rule("rat-mul-inv",b,b),positive_nonzero(b,pb));
  Theorem left=folded_binary_argument(mul,ua,ib,false);
  Theorem finish=rational_chain(rational_exact("rat-mul-comm",boolean.True,ib),rational_exact("rat-mul-one",ib,ib));
  finish=rational_chain(finish,rational_closed_identity("rat-inv-closed",inv,b,b));
  left=rational_guarded_chain(left,guarded_exact(g,finish));
  /* (b*ia)*ib = ia*(b*ib), sharing the same product-one facts. */
  Theorem shuffle=proof_congruence(mul,rational_exact("rat-mul-comm",b,ia),proof_refl(ib));
  shuffle=rational_chain(shuffle,rational_exact("rat-mul-assoc",term(boolean.Pair,ia,b),ib));
  Theorem right=rational_guarded_chain(guarded_exact(g,shuffle),folded_binary_argument(mul,ub,ia,true));
  finish=rational_chain(rational_exact("rat-mul-one",ia,ia),rational_closed_identity("rat-inv-closed",inv,a,a));
  right=rational_guarded_chain(right,guarded_exact(g,finish));
  Theorem change=rational_binary_congruence(le,left,right);
  return proof_equation(logic_eq_rewrite(matched(order,app(get_thm(change)->y,equality_axioms.Eq).x),change));
}

static Theorem scale_positive_schema(Symbol a,Symbol b,Symbol c) {
  Symbol less=require_rational_less(state),mul=require_rational_mul(state),zero=boolean.False;
  Symbol g=and(term(less,a,b),term(less,zero,c));Theorem positive=logic_and_right(logic_assume(g));
  Theorem weak=use(rational_template_rule("rat-less-le",zero,c),positive);
  const ProofRecipe r={.library=true,.name="rational nonnegative positive part.v1",.arity=1,.derive=nonnegative_part_schema};
  Theorem fixed=use(proof_recipe_apply(&r,c,Y,Y),weak);
  Theorem nonzero=positive_nonzero(c,positive);
  Theorem change=logic_eq_argument(equality_axioms.Eq,fixed,zero,false);
  change=logic_eq_congruence(boolean.Not,change,change);
  change=logic_eq_symmetry(change);
  nonzero=logic_eq_rewrite(matched(nonzero,app(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem scaled=use(rational_template_rule("rat-less-scale",term(boolean.Pair,a,b),c),bool_implications_conjoin(logic_and_left(logic_assume(g)),nonzero));
  Theorem lhs=folded_binary_argument(mul,fixed,a,true),rhs=folded_binary_argument(mul,fixed,b,true);
  lhs=rational_guarded_chain(lhs,guarded_exact(g,rational_order_totalized_second(mul,a,c,"rat-mul-comm")));
  rhs=rational_guarded_chain(rhs,guarded_exact(g,rational_order_totalized_second(mul,b,c,"rat-mul-comm")));
  change=rational_binary_congruence(less,lhs,rhs);
  return logic_eq_rewrite(matched(scaled,app(get_thm(change)->y,equality_axioms.Eq).x),change);
}
static Theorem scale_positive(Symbol a,Symbol b,Symbol c,Theorem order,Theorem positive) {
  Symbol ops[]={require_rational_less(state),require_rational_mul(state),require_rational_pos(state),require_to_rat(state)};
  for(unsigned i=0;i<4;++i)proof_recipes_add_constructor(ops[i]);
  const ProofRecipe r={.library=true,.name="rational positive scaling.v1",.arity=3,.derive=scale_positive_schema};
  return use(proof_recipe_apply(&r,a,b,c),bool_implications_conjoin(order,positive));
}
static Theorem positive_part_below_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol pos=require_rational_pos(state),less=require_rational_less(state),zero=boolean.False;
  Symbol g=and(term(less,zero,b),term(less,a,b)),pa=un(pos,a),goal=term(less,pa,b);
  Theorem cases=logic_from_truth(g,rational_truth(state,"rat-max-cases",a,zero));
  ThmBody choices=app(get_thm(cases)->y,boolean.Or);Symbol atoms[]={choices.x,choices.y};Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=and(g,atoms[i]);Theorem same=rational_guarded_chain(guarded_exact(h,proof_symm(rational_maximum_zero(state,a))),logic_extract(h,atoms[i]));
    Theorem comparison;
    if(!i)comparison=rational_order_rewrite(logic_extract(h,term(less,a,b)),proof_symm(rational_comparison_normalize_first(state,less,a,b)));
    else {
      same=rational_guarded_chain(same,guarded_exact(h,rational_constant_totalized(zero)));
      comparison=logic_extract(h,term(less,zero,b));
    }
    Theorem change=folded_binary_argument(less,same,b,false);
    branches[i]=matched(logic_eq_rewrite(matched(comparison,app(get_thm(change)->y,equality_axioms.Eq).y),logic_eq_symmetry(change)),goal);
  }
  return logic_or_cases(cases,branches[0],branches[1]);
}
/* One factor at a time: positive u<a with z<u*b. The same recipe is
 * applied with the factors reversed to obtain the second smaller factor. */
static Symbol product_lower_point(Symbol a,Symbol b,Symbol z) {
  Symbol quotient=term(require_rational_mul(state),z,un(require_rational_inv(state),b));
  return term(require_rational_midpoint(state),un(require_rational_pos(state),quotient),a);
}
static Theorem product_lower_schema(Symbol a,Symbol b,Symbol z) {
  Symbol mul=require_rational_mul(state),inv=require_rational_inv(state),less=require_rational_less(state),pos=require_rational_pos(state),zero=boolean.False;
  Symbol g=and(and(term(less,zero,a),term(less,zero,b)),term(less,z,term(mul,a,b)));
  Theorem pa=logic_extract(g,term(less,zero,a)),pb=logic_extract(g,term(less,zero,b));
  Symbol ib=un(inv,b),quotient=term(mul,z,ib),lower=un(pos,quotient),u=product_lower_point(a,b,z);
  Theorem positive_inv=use(rational_template_rule("rat-inv-positive",b,b),pb);
  Theorem divided=scale_positive(z,term(mul,a,b),ib,logic_extract(g,term(less,z,term(mul,a,b))),positive_inv);
  Theorem unit=use(rational_template_rule("rat-mul-inv",b,b),positive_nonzero(b,pb));
  Theorem cancelled=rational_guarded_chain(guarded_exact(g,rational_exact("rat-mul-assoc",term(boolean.Pair,a,b),ib)),folded_binary_argument(mul,unit,a,true));
  cancelled=rational_guarded_chain(cancelled,guarded_exact(g,rational_exact("rat-mul-one",a,a)));
  Theorem change=folded_binary_argument(less,cancelled,quotient,true);
  divided=logic_eq_rewrite(matched(divided,app(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem denormalize=proof_symm(rational_comparison_normalize_first(state,less,quotient,un(require_to_rat(state),a)));
  denormalize=rational_chain(denormalize,rational_comparison_normalized(state,less,quotient,a));
  divided=rational_order_rewrite(divided,denormalize);
  const ProofRecipe bound={.library=true,.name="rational positive part strict upper bound.v1",.arity=2,.derive=positive_part_below_schema};
  Theorem low=use(proof_recipe_apply(&bound,quotient,a,Y),bool_implications_conjoin(pa,divided));
  Theorem between=use(rational_template_rule("rat-midpoint-between",lower,a),low);
  Theorem positive_u=use(rational_template_rule("rat-le-less-transitive",term(boolean.Pair,zero,lower),u),bool_implications_conjoin(logic_from_truth(g,positive_part_nonnegative(quotient)),logic_and_left(between)));
  Theorem quotient_u=use(rational_template_rule("rat-le-less-transitive",term(boolean.Pair,quotient,lower),u),bool_implications_conjoin(logic_from_truth(g,proof_equation(rational_positive_part_upper(state,quotient))),logic_and_left(between)));
  Theorem below=scale_positive(quotient,u,b,quotient_u,pb);
  Theorem shuffle=rational_exact("rat-mul-assoc",term(boolean.Pair,z,ib),b);
  shuffle=rational_chain(shuffle,proof_congruence(mul,proof_refl(z),rational_exact("rat-mul-comm",ib,b)));
  Theorem left=rational_guarded_chain(guarded_exact(g,shuffle),folded_binary_argument(mul,unit,z,true));
  left=rational_guarded_chain(left,guarded_exact(g,rational_exact("rat-mul-one",z,z)));
  change=folded_binary_argument(less,left,term(mul,u,b),false);
  below=logic_eq_rewrite(matched(below,app(get_thm(change)->y,equality_axioms.Eq).x),change);
  below=rational_order_rewrite(below,rational_comparison_normalize_first(state,less,z,term(mul,u,b)));
  return bool_implications_conjoin(positive_u,bool_implications_conjoin(logic_and_right(between),below));
}
static Theorem rational_product_dense(void) {
  Symbol constructors[]={require_rational_midpoint(state),require_rational_pos(state),require_rational_mul(state),require_rational_inv(state),require_rational(state),require_rational_less(state),require_rational_add(state)};
  for(unsigned i=0;i<7;++i)proof_recipes_add_constructor(constructors[i]);
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),z=Y,less=require_rational_less(state),mul=require_rational_mul(state),zero=boolean.False;
  Symbol g=and(and(term(less,zero,a),term(less,zero,b)),term(less,z,term(mul,a,b)));
  const ProofRecipe r={.library=true,.name="rational smaller product factor.v1",.arity=3,.derive=product_lower_schema};
  Theorem first=use(proof_recipe_apply(&r,a,b,z),logic_assume(g));
  Symbol u=product_lower_point(a,b,z),v=product_lower_point(b,u,z);
  Theorem swapped=rational_order_rewrite(logic_and_right(logic_and_right(first)),proof_congruence(less,proof_refl(z),rational_exact("rat-mul-comm",u,b)));
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(logic_extract(g,term(less,zero,b)),logic_and_left(first)),swapped);
  Theorem second=use(proof_recipe_apply(&r,b,u,z),premise);
  Theorem below=rational_order_rewrite(logic_and_right(logic_and_right(second)),proof_congruence(less,proof_refl(z),rational_exact("rat-mul-comm",v,u)));
  Symbol mid=require_rational_midpoint(state);ThmBody ud=app(u,mid),vd=app(v,mid);
  Theorem typed=bool_implications_conjoin(logic_from_truth(g,rational_template_fact("rat-midpoint-closed",ud.x,ud.y)),logic_from_truth(g,rational_template_fact("rat-midpoint-closed",vd.x,vd.y)));
  Theorem first_bounds=bool_implications_conjoin(logic_and_left(first),logic_and_left(logic_and_right(first)));
  Theorem second_bounds=bool_implications_conjoin(logic_and_left(second),logic_and_left(logic_and_right(second)));
  Theorem facts=bool_implications_conjoin(typed,bool_implications_conjoin(first_bounds,bool_implications_conjoin(second_bounds,below)));
  Symbol challenge=definition_require(state,&rational_challenge("rat-product-dense")->recipe);
  ThmBody statement=app(get_thm(opened(challenge,X,Y))->f,boolean.Impl);
  Symbol ops[]={mid,require_rational_pos(state),mul,require_rational_inv(state),require_rational(state),less};FolFold folds[6];
  for(unsigned i=0;i<6;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem result=proof_equation(fol_exists_intro(statement.y,term(boolean.Pair,u,v),facts));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem rational_nonnegative_nonzero_positive(void) {
  Symbol le=require_rational_le(state),less=require_rational_less(state),to=require_to_rat(state),zero=boolean.False;
  Symbol nonzero=un(boolean.Not,eq_value(un(to,X),zero)),g=and(term(le,zero,X),nonzero),opposite=term(le,X,zero),h=and(g,opposite);
  Theorem eq=rational_order_rewrite(bool_implications_conjoin(logic_extract(h,opposite),logic_extract(h,term(le,zero,X))),proof_symm(rational_exact("rat-eq-order",X,zero)));
  eq=rational_guarded_chain(eq,guarded_exact(h,rational_constant_totalized(zero)));
  Theorem result=rational_deny(logic_contradiction(matched(eq,eq_value(un(to,X),zero)),logic_extract(h,nonzero),boolean.False));
  return proof_equation(rational_order_rewrite(result,proof_symm(opened(less,zero,X))));
}
static Theorem rational_order_positive_product(void) {
  Symbol less=require_rational_less(state),mul=require_rational_mul(state),zero=boolean.False,g=and(term(less,zero,X),term(less,zero,Y));
  Theorem t=scale_positive(zero,X,Y,logic_and_left(logic_assume(g)),logic_and_right(logic_assume(g)));
  Theorem z=rational_chain(rational_exact("rat-mul-comm",zero,Y),rational_exact("rat-mul-zero",Y,Y));
  return proof_equation(rational_order_rewrite(t,proof_congruence(less,z,proof_refl(term(mul,X,Y)))));
}
/* Strict reciprocal order follows from weak antitonicity and involution;
 * no multiplication or fraction coordinates are needed. */
static Theorem rational_inverse_strict_antitone(void) {
  Symbol inv=require_rational_inv(state),less=require_rational_less(state),le=require_rational_le(state),zero=boolean.False;
  Symbol ix=un(inv,X),iy=un(inv,Y),positive=and(term(less,zero,X),term(less,zero,Y));
  Symbol g=and(positive,term(less,X,Y)),opposite=term(le,ix,iy),h=and(g,opposite);
  Theorem px=use(rational_template_rule("rat-inv-positive",X,X),logic_extract(h,term(less,zero,X)));
  Theorem py=use(rational_template_rule("rat-inv-positive",Y,Y),logic_extract(h,term(less,zero,Y)));
  Theorem reversed=use(rational_template_rule("rat-inv-antitone",ix,iy),bool_implications_conjoin(bool_implications_conjoin(px,py),logic_extract(h,opposite)));
  Theorem ends=proof_congruence(le,rational_exact("rat-inv-involution",Y,Y),rational_exact("rat-inv-involution",X,X));
  ends=rational_chain(ends,rational_comparison_normalized(state,le,Y,X));
  reversed=rational_order_rewrite(reversed,ends);
  Theorem denied=rational_order_rewrite(logic_extract(h,term(less,X,Y)),opened(less,X,Y));
  Theorem result=rational_deny(logic_contradiction(reversed,matched(denied,un(boolean.Not,get_thm(reversed)->y)),boolean.False));
  return proof_equation(rational_order_rewrite(result,proof_symm(opened(less,iy,ix))));
}

/* Two midpoints leave strict slack in both summands. Keep the explicit
 * witnesses available to cut proofs: no existential introduction/elimination
 * is needed when consuming this construction. */
static Symbol sum_lower_first(Symbol a,Symbol b,Symbol z) {
  return term(require_rational_midpoint(state),term(require_rational_sub(state),z,b),a);
}
static Symbol sum_lower_second(Symbol a,Symbol b,Symbol z) {
  return term(require_rational_midpoint(state),term(require_rational_sub(state),z,sum_lower_first(a,b,z)),b);
}
static Theorem sum_lower_schema(Symbol a,Symbol b,Symbol z) {
  Symbol add=require_rational_add(state),sub=require_rational_sub(state),less=require_rational_less(state);
  Symbol g=term(less,z,term(add,a,b)),d=term(sub,z,b),u=sum_lower_first(a,b,z),v=sum_lower_second(a,b,z);
  Theorem first=logic_rewrite_reverse(logic_assume(g),rational_less_subtract(state,z,b,a));
  Theorem ub=use(rational_template_rule("rat-midpoint-between",d,a),first);
  Theorem bound=logic_rewrite(logic_and_left(ub),rational_less_subtract(state,z,b,u));
  bound=logic_rewrite(bound,proof_congruence(less,proof_refl(z),rational_exact("rat-add-comm",u,b)));
  bound=logic_rewrite_reverse(bound,rational_less_subtract(state,z,u,b));
  d=term(sub,z,u);
  Theorem vb=use(rational_template_rule("rat-midpoint-between",d,b),bound);
  bound=logic_rewrite(logic_and_left(vb),rational_less_subtract(state,z,u,v));
  bound=logic_rewrite(bound,proof_congruence(less,proof_refl(z),rational_exact("rat-add-comm",v,u)));
  Theorem ru=logic_from_truth(g,rational_template_fact("rat-midpoint-closed",term(sub,z,b),a));
  Theorem rv=logic_from_truth(g,rational_template_fact("rat-midpoint-closed",d,b));
  return bool_implications_conjoin(bool_implications_conjoin(ru,rv),
    bool_implications_conjoin(logic_and_right(ub),bool_implications_conjoin(logic_and_right(vb),bound)));
}
static Theorem sum_lower(Symbol a,Symbol b,Symbol z,Theorem below) {
  Symbol ops[]={require_rational_add(state),require_rational_sub(state),require_rational_midpoint(state),require_rational_less(state),require_rational(state)};
  for(unsigned i=0;i<5;++i)proof_recipes_add_constructor(ops[i]);
  const ProofRecipe r={.library=true,.name="rational additive lower approximation.v1",.arity=3,.derive=sum_lower_schema};
  return use(proof_recipe_apply(&r,a,b,z),below);
}
static Theorem rational_add_dense(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),z=Y,less=require_rational_less(state),add=require_rational_add(state);
  Symbol g=term(less,z,term(add,a,b));Theorem facts=sum_lower(a,b,z,logic_assume(g));
  Symbol challenge=definition_require(state,&rational_challenge("rat-add-dense")->recipe);
  ThmBody statement=app(get_thm(opened(challenge,X,Y))->f,boolean.Impl);
  Symbol ops[]={require_rational_midpoint(state),require_rational_sub(state),add,less,require_rational(state)};FolFold folds[5];
  for(unsigned i=0;i<5;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem result=proof_equation(fol_exists_intro(statement.y,term(boolean.Pair,sum_lower_first(a,b,z),sum_lower_second(a,b,z)),facts));
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem rational_strict_positive_scaling(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y,less=require_rational_less(state);
  Symbol g=and(term(less,a,b),term(less,boolean.False,c));
  return proof_equation(scale_positive(a,b,c,logic_and_left(logic_assume(g)),logic_and_right(logic_assume(g))));
}

static Theorem maximum_upper_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol le=require_rational_le(state),max=require_rational_max(state);
  Theorem t=proof_equation(eq_introduce(rational_exact("rat-min-absorption",a,b)));
  return rational_chain(t,proof_symm(opened(le,a,term(max,a,b))));
}

static Theorem rational_positive_sum(void) {
  Symbol less=require_rational_less(state),add=require_rational_add(state),zero=boolean.False;
  Symbol g=and(term(less,zero,X),term(less,zero,Y));
  Theorem weak=use(rational_template_rule("rat-less-le",zero,Y),logic_and_right(logic_assume(g)));
  Theorem t=use(rational_template_rule("rat-less-add",term(boolean.Pair,zero,X),term(boolean.Pair,zero,Y)),bool_implications_conjoin(logic_and_left(logic_assume(g)),weak));
  Theorem zz=rational_chain(rational_exact("rat-add-zero",zero,zero),rational_constant_totalized(zero));
  return proof_equation(logic_rewrite(t,proof_congruence(less,zz,proof_refl(term(add,X,Y)))));
}
