static Theorem positive_product_definition(Symbol a,Symbol b);
/* Shared witness laws for the supremum lower set and its scalar product. */
static void product_membership_prepare(void) {
  const char *deps[]={"real-encode-rational","rational-cut-valid","real-cut-encode"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  require_rational_theorem(state,rational_challenge("rat-mul-closed"));
}
static Theorem product_member_schema(Symbol z,Symbol a,Symbol b);
static Theorem product_member(Symbol z,Symbol a,Symbol b) {
  Symbol ops[]={require_real_product_lower_set(state),require_rational(state),require_rational_mul(state),require_rational_less(state)};
  for(unsigned i=0;i<4;++i)proof_recipes_add_constructor(ops[i]);
  const ProofRecipe r={.library=true,.name="real product lower set membership.v1",.arity=3,.equation=true,.derive=product_member_schema};
  return proof_recipe_apply(&r,z,a,b);
}
static Theorem product_swap_member_schema(Symbol z,Symbol a,Symbol b) {
  Symbol op=require_real_product_lower_set(state),less=require_rational_less(state),g=set_in(z,term(op,a,b));
  Theorem from=product_member(z,a,b),to=product_member(z,b,a);
  Theorem parts=logic_rewrite(logic_assume(g),from),alternatives=logic_and_right(parts),rational=logic_and_left(parts);
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or),target=real_application(get_thm(to)->f,boolean.And);
  ThmBody target_cases=real_application(target.y,boolean.Or);
  Symbol h=and(g,cases.x);Theorem negative=logic_or_intro(logic_extract(h,cases.x),target_cases.y,false);
  negative=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,rational),negative),to);
  h=and(g,cases.y);Theorem exists=logic_extract(h,cases.y);Symbol pair=fol_witness(cases.y,true);
  Theorem witness=fol_exists_eliminate(exists),guard=logic_and_left(witness),below=logic_and_right(witness);
  Theorem members=logic_and_left(guard),positive=logic_and_right(guard);
  Symbol first=unary(boolean.P0,pair),second=unary(boolean.P1,pair);
  Theorem swapped=bool_implications_conjoin(bool_implications_conjoin(logic_and_right(members),logic_and_left(members)),
    bool_implications_conjoin(logic_and_right(positive),logic_and_left(positive)));
  below=logic_rewrite(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-mul-comm",first,second)));
  exists=fol_exists_intro(target_cases.y,term(boolean.Pair,second,first),bool_implications_conjoin(swapped,below));
  Theorem result=logic_or_intro(exists,target_cases.x,true);
  result=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,rational),result),to);
  return logic_or_cases(alternatives,negative,result);
}
static Theorem product_commutative_member(Symbol z,void *data) {
  Symbol *v=data;
  const ProofRecipe r={.name="real product lower set swap member.v1",.arity=3,.derive=product_swap_member_schema};
  Theorem forward=proof_recipe_apply(&r,z,v[0],v[1]);
  Theorem backward=proof_recipe_apply(&r,z,v[1],v[0]);
  return bool_implies_antisymm(forward,backward);
}
static Theorem product_commutative_schema(Symbol a,Symbol b,Symbol unused) {
  product_membership_prepare();
  (void)unused;require_rational_theorem(state,rational_challenge("rat-mul-comm"));
  number_set_rational_membership(state);
  Symbol op=require_real_product_lower_set(state),ops[]={op,require_rational_mul(state),require_rational_less(state)};
  FolFold folds[3];for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol args[]={a,b};Theorem t=set_equal_membership(term(op,a,b),term(op,b,a),product_commutative_member,args);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
static Theorem positive_mul_commutative_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol raw=require_real_product_lower_set(state),enc=require_real_encode(state);
  fol_prove_unary(enc);proof_recipes_add_constructor(enc);proof_recipes_add_constructor(raw);
  Theorem left=positive_product_definition(a,b),right=positive_product_definition(b,a);ThmBody encoded=real_application(get_thm(left)->f,enc),product=real_application(encoded.x,raw);
  const ProofRecipe r={.library=true,.name="real product lower set commutativity.v1",.arity=2,.equation=true,.derive=product_commutative_schema};
  Theorem middle=proof_diagonal_congruence(enc,proof_recipe_apply(&r,product.x,product.y,Y));
  left=real_chain(left,middle);return real_chain(left,proof_symm(right));
}
static Theorem positive_mul_commutative(Symbol a,Symbol b) {
  Symbol ops[]={require_real_positive_mul(state),require_real_cut(state),require_real_pos(state),require_real_encode(state)};
  for(unsigned i=0;i<4;++i){if(i)fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  const ProofRecipe r={.library=true,.name="real positive multiplication commutativity.v1",.arity=2,.equation=true,.derive=positive_mul_commutative_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem multiplication_commutative(void) {
  Symbol op=require_real_mul(state),add=require_real_add(state),sub=require_real_sub(state),neg=require_real_neg(state),posmul=require_real_positive_mul(state);
  fol_prove_unary(neg);Symbol nx=unary(neg,X),ny=unary(neg,Y);
  Theorem positive=proof_congruence(add,positive_mul_commutative(Y,X),positive_mul_commutative(ny,nx));
  Theorem negative=proof_congruence(add,positive_mul_commutative(Y,nx),positive_mul_commutative(ny,X));
  negative=real_chain(negative,real_exact("real-add-comm",term(posmul,nx,Y),term(posmul,X,ny)));
  Theorem t=real_chain(opened(op,Y,X),proof_congruence(sub,positive,negative));
  t=real_chain(t,proof_symm(opened(op,X,Y)));
  return eq_introduce(proof_symm(t));
}

static Theorem inverse_zero(void) {
  Symbol zero=boolean.False,inv=require_real_inv(state);
  Theorem normal=real_use("real-normalize",zero,zero,logic_from_truth(boolean.True,real_zero()));
  Theorem condition=proof_symm(proof_equation(logic_close(normal)));
  Theorem t=opened(inv,zero,zero);ThmBody outer=real_application(get_thm(t)->f,conditional.Ite),items=real_application(outer.y,boolean.Pair);
  condition=real_chain(fol_equal(outer.x,get_thm(condition)->out),condition);
  t=real_chain(t,ite_rewrite(condition,proof_refl(items.x),proof_refl(items.y)));
  return eq_introduce(real_chain(t,ite_true(items.x,items.y)));
}

typedef struct {Symbol a,b;Theorem first,second,positive_a,positive_b,below;} ProductWitness;
static ProductWitness product_witness(Theorem exists) {
  Symbol ops[]={require_rational_mul(state),require_rational_less(state),require_rational(state)};FolFold folds[3];
  for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol pair=fol_witness(get_thm(exists)->y,true);Theorem witness=fol_exists_eliminate(exists),guard=logic_and_left(witness);
  Theorem members=logic_and_left(guard),positive=logic_and_right(guard);
  ProductWitness result={unary(boolean.P0,pair),unary(boolean.P1,pair),logic_and_left(members),logic_and_right(members),logic_and_left(positive),logic_and_right(positive),logic_and_right(witness)};
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem product_membership_negative_intro(Theorem law,Theorem rational,Theorem negative) {
  ThmBody parts=real_application(get_thm(law)->f,boolean.And),cases=real_application(parts.y,boolean.Or);
  return logic_rewrite_reverse(bool_implications_conjoin(rational,logic_or_intro(negative,cases.y,false)),law);
}
static Theorem product_membership_positive_intro(Theorem law,ProductWitness w,Theorem rational,Theorem below) {
  Symbol ops[]={require_rational_mul(state),require_rational_less(state),require_rational(state)};FolFold folds[3];
  for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  ThmBody parts=real_application(get_thm(law)->f,boolean.And),cases=real_application(parts.y,boolean.Or);
  Theorem guard=bool_implications_conjoin(bool_implications_conjoin(w.first,w.second),bool_implications_conjoin(w.positive_a,w.positive_b));
  Theorem ex=fol_exists_intro(cases.y,term(boolean.Pair,w.a,w.b),bool_implications_conjoin(guard,below));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(rational,logic_or_intro(ex,cases.x,true)),law);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem product_negative_intro(Symbol z,Symbol a,Symbol b,Theorem rational,Theorem negative) {
  return product_membership_negative_intro(product_member(z,a,b),rational,negative);
}
static Theorem product_positive_intro(Symbol z,Symbol a,Symbol b,ProductWitness w,Theorem rational,Theorem below) {
  return product_membership_positive_intro(product_member(z,a,b),w,rational,below);
}
static Theorem product_valid_schema(Symbol a,Symbol b,Symbol unused) {
  product_membership_prepare();
  (void)unused;Symbol op=require_real_product_lower_set(state),valid=require_dedekind_cut(state),rat=require_rational(state),q=require_rational_set(state);
  Symbol mul=require_rational_mul(state),sub=require_rational_sub(state),less=require_rational_less(state),pos=require_rational_pos(state),mid=require_rational_midpoint(state);
  fol_prove_constant(q);fol_prove_unary(valid);fol_prove_unary(rat);fol_prove_unary(pos);
  proof_profile_enter("cut-product rational preparation");
  const char *deps[]={"rat-sub-closed","rat-mul-closed","rat-predecessor-less","rat-less-transitive","rat-less-le","rat-midpoint-between","rat-midpoint-closed"};
  for(unsigned i=0;i<7;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  number_set_rational_membership(state);rational_prepare_product_bounds(state);
  proof_profile_leave();
  Symbol ops[]={op,valid,rat,q,mul,sub,less,pos,mid};FolFold folds[9];
  for(unsigned i=0;i<9;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol value=term(op,a,b),g=and(unary(valid,a),unary(valid,b));Theorem typed[]={logic_extract(g,unary(valid,a)),logic_extract(g,unary(valid,b))},facts[5];
  Theorem definition=opened(valid,value,value);Symbol properties[5],rest=get_thm(definition)->f;
  for(unsigned i=0;i<4;++i){ThmBody d=real_application(rest,boolean.And);properties[i]=d.x;rest=d.y;}properties[4]=rest;
  proof_profile_enter("cut-product containment and nonempty");
  Symbol point0=set_subset_witness(value,q),local0=and(g,set_in(point0,value));
  Theorem contained=logic_and_left(logic_rewrite(logic_extract(local0,set_in(point0,value)),product_member(point0,a,b)));
  Theorem carrier0=proof_equation(proof_template_instantiate(number_set_rational_membership(state),point0,point0));
  contained=logic_rewrite_reverse(matched(contained,get_thm(carrier0)->f),carrier0);
  facts[0]=set_subset_intro(value,q,logic_curry(contained));
  Symbol z=term(sub,boolean.False,boolean.True);
  Theorem rational=logic_from_truth(g,rat_fact("rat-sub-closed",boolean.False,boolean.True));
  Theorem member=product_negative_intro(z,a,b,rational,logic_from_truth(g,rat_fact("rat-predecessor-less",boolean.False,boolean.False)));
  facts[1]=set_member_nonempty(value,z,member);

  proof_profile_leave();
  proof_profile_enter("cut-product proper");
  Symbol x=set_subset_witness(q,a),y=set_subset_witness(q,b);z=term(mul,unary(pos,x),unary(pos,y));
  Theorem exterior[]={cut_outside(a,typed[0]),cut_outside(b,typed[1])};
  Symbol equal=eq_value(value,q),h=and(g,equal);
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),z,z));
  rational=logic_from_truth(h,rat_fact("rat-mul-closed",unary(pos,x),unary(pos,y)));
  member=logic_rewrite_reverse(matched(rational,get_thm(carrier)->f),carrier);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(h,equal)),z,true));
  Theorem law=product_member(z,a,b),parts=logic_rewrite(matched(member,get_thm(law)->out),law),alternatives=logic_and_right(parts);
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);Theorem branches[2];
  Symbol local=and(h,cases.x);
  Theorem denied=logic_rewrite(logic_extract(local,cases.x),opened(less,z,boolean.False));
  Theorem nonnegative_product=logic_from_truth(local,proof_equation(rational_positive_product_nonnegative(state,x,y)));
  branches[0]=logic_contradiction(nonnegative_product,matched(denied,unary(boolean.Not,get_thm(nonnegative_product)->y)),boolean.False);
  local=and(h,cases.y);ProductWitness w=product_witness(logic_extract(local,cases.y));
  Theorem ux=cut_upper(a,w.a,x,logic_weaken(local,typed[0]),w.first,logic_weaken(local,exterior[0]));
  Theorem vy=cut_upper(b,w.b,y,logic_weaken(local,typed[1]),w.second,logic_weaken(local,exterior[1]));
  Theorem nonnegative=rat_use("rat-less-le",boolean.False,w.b,w.positive_b);
  Theorem bound=rational_product_upper(state,x,y,w.a,w.b,ux,vy,nonnegative);
  denied=logic_rewrite(w.below,opened(less,z,term(mul,w.a,w.b)));
  branches[1]=logic_contradiction(bound,matched(denied,unary(boolean.Not,get_thm(bound)->y)),boolean.False);
  Theorem impossible=logic_or_cases(alternatives,branches[0],branches[1]);
  Theorem negative=real_chain(proof_expand(boolean.Impl,equal,boolean.False),bool_or_false(unary(boolean.Not,equal)));
  facts[2]=logic_rewrite(logic_curry(impossible),negative);

  proof_profile_leave();
  proof_profile_enter("cut-product downward closure");
  Symbol point=fol_witness(properties[3],false),large=unary(boolean.P0,point),small=unary(boolean.P1,point);
  Theorem evaluation=fol_evaluate(point,fol_body(properties[3],false));ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);
  h=and(g,body.x);Theorem premise=logic_extract(h,body.x),tail=logic_and_right(premise);
  law=product_member(large,a,b);parts=logic_rewrite(matched(logic_and_left(premise),get_thm(law)->out),law);alternatives=logic_and_right(parts);
  cases=real_application(get_thm(alternatives)->y,boolean.Or);
  carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),small,small));
  rational=logic_rewrite(matched(logic_and_left(tail),get_thm(carrier)->out),carrier);
  local=and(h,cases.x);
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,small,large),boolean.False,bool_implications_conjoin(logic_weaken(local,logic_and_right(tail)),logic_extract(local,cases.x)));
  branches[0]=product_negative_intro(small,a,b,logic_weaken(local,rational),below);
  local=and(h,cases.y);w=product_witness(logic_extract(local,cases.y));
  below=rat_use("rat-less-transitive",term(boolean.Pair,small,large),term(mul,w.a,w.b),bool_implications_conjoin(logic_weaken(local,logic_and_right(tail)),w.below));
  branches[1]=product_positive_intro(small,a,b,w,logic_weaken(local,rational),below);
  member=logic_or_cases(alternatives,branches[0],branches[1]);
  facts[3]=fol_all_intro(properties[3],logic_curry(matched(member,body.y)));

  proof_profile_leave();
  proof_profile_enter("cut-product no greatest member");
  point=fol_witness(properties[4],false);evaluation=fol_evaluate(point,fol_body(properties[4],false));body=real_application(get_thm(evaluation)->f,boolean.Impl);h=and(g,body.x);
  law=product_member(point,a,b);parts=logic_rewrite(matched(logic_extract(h,body.x),get_thm(law)->out),law);alternatives=logic_and_right(parts);
  cases=real_application(get_thm(alternatives)->y,boolean.Or);
  for(unsigned i=0;i<2;++i) {
    local=and(h,i?cases.y:cases.x);Symbol endpoint=boolean.False;
    if(i){w=product_witness(logic_extract(local,cases.y));endpoint=term(mul,w.a,w.b);below=w.below;}else below=logic_extract(local,cases.x);
    Theorem bounds=rat_use("rat-midpoint-between",point,endpoint,below);Symbol m=term(mid,point,endpoint);
    rational=logic_from_truth(local,rat_fact("rat-midpoint-closed",point,endpoint));
    member=i?product_positive_intro(m,a,b,w,rational,logic_and_right(bounds)):product_negative_intro(m,a,b,rational,logic_and_right(bounds));
    branches[i]=fol_exists_intro(body.y,m,bool_implications_conjoin(member,logic_and_left(bounds)));
  }
  facts[4]=fol_all_intro(properties[4],logic_curry(logic_or_cases(alternatives,branches[0],branches[1])));
  proof_profile_leave();
  Theorem result=matched(facts[4],properties[4]);
  for(int i=3;i>=0;--i)result=bool_implications_conjoin(matched(facts[i],properties[i]),result);
  result=logic_rewrite_reverse(result,definition);
  for(int i=8;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem positive_cut_valid(void) {
  const ProofRecipe r={.library=true,.name="real product lower set validity.v1",.arity=2,.derive=product_valid_schema};
  Theorem rule=proof_recipe_apply(&r,X,Y,Y);
  Symbol statement=definition_require(state,&real_challenge("cut-positive-mul-valid")->recipe);
  ThmBody target=real_application(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  return proof_equation(bool_implication_transitive(matched(logic_and_left(logic_assume(target.x)),get_thm(rule)->x),rule));
}

/* The negative branch is exactly the zero cut; a positive witness in the
 * zero cut would have to be both positive and negative. No cut validity
 * hypothesis is necessary for the other factor. */
static Theorem product_zero_member(Symbol z,void *data) {
  Symbol a=*(Symbol *)data,zero=boolean.False,rc=require_rational_cut(state),raw=require_real_product_lower_set(state),less=require_rational_less(state);
  Symbol c0=unary(rc,zero),value=term(raw,a,c0),g=set_in(z,value);
  Theorem law=product_member(z,a,c0),parts=logic_rewrite(logic_assume(g),law),alternatives=logic_and_right(parts);
  ThmBody cases=real_application(get_thm(alternatives)->y,boolean.Or);
  Symbol h=and(g,cases.x);Theorem yes=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,logic_and_left(parts)),logic_extract(h,cases.x)),cut_member(z,zero));
  h=and(g,cases.y);ProductWitness w=product_witness(logic_extract(h,cases.y));
  Theorem zero_member=cut_member(w.b,zero);
  Theorem negative=logic_and_right(logic_rewrite(matched(w.second,get_thm(zero_member)->out),zero_member));
  negative=logic_rewrite(negative,opened(less,w.b,zero));
  Theorem positive=rat_use("rat-less-le",zero,w.b,w.positive_b);
  Theorem no=logic_contradiction(positive,matched(negative,unary(boolean.Not,get_thm(positive)->y)),set_in(z,c0));
  Theorem forward=logic_or_cases(alternatives,yes,no);
  g=set_in(z,c0);parts=logic_rewrite(logic_assume(g),cut_member(z,zero));
  Theorem backward=product_negative_intro(z,a,c0,logic_and_left(parts),logic_and_right(parts));
  return bool_implies_antisymm(forward,backward);
}
static Theorem product_zero_schema(Symbol a,Symbol unused,Symbol unused2) {
  product_membership_prepare();
  (void)unused;(void)unused2;require_rational_theorem(state,rational_challenge("rat-less-le"));
  number_set_rational_membership(state);
  Symbol raw=require_real_product_lower_set(state),rc=require_rational_cut(state),less=require_rational_less(state);
  fol_prove_unary(rc);
  Symbol ops[]={raw,rc,less};FolFold folds[3];
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol c0=unary(rc,boolean.False);
  Theorem t=set_equal_membership(term(raw,a,c0),c0,product_zero_member,&a);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
static Theorem real_zero_normalized(void) {
  return exact_truth(logic_close(real_use("real-normalize",boolean.False,boolean.False,logic_from_truth(boolean.True,real_zero()))));
}
static Theorem real_neg_zero(void) {
  Symbol neg=require_real_neg(state);fol_prove_unary(neg);
  RationalCalculator *calculator=rational_calculator_begin(state);RationalNumber zero={boolean.False,boolean.True};
  Theorem t=proof_diagonal_congruence(neg,proof_symm(rational_number_normalized(calculator,zero)));
  t=real_chain(t,real_exact("real-neg-rational",boolean.False,boolean.False));
  RationalNumber result;t=real_chain(t,rational_calculate_negate(calculator,zero,&result));
  rational_calculator_end(calculator);return t;
}
static Theorem positive_mul_zero_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol zero=boolean.False;
  Symbol raw=require_real_product_lower_set(state),pos=require_real_pos(state),cut=require_real_cut(state),enc=require_real_encode(state);
  fol_prove_unary(pos);fol_prove_unary(cut);fol_prove_unary(enc);
  Theorem normal=real_zero_normalized();
  Theorem pz=real_chain(opened(pos,zero,zero),real_exact("real-max-idempotent",zero,zero));pz=real_chain(pz,normal);
  RationalCalculator *calculator=rational_calculator_begin(state);RationalNumber rz={zero,boolean.True};
  Theorem cz=proof_diagonal_congruence(cut,proof_symm(rational_number_normalized(calculator,rz)));
  cz=real_chain(cz,decode_rational(zero));
  Theorem t=positive_product_definition(a,zero),product=proof_congruence(raw,proof_refl(unary(cut,unary(pos,a))),real_chain(proof_diagonal_congruence(cut,pz),cz));
  const ProofRecipe r={.library=true,.name="real product lower set zero.v1",.arity=1,.equation=true,.derive=product_zero_schema};
  product=real_chain(product,proof_recipe_apply(&r,unary(cut,unary(pos,a)),Y,Y));
  t=real_chain(t,proof_diagonal_congruence(enc,product));
  t=real_chain(t,real_exact("real-encode-rational",zero,zero));
  t=real_chain(t,rational_number_normalized(calculator,rz));
  rational_calculator_end(calculator);return t;
}
static Theorem positive_mul_zero(Symbol a) {
  Symbol ops[]={require_real_positive_mul(state),require_real_cut(state),require_real_pos(state),require_real_encode(state),require_real_product_lower_set(state)};
  for(unsigned i=0;i<5;++i)proof_recipes_add_constructor(ops[i]);
  const ProofRecipe r={.library=true,.name="real positive multiplication zero.v1",.arity=1,.equation=true,.derive=positive_mul_zero_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem multiplication_zero(void) {
  Symbol zero=boolean.False,op=require_real_mul(state),pm=require_real_positive_mul(state),add=require_real_add(state),sub=require_real_sub(state),neg=require_real_neg(state);
  fol_prove_unary(neg);Symbol nx=unary(neg,X);
  Theorem nz=real_neg_zero(),normal=real_zero_normalized();
  Theorem x0=positive_mul_zero(X),nx0=positive_mul_zero(nx);
  Theorem xn0=real_chain(proof_congruence(pm,proof_refl(X),nz),x0);
  Theorem nxn0=real_chain(proof_congruence(pm,proof_refl(nx),nz),nx0);
  Theorem a0=real_chain(real_exact("real-add-zero",zero,zero),normal);
  Theorem left=real_chain(proof_congruence(add,x0,nxn0),a0),right=real_chain(proof_congruence(add,xn0,nx0),a0);
  Theorem t=real_chain(opened(op,X,zero),proof_congruence(sub,left,right));
  t=real_chain(t,opened(sub,zero,zero));
  t=real_chain(t,proof_congruence(add,proof_refl(zero),nz));
  return eq_introduce(real_chain(t,a0));
}

/* Actual products of positive members belong to the open product cut.
 * Enlarge just the first member using the cut's no-greatest-element law;
 * rational monotonicity supplies the strict product witness. */
static Theorem product_endpoint_schema(const Symbol *v) {
  Symbol a=v[0],b=v[1],u=v[2],w=v[3];
  Symbol valid=require_dedekind_cut(state),less=require_rational_less(state),mul=require_rational_mul(state);
  Symbol g=and(unary(valid,a),and(and(set_in(u,a),set_in(w,b)),and(term(less,boolean.False,u),term(less,boolean.False,w))));
  Theorem typed=logic_extract(g,unary(valid,a)),inside=logic_extract(g,set_in(u,a));
  Theorem next=fol_all_eliminate(cut_property(typed,4),u);
  next=logic_apply(next,matched(inside,real_application(get_thm(next)->y,boolean.Impl).x));
  Symbol larger=fol_witness(get_thm(next)->y,true);Theorem higher=fol_exists_eliminate(next);
  Theorem pu=logic_extract(g,term(less,boolean.False,u)),pw=logic_extract(g,term(less,boolean.False,w));
  Theorem positive=rat_use("rat-less-transitive",term(boolean.Pair,boolean.False,u),larger,bool_implications_conjoin(pu,logic_and_right(higher)));
  Theorem below=rat_use("rat-positive-scale",term(boolean.Pair,u,larger),w,bool_implications_conjoin(logic_and_right(higher),pw));
  Theorem rational=logic_from_truth(g,rat_fact("rat-mul-closed",u,w));
  ProductWitness witness={larger,w,logic_and_left(higher),logic_extract(g,set_in(w,b)),positive,pw,below};
  return product_positive_intro(term(mul,u,w),a,b,witness,rational,below);
}
static Theorem product_endpoint_law(Symbol a,Symbol b,Symbol u,Symbol v) {
  product_membership_prepare();
  const char *deps[]={"rat-less-transitive","rat-mul-closed","rat-positive-scale"};
  for(unsigned i=0;i<3;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  number_set_rational_membership(state);
  Symbol ops[]={require_dedekind_cut(state),require_real_product_lower_set(state),require_rational_mul(state),require_rational_less(state),require_rational(state)};
  fol_prove_unary(ops[0]);fol_prove_unary(ops[4]);
  FolFold folds[5];for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  const ProofRecipe r={.library=true,.name="real product lower set endpoints.v1",.arity=4,.derive_many=product_endpoint_schema};
  Symbol args[]={a,b,u,v};Theorem result=proof_recipe_apply_many(&r,args);
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem positive_product_members(void) {
  return proof_equation(product_endpoint_law(unary(boolean.P0,X),unary(boolean.P1,X),unary(boolean.P0,Y),unary(boolean.P1,Y)));
}

static Theorem product_commutative(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real product lower set commutativity.v1",.arity=2,.equation=true,.derive=product_commutative_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
