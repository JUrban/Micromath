/* Addition through its supremum family. The membership formula is proved
 * directly for the actual lower union; scalar unfolding is definitional. */
static Theorem rational_operation_cut_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol cut=require_real_cut(state),value=term(op,a,b);
  Theorem normalized=rational_operation_normalized(state,op,a,b);
  Theorem t=proof_diagonal_congruence(cut,proof_symm(normalized));
  return real_chain(t,decode_rational(value));
}
static Theorem rational_operation_cut(Symbol op,Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real cut of rational operation.v1",.arity=3,.parameter=op,.equation=true,.derive_for=rational_operation_cut_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Symbol rational_sum_body(void) {
  return term(require_rational_add(state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
}
static Theorem sum_family_member(Symbol z,Symbol a,Symbol b) {
  Symbol op=require_rational_add(state),cut=require_real_cut(state);
  Symbol domain=term(sets.CartProd,a,b),body=rational_sum_body(),image=set_image(domain,body);
  Symbol family=cut_family(image),g=set_in(z,family),p0=unary(boolean.P0,context.Bvar0),p1=unary(boolean.P1,context.Bvar0);
  Symbol formula=and(unary(require_rational(state),z),quant_exists_and(and(set_in(p0,ctx_lift(a)),set_in(p1,ctx_lift(b))),term(require_rational_less(state),ctx_lift(z),term(op,p0,p1))));
  Theorem membership=proof_refl(formula);
  FamilyWitness w=family_eliminate(z,image,logic_assume(g));
  Theorem law=set_image_membership(w.value,domain,body),ex=logic_rewrite(w.index,law);
  Symbol p=fol_witness(get_thm(ex)->y,true),u=unary(boolean.P0,p),v=unary(boolean.P1,p);
  Theorem witness=fol_exists_eliminate(ex),coords=logic_rewrite(logic_and_left(witness),set_product_membership(p,a,b));
  Theorem equal=matched(logic_and_right(witness),eq_value(w.value,term(op,u,v)));
  Theorem changed=unary_equality(cut,equal);
  Theorem member=logic_eq_rewrite(w.member,logic_eq_argument(sets.In,changed,z,true));
  Symbol sum=term(op,u,v);
  Theorem decoded=rational_operation_cut(op,u,v);
  member=logic_rewrite(matched(member,set_in(z,unary(cut,sum))),proof_congruence(sets.In,proof_refl(z),decoded));
  Theorem pieces=logic_rewrite(member,cut_member(z,sum));
  Theorem forward=sum_membership_introduce(membership,u,v,logic_and_left(pieces),logic_and_left(logic_and_right(coords)),logic_and_right(logic_and_right(coords)),logic_and_right(pieces));

  g=formula;SumWitness sw=sum_membership_eliminate(membership,logic_assume(g));
  p=term(boolean.Pair,sw.a,sw.b);sum=term(op,sw.a,sw.b);
  law=set_product_membership(p,a,b);
  Theorem shape=logic_from_truth(g,proof_equation(eq_reflexive(p)));
  Theorem indexed=bool_implications_conjoin(shape,bool_implications_conjoin(sw.first,sw.second));
  indexed=logic_rewrite_reverse(matched(indexed,get_thm(law)->f),law);
  equal=logic_from_truth(g,proof_equation(eq_reflexive(sum)));
  law=set_image_membership(sum,domain,body);
  ex=fol_exists_intro(get_thm(law)->f,p,bool_implications_conjoin(indexed,equal));
  indexed=logic_rewrite_reverse(ex,law);
  member=logic_rewrite_reverse(bool_implications_conjoin(sw.rational,sw.below),cut_member(z,sum));
  decoded=rational_operation_cut(op,sw.a,sw.b);
  member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(z),decoded));
  Theorem backward=family_introduce(z,image,sum,indexed,member);
  return bool_implies_antisymm(forward,backward);
}
static Theorem sum_member_schema(Symbol z,Symbol a,Symbol b) {
  approximation_membership_prepare();
  require_rational_theorem(state,rational_challenge("rat-add-closed"));
  Symbol ops[]={require_real_cut(state),require_rational_cut(state),require_real_sum_lower_set(state),require_rational_add(state),require_rational_less(state),require_rational(state)};
  fol_prove_constant(require_rational_set(state));
  fol_prove_unary(ops[0]);fol_prove_unary(ops[1]);fol_prove_unary(ops[5]);
  FolFold folds[6];for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem result=proof_congruence(sets.In,proof_refl(z),opened(ops[2],a,b));
  result=real_chain(result,sum_family_member(z,a,b));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem addition_definition_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol cut=require_real_cut(state),ca=unary(cut,a),cb=unary(cut,b);
  Symbol domain=term(sets.CartProd,ca,cb),body=rational_sum_body(),image=set_image(domain,body);
  Theorem t=opened(require_real_add(state),a,b);
  t=real_chain(t,opened(require_real_sup_over(state),domain,body));
  t=real_chain(t,opened(require_real_sup(state),image,image));
  return real_chain(t,proof_diagonal_congruence(require_real_encode(state),proof_symm(opened(require_real_sum_lower_set(state),ca,cb))));
}
static Theorem addition_definition(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real addition definition.v1",.arity=3,.equation=true,.derive=addition_definition_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem supremum_over_valid(void) {
  return closure_from(require_real_sup_over(state),require_real_sup(state),"real-sup-valid",false);
}
static Theorem addition_definition_fact(void) {
  return eq_introduce(addition_definition(X,Y));
}

/* A rectangular rational image is unchanged by swapping its coordinates
 * when its binary operation is commutative. Shared by addition and products. */
static Symbol rational_binary_body(Symbol op) {
  return term(op,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
}
static Theorem rational_image_swap_schema(Symbol op,Symbol z,Symbol a,Symbol b) {
  Symbol body=rational_binary_body(op);
  const char *comm=op==require_rational_add(state)?"rat-add-comm":"rat-mul-comm";
  Symbol domain=term(sets.CartProd,a,b),target=term(sets.CartProd,b,a);
  Symbol g=set_in(z,set_image(domain,body));Theorem law=set_image_membership(z,domain,body);
  Theorem ex=logic_rewrite(logic_assume(g),law);Symbol p=fol_witness(get_thm(ex)->y,true);
  Theorem witness=fol_exists_eliminate(ex),coords=logic_rewrite(logic_and_left(witness),set_product_membership(p,a,b));
  Symbol x=unary(boolean.P0,p),y=unary(boolean.P1,p),swapped=term(boolean.Pair,y,x);
  Theorem eq=matched(logic_and_right(witness),eq_value(z,term(op,x,y)));
  eq=logic_rewrite(eq,proof_congruence(equality_axioms.Eq,proof_refl(z),rational_equation(state,comm,x,y)));
  Theorem indexed=bool_implications_conjoin(logic_from_truth(g,proof_equation(eq_reflexive(swapped))),
      bool_implications_conjoin(logic_and_right(logic_and_right(coords)),logic_and_left(logic_and_right(coords))));
  Theorem plaw=set_product_membership(swapped,b,a);
  indexed=logic_rewrite_reverse(matched(indexed,get_thm(plaw)->f),plaw);
  law=set_image_membership(z,target,body);
  ex=fol_exists_intro(get_thm(law)->f,swapped,bool_implications_conjoin(indexed,eq));
  return logic_rewrite_reverse(ex,law);
}
static Theorem rational_image_comm_member(Symbol z,void *data) {
  Symbol *v=data;
  const ProofRecipe r={.library=true,.name="rational rectangular image swap membership.v1",.arity=3,.parameter=v[0],.derive_for=rational_image_swap_schema};
  Theorem forward=proof_recipe_apply(&r,z,v[1],v[2]);
  Theorem backward=proof_recipe_apply(&r,z,v[2],v[1]);
  return bool_implies_antisymm(forward,backward);
}
static Theorem rational_image_comm_schema(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  theory_require(op==require_rational_add(state)||op==require_rational_mul(state),"commutative rational image operation");
  require_rational_theorem(state,rational_challenge(op==require_rational_add(state)?"rat-add-comm":"rat-mul-comm"));
  proof_recipes_add_constructor(op);FolFold fold;fol_fold_begin(&fold,op);
  Symbol body=rational_binary_body(op),args[]={op,a,b};
  Theorem t=set_equal_membership(set_image(term(sets.CartProd,a,b),body),set_image(term(sets.CartProd,b,a),body),rational_image_comm_member,args);
  fol_fold_end(&fold);return t;
}
static Theorem rational_image_comm(Symbol op,Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="rational rectangular image commutativity.v1",.arity=3,.parameter=op,.equation=true,.derive_for=rational_image_comm_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem supremum_add_commutative(void) {
  Symbol add=require_real_add(state),cut=require_real_cut(state),sup=require_real_sup(state),over=require_real_sup_over(state);
  Symbol a=unary(cut,X),b=unary(cut,Y),body=rational_sum_body();
  Theorem t=real_chain(opened(add,X,Y),opened(over,term(sets.CartProd,a,b),body));
  t=real_chain(t,proof_diagonal_congruence(sup,rational_image_comm(require_rational_add(state),a,b)));
  t=real_chain(t,proof_symm(opened(over,term(sets.CartProd,b,a),body)));
  return eq_introduce(real_chain(t,proof_symm(opened(add,Y,X))));
}
static Theorem supremum_raw_sum_comm(Symbol a,Symbol b) {
  Theorem t=opened(require_real_sum_lower_set(state),a,b);
  Theorem image=rational_image_comm(require_rational_add(state),a,b);
  Symbol body=unary(require_real_cut(state),context.Bvar0);
  t=real_chain(t,proof_diagonal_congruence(sets.Bigunion,proof_congruence(sets.Image,image,proof_refl(body))));
  return real_chain(t,proof_symm(opened(require_real_sum_lower_set(state),b,a)));
}

/* Public lower-approximation interface, shared by arithmetic rewrites. */
static Theorem real_sum_lower_schema(Symbol z,Symbol a,Symbol b) {
  Symbol cut=require_real_cut(state);
  Theorem t=proof_congruence(sets.In,proof_refl(z),decoded_sum(a,b));
  return real_chain(t,sum_member(z,unary(cut,a),unary(cut,b)));
}
static const ProofRecipe real_sum_lower_recipe={.library=true,.name="real addition lower approximations.v1",.arity=3,.equation=true,.derive=real_sum_lower_schema};
static Theorem real_sum_lower(Symbol z,Symbol a,Symbol b) {
  return proof_recipe_apply(&real_sum_lower_recipe,z,a,b);
}
static Symbol real_lower(Symbol z,Symbol x) {
  return set_in(z,unary(require_real_cut(state),x));
}
static SumWitness real_sum_lower_eliminate(Symbol z,Symbol a,Symbol b,Theorem member) {
  return sum_membership_eliminate(real_sum_lower(z,a,b),member);
}
static Theorem real_sum_lower_introduce(Symbol z,Symbol a,Symbol b,Symbol u,Symbol v,
    Theorem rational,Theorem first,Theorem second,Theorem below) {
  return sum_membership_introduce(real_sum_lower(z,a,b),u,v,rational,first,second,below);
}
static Theorem real_sum_regroup_schema(Symbol z,Symbol pair,Symbol c) {
  Symbol a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),op=require_real_add(state);
  Symbol add=require_rational_add(state),sub=require_rational_sub(state),mid=require_rational_midpoint(state),less=require_rational_less(state);
  Symbol g=real_lower(z,term(op,term(op,a,b),c));
  SumWitness outer=real_sum_lower_eliminate(z,term(op,a,b),c,logic_assume(g));
  SumWitness inner=real_sum_lower_eliminate(outer.a,a,b,outer.first);
  Symbol ab=term(add,inner.a,inner.b),bc=term(add,inner.b,outer.b);
  Theorem upper=logic_rewrite_reverse(inner.below,rational_equation(state,"rat-less-translate",term(boolean.Pair,outer.a,ab),outer.b));
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,z,term(add,outer.a,outer.b)),term(add,ab,outer.b),
    bool_implications_conjoin(outer.below,upper));
  below=logic_rewrite(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-add-assoc",term(boolean.Pair,inner.a,inner.b),outer.b)));
  below=logic_rewrite(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-add-comm",inner.a,bc)));
  below=logic_rewrite_reverse(below,rational_less_subtract(state,z,inner.a,bc));
  Symbol difference=term(sub,z,inner.a),v=term(mid,difference,bc);
  Theorem bounds=rat_use("rat-midpoint-between",difference,bc,below);
  Theorem rational=logic_from_truth(g,rat_fact("rat-midpoint-closed",difference,bc));
  Theorem member=real_sum_lower_introduce(v,b,c,inner.b,outer.b,rational,inner.second,outer.second,logic_and_right(bounds));
  below=logic_rewrite(logic_and_left(bounds),rational_less_subtract(state,z,inner.a,v));
  below=logic_rewrite(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-add-comm",v,inner.a)));
  return real_sum_lower_introduce(z,a,term(op,b,c),inner.a,v,outer.rational,inner.first,member,below);
}
static Theorem real_sum_regroup(Symbol z,Symbol a,Symbol b,Symbol c,Theorem premise) {
  const ProofRecipe r={.library=true,.name="real addition regroup lower approximation.v1",.arity=3,.derive=real_sum_regroup_schema};
  Theorem rule=proof_recipe_apply(&r,z,term(boolean.Pair,a,b),c);
  return bool_implication_transitive(matched(premise,get_thm(rule)->x),rule);
}
static Theorem real_sum_associative_member(Symbol z,void *data) {
  Symbol *v=data,a=v[0],b=v[1],c=v[2],op=require_real_add(state),cut=require_real_cut(state);
  Symbol left=term(op,term(op,a,b),c),right=term(op,a,term(op,b,c));
  Theorem forward=real_sum_regroup(z,a,b,c,logic_assume(real_lower(z,left)));
  Theorem reverse=real_chain(real_exact("real-add-comm",a,term(op,b,c)),
    proof_congruence(op,real_exact("real-add-comm",b,c),proof_refl(a)));
  Theorem premise=logic_rewrite(logic_assume(real_lower(z,right)),proof_congruence(sets.In,proof_refl(z),proof_diagonal_congruence(cut,reverse)));
  Theorem backward=real_sum_regroup(z,c,b,a,premise);
  reverse=real_chain(proof_congruence(op,proof_refl(c),real_exact("real-add-comm",b,a)),real_exact("real-add-comm",c,term(op,a,b)));
  backward=logic_rewrite(backward,proof_congruence(sets.In,proof_refl(z),proof_diagonal_congruence(cut,reverse)));
  return bool_implies_antisymm(forward,backward);
}
static Theorem real_closed_normalized(Symbol op,Symbol a,Symbol b);
static Theorem real_closed_equal(Symbol op,Symbol a,Symbol b,Symbol c,Symbol d);
static void real_associative_interfaces(void);
static Theorem real_addition_associative(void) {
  const char *deps[]={"rat-add-assoc","rat-add-comm","rat-less-translate","rat-less-transitive","rat-midpoint-between","rat-midpoint-closed","rat-sub-add","rat-add-closed"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_rational_theorem(state,rational_challenge(deps[i]));
  const char *realdeps[]={"real-add-comm","real-add-valid","real-normalize","real-cut-injective","cut-add-valid","real-cut-valid","real-cut-encode"};
  for(unsigned i=0;i<sizeof(realdeps)/sizeof(*realdeps);++i)require_real_theorem(state,real_challenge(realdeps[i]));
  Symbol op=require_real_add(state),cut=require_real_cut(state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y;
  Symbol ops[]={op,cut,require_rational_add(state),require_rational_less(state),require_rational_midpoint(state),require_rational_sub(state)};
  FolFold folds[6];for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol ab=term(op,a,b),bc=term(op,b,c),left=term(op,ab,c),right=term(op,a,bc),args[]={a,b,c};
  proof_profile_enter("real associativity: interface preparation");
  real_associative_interfaces();
  proof_profile_leave();
  proof_profile_enter("real associativity: argument");
  Theorem members=set_equal_membership_fact(unary(cut,left),unary(cut,right),real_sum_associative_member,args);
  Theorem result=real_chain(members,real_closed_equal(op,ab,c,a,bc));
  proof_profile_leave();
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem direct_real_sum_monotone(Symbol a,Symbol b,Symbol c) {
  Symbol op=require_real_add(state),cut=require_real_cut(state),le=require_real_le(state),g=term(le,a,b);
  Symbol ac=term(op,a,c),bc=term(op,b,c),left=unary(cut,ac),right=unary(cut,bc);
  Symbol z=set_subset_witness(left,right),h=and(g,set_in(z,left));
  SumWitness w=real_sum_lower_eliminate(z,a,c,logic_extract(h,set_in(z,left)));
  Theorem inclusion=logic_rewrite(logic_extract(h,g),comparison_cuts(le,a,b));
  Theorem member=logic_apply(bool_implication_transitive(matched(inclusion,set_subset(unary(cut,a),unary(cut,b))),
      set_subset_eliminate(w.a,unary(cut,a),unary(cut,b))),w.first);
  Theorem below=real_sum_lower_introduce(z,b,c,w.a,w.b,w.rational,member,w.second,w.below);
  Theorem subset=set_subset_intro(left,right,logic_curry(below));
  Theorem opening=comparison_cuts(le,ac,bc);
  return logic_rewrite_reverse(matched(subset,get_thm(opening)->f),opening);
}

static Theorem addition_lower_characterization(void) {
  return eq_introduce(real_sum_lower(unary(boolean.P0,X),unary(boolean.P1,X),Y));
}

static Theorem real_cut_zero(void);
static Theorem real_lower_rational(Symbol x,Symbol a,Theorem member);
static Theorem real_lower_downward(Symbol x,Symbol a,Symbol b,Theorem member,Theorem rational,Theorem below);
static Theorem real_lower_above(Symbol x,Symbol a,Theorem member);
static Theorem real_closed_from_bounds(Symbol op,Symbol a,Symbol b,Symbol c);
static void real_zero_interfaces(void);
static Theorem real_zero_argument(Symbol x) {
  Symbol op=require_real_add(state),decode=require_real_cut(state),d=unary(decode,x);
  Symbol add=require_rational_add(state),sub=require_rational_sub(state),less=require_rational_less(state),mid=require_rational_midpoint(state);
  Symbol ops[]={add,sub,less,mid};FolFold folds[4];
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol zero=boolean.False,sum=unary(decode,term(op,x,zero)),g=boolean.True;
  Theorem subsets[2];
  Symbol z=set_subset_witness(sum,d),h=and(g,set_in(z,sum));
  SumWitness w=real_sum_lower_eliminate(z,x,zero,logic_extract(h,set_in(z,sum)));
  Theorem negative=logic_and_right(logic_rewrite(logic_rewrite(w.second,proof_congruence(sets.In,proof_refl(w.b),real_cut_zero())),cut_member(w.b,zero)));
  Theorem upper=logic_rewrite_reverse(negative,rational_equation(state,"rat-less-translate",term(boolean.Pair,w.b,zero),w.a));
  Theorem right=proof_trans(rational_equation(state,"rat-add-comm",zero,w.a),rational_equation(state,"rat-add-zero",w.a,w.a));
  upper=logic_rewrite(upper,proof_congruence(less,rational_equation(state,"rat-add-comm",w.b,w.a),right));
  Theorem ra=real_lower_rational(x,w.a,w.first);
  Theorem identity=rat_use("to-rat-identity",w.a,w.a,ra);
  Theorem change=fol_object_congruence(identity,term(less,ctx_lift(term(add,w.a,w.b)),context.Bvar0));
  upper=logic_eq_rewrite(matched(upper,real_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,z,term(add,w.a,w.b)),w.a,bool_implications_conjoin(w.below,upper));
  Theorem member=real_lower_downward(x,w.a,z,w.first,w.rational,below);
  subsets[0]=set_subset_intro(sum,d,logic_curry(member));

  z=set_subset_witness(d,sum);h=and(g,set_in(z,d));
  member=logic_extract(h,set_in(z,d));
  Theorem ex=real_lower_above(x,z,member);
  Symbol a=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  below=logic_rewrite(logic_and_right(witness),rational_equation(state,"rat-less-difference",z,a));
  Symbol difference=term(sub,z,a),b=term(mid,difference,zero);
  Theorem bounds=rat_use("rat-midpoint-between",difference,zero,below);
  below=logic_rewrite(logic_and_left(bounds),rational_less_subtract(state,z,a,b));
  below=logic_rewrite(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-add-comm",b,a)));
  Theorem rb=logic_from_truth(h,rat_fact("rat-midpoint-closed",difference,zero));
  Theorem mb=logic_rewrite_reverse(bool_implications_conjoin(rb,logic_and_right(bounds)),cut_member(b,zero));
  Theorem rz=real_lower_rational(x,z,member);
  mb=logic_rewrite_reverse(mb,proof_congruence(sets.In,proof_refl(b),real_cut_zero()));
  member=real_sum_lower_introduce(z,x,zero,a,b,rz,logic_and_left(witness),mb,below);
  subsets[1]=set_subset_intro(d,sum,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),real_closed_from_bounds(op,x,zero,x));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return logic_close(result);
}

static Theorem real_addition_zero(void) {
  const char *realdeps[]={"real-encode-rational","real-cut-encode","real-cut-valid","real-encode-cut","real-cut-injective","real-add-valid","real-normalize","cut-add-valid"};
  for(unsigned i=0;i<sizeof(realdeps)/sizeof(*realdeps);++i)require_real_theorem(state,real_challenge(realdeps[i]));
  const char *deps[]={"rat-less-translate","rat-add-comm","rat-add-zero","rat-less-transitive","rat-less-difference","rat-midpoint-between","rat-midpoint-closed","to-rat-identity"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_rational_theorem(state,rational_challenge(deps[i]));
  Symbol cut=require_real_cut(state),add=require_real_add(state);
  Symbol ops[]={cut,add,require_rational_cut(state),require_rational_set(state),require_rational(state),require_rational_add(state),require_rational_less(state),require_rational_midpoint(state)};
  FolFold folds[8];for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  proof_profile_enter("real zero: interface preparation");
  real_zero_interfaces();
  proof_profile_leave();
  proof_profile_enter("real zero: argument");
  Theorem t=real_zero_argument(X);
  proof_profile_leave();
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
