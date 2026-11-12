/* Positive-cut distributivity consumes named rational algebra and the
 * member interfaces. Endpoint products/sums are valid members, so no
 * extra density or midpoint argument occurs in this proof. */
typedef struct {Symbol value;Theorem member,positive,upper,other_upper;} CutPositiveUpper;
static CutPositiveUpper cut_positive_upper(Symbol a,Symbol u,Symbol p,Theorem typed,Theorem member,Theorem anchor) {
  Theorem facts=bool_implications_conjoin(typed,bool_implications_conjoin(member,logic_and_left(anchor)));
  Theorem law=cut_maximum_law(a,u,p),result=bool_implication_transitive(matched(facts,get_thm(law)->x),law);
  Theorem bounds=logic_and_right(result);Symbol m=term(require_rational_max(state),u,p);
  Theorem positive=rat_use("rat-less-le-transitive",term(boolean.Pair,boolean.False,p),m,bool_implications_conjoin(logic_and_right(anchor),logic_and_right(bounds)));
  return (CutPositiveUpper){m,logic_and_left(result),positive,logic_and_left(bounds),logic_and_right(bounds)};
}
static Theorem positive_product_exists_schema(const Symbol *v) {
  Symbol z=v[0],a=v[1],b=v[2],p=v[3],q=v[4],less=require_rational_less(state),mul=require_rational_mul(state);
  Symbol anchors=and(and(set_in(p,a),set_in(q,b)),and(term(less,boolean.False,p),term(less,boolean.False,q)));
  Symbol g=and(set_in(z,term(require_real_product_lower_set(state),a,b)),anchors);
  Theorem parts=logic_rewrite(logic_and_left(logic_assume(g)),product_member(z,a,b)),cases=logic_and_right(parts);
  ThmBody either=real_application(get_thm(cases)->y,boolean.Or);Symbol h=and(g,either.x);
  Theorem positive=rat_use("rat-positive-product",p,q,bool_implications_conjoin(logic_extract(h,term(less,boolean.False,p)),logic_extract(h,term(less,boolean.False,q))));
  Theorem below=rat_use("rat-less-transitive",term(boolean.Pair,z,boolean.False),term(mul,p,q),bool_implications_conjoin(logic_extract(h,either.x),positive));
  Theorem witness=bool_implications_conjoin(logic_extract(h,anchors),below);
  Symbol ops[]={mul,less};FolFold folds[2];for(unsigned i=0;i<2;++i)fol_fold_begin(folds+i,ops[i]);
  Theorem first=fol_exists_intro(either.y,term(boolean.Pair,p,q),witness);
  fol_fold_end(folds+1);fol_fold_end(folds);
  return logic_or_cases(cases,first,logic_extract(and(g,either.y),either.y));
}
static const ProofRecipe positive_product_exists_recipe={.library=true,.name="real product lower set strict witnesses.v1",.arity=5,.derive_many=positive_product_exists_schema};
static ProductWitness positive_product_witness(Symbol z,Symbol a,Symbol b,Theorem member,Theorem pa,Theorem pb) {
  Symbol p=real_application(get_thm(logic_and_left(pa))->y,sets.In).x,q=real_application(get_thm(logic_and_left(pb))->y,sets.In).x;
  Theorem anchors=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(pa),logic_and_left(pb)),bool_implications_conjoin(logic_and_right(pa),logic_and_right(pb)));
  Symbol args[]={z,a,b,p,q};Theorem law=proof_recipe_apply_many(&positive_product_exists_recipe,args),facts=bool_implications_conjoin(member,anchors);
  return product_witness(bool_implication_transitive(matched(facts,get_thm(law)->x),law));
}
static Theorem product_endpoint_member(Symbol a,Symbol b,Symbol u,Symbol v,Theorem typed,Theorem mu,Theorem mv,Theorem pu,Theorem pv) {
  Theorem facts=bool_implications_conjoin(typed,bool_implications_conjoin(bool_implications_conjoin(mu,mv),bool_implications_conjoin(pu,pv)));
  return real_use("cut-positive-mul-member",term(boolean.Pair,a,b),term(boolean.Pair,u,v),facts);
}
static Theorem product_raise_first(Symbol z,Symbol c,Symbol d,Symbol a,Theorem below,Theorem order,Theorem positive) {
  Symbol mul=require_rational_mul(state);
  Theorem weak=rat_use("rat-less-le",boolean.False,a,positive);
  Theorem scaled=rational_scale_nonnegative(state,c,d,a,order,weak);
  return rat_use("rat-less-le-transitive",term(boolean.Pair,z,term(mul,c,a)),term(mul,d,a),bool_implications_conjoin(below,scaled));
}
static Theorem cut_distribution_schema(Symbol a,Symbol b,Symbol c) {
  Symbol valid=require_dedekind_cut(state),rc=require_rational_cut(state),raw=require_real_product_lower_set(state),sum=require_real_sum_lower_set(state);
  Symbol add=require_rational_add(state),mul=require_rational_mul(state),less=require_rational_less(state),zero=boolean.False,c0=unary(rc,zero);
  Symbol typed_guard=and(unary(valid,a),and(unary(valid,b),unary(valid,c)));
  Symbol positive_guard=and(unary(boolean.Not,set_subset(a,c0)),and(unary(boolean.Not,set_subset(b,c0)),unary(boolean.Not,set_subset(c,c0))));
  Symbol g=and(typed_guard,positive_guard),sets3[]={a,b,c};Theorem typed[3],anchors[3];Symbol anchor[3];
  proof_profile_enter("cut distributivity: positive members");
  for(unsigned i=0;i<3;++i) {
    typed[i]=logic_extract(g,unary(valid,sets3[i]));
    anchors[i]=cut_positive_member(sets3[i],typed[i],logic_extract(g,unary(boolean.Not,set_subset(sets3[i],c0))));
    anchor[i]=real_application(get_thm(logic_and_left(anchors[i]))->y,sets.In).x;
  }
  proof_profile_leave();
  proof_profile_enter("cut distributivity: forward inclusion");
  ScratchMark direction=theory_scratch_mark();
  Symbol ab=term(sum,a,b),ca=term(raw,c,a),cb=term(raw,c,b),left=term(raw,c,ab),right=term(sum,ca,cb);
  Symbol z=set_subset_witness(left,right),h=and(g,set_in(z,left));
  Theorem sum_anchor_member=real_use("cut-add-member",term(boolean.Pair,a,b),term(boolean.Pair,anchor[0],anchor[1]),
    bool_implications_conjoin(typed[0],bool_implications_conjoin(logic_and_left(anchors[0]),logic_and_left(anchors[1]))));
  Theorem sum_anchor_positive=rat_use("rat-positive-add",anchor[0],anchor[1],bool_implications_conjoin(logic_and_right(anchors[0]),logic_and_right(anchors[1])));
  Theorem sum_anchor=bool_implications_conjoin(sum_anchor_member,sum_anchor_positive);
  Theorem input_member=logic_extract(h,set_in(z,left));
  Theorem rational=logic_and_left(logic_rewrite(input_member,product_member(z,c,ab)));
  ProductWitness w=positive_product_witness(z,c,ab,input_member,logic_weaken(h,anchors[2]),logic_weaken(h,sum_anchor));
  Symbol local=h;Theorem members[2],below;
  SumWitness s=sum_eliminate(w.b,a,b,w.second);CutPositiveUpper up[2];Symbol input[]={s.a,s.b};Theorem input_members[]={s.first,s.second};
  for(unsigned i=0;i<2;++i)up[i]=cut_positive_upper(sets3[i],input[i],anchor[i],logic_weaken(local,typed[i]),input_members[i],logic_weaken(local,anchors[i]));
  Theorem bound=rat_use("rat-le-add",term(boolean.Pair,s.a,up[0].value),term(boolean.Pair,s.b,up[1].value),bool_implications_conjoin(up[0].upper,up[1].upper));
  Symbol upper=term(add,up[0].value,up[1].value);
  below=rat_use("rat-less-le-transitive",term(boolean.Pair,w.b,term(add,s.a,s.b)),upper,bool_implications_conjoin(s.below,bound));
  below=rat_use("rat-positive-scale",term(boolean.Pair,w.b,upper),w.a,bool_implications_conjoin(below,w.positive_a));
  below=logic_rewrite(below,proof_congruence(less,rational_equation(state,"rat-mul-comm",w.b,w.a),rational_equation(state,"rat-mul-comm",upper,w.a)));
  below=rat_use("rat-less-transitive",term(boolean.Pair,z,term(mul,w.a,w.b)),term(mul,w.a,upper),bool_implications_conjoin(w.below,below));
  below=logic_rewrite(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-distributive",term(boolean.Pair,w.a,up[0].value),up[1].value)));
  for(unsigned i=0;i<2;++i)members[i]=product_endpoint_member(c,sets3[i],w.a,up[i].value,logic_weaken(local,typed[2]),w.first,up[i].member,w.positive_a,up[i].positive);
  Theorem member=sum_introduce(z,ca,cb,term(mul,w.a,up[0].value),term(mul,w.a,up[1].value),rational,members[0],members[1],below);
  Theorem forward=set_subset_intro(left,right,logic_curry(member));
  forward=theory_scratch_return(direction,forward);

  proof_profile_leave();
  proof_profile_enter("cut distributivity: backward inclusion");
  direction=theory_scratch_mark();
  z=set_subset_witness(right,left);h=and(g,set_in(z,right));s=sum_eliminate(z,ca,cb,logic_extract(h,set_in(z,right)));
  ProductWitness p=positive_product_witness(s.a,c,a,s.first,logic_weaken(h,anchors[2]),logic_weaken(h,anchors[0]));
  ProductWitness q=positive_product_witness(s.b,c,b,s.second,logic_weaken(h,anchors[2]),logic_weaken(h,anchors[1]));
  CutPositiveUpper common=cut_positive_upper(c,p.a,q.a,logic_weaken(h,typed[2]),p.first,bool_implications_conjoin(q.first,q.positive_a));
  Theorem ub=product_raise_first(s.a,p.a,common.value,p.b,p.below,common.upper,p.positive_b);
  Theorem vb=product_raise_first(s.b,q.a,common.value,q.b,q.below,common.other_upper,q.positive_b);
  Symbol cp=term(mul,common.value,p.b),cq=term(mul,common.value,q.b);
  bound=rat_use("rat-less-add",term(boolean.Pair,s.a,cp),term(boolean.Pair,s.b,cq),bool_implications_conjoin(ub,rat_use("rat-less-le",s.b,cq,vb)));
  below=rat_use("rat-less-transitive",term(boolean.Pair,z,term(add,s.a,s.b)),term(add,cp,cq),bool_implications_conjoin(s.below,bound));
  below=logic_rewrite_reverse(below,proof_congruence(less,proof_refl(z),rational_equation(state,"rat-distributive",term(boolean.Pair,common.value,p.b),q.b)));
  Theorem sum_member_fact=real_use("cut-add-member",term(boolean.Pair,a,b),term(boolean.Pair,p.b,q.b),bool_implications_conjoin(logic_weaken(h,typed[0]),bool_implications_conjoin(p.second,q.second)));
  Theorem pos=rat_use("rat-positive-add",p.b,q.b,bool_implications_conjoin(p.positive_b,q.positive_b));
  ProductWitness final={common.value,term(add,p.b,q.b),common.member,sum_member_fact,common.positive,pos,below};
  Theorem backward=set_subset_intro(right,left,logic_curry(product_positive_intro(z,c,ab,final,s.rational,below)));
  backward=theory_scratch_return(direction,backward);
  proof_profile_leave();
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(left,right));
}
static Theorem positive_cut_distributivity(void) {
  proof_profile_enter("cut distributivity: reusable preparation");
  const char *deps[]={"rat-le-add","rat-less-add","rat-less-le","rat-less-le-transitive","rat-less-transitive","rat-positive-scale","rat-positive-product","rat-positive-add","rat-distributive","rat-mul-comm","rat-max-cases","rat-min-absorption","rat-max-comm","to-rat-identity"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_rational_theorem(state,rational_challenge(deps[i]));
  require_real_theorem(state,real_challenge("cut-add-member"));require_real_theorem(state,real_challenge("cut-positive-mul-member"));require_real_theorem(state,real_challenge("cut-max-member"));
  number_set_rational_membership(state);rational_prepare_product_bounds(state);
  proof_recipe_library_template(&positive_product_exists_recipe);
  const ProofRecipe positive_member={.library=true,.name="real positive cut member.v1",.arity=3,.derive=cut_positive_member_schema};
  proof_recipe_library_template(&positive_member);
  proof_profile_leave();
  Symbol ops[]={require_dedekind_cut(state),require_real_sum_lower_set(state),require_real_product_lower_set(state),require_rational_cut(state),require_rational_add(state),require_rational_mul(state),require_rational_less(state),require_rational_le(state),require_rational_max(state),require_rational(state)};
  fol_prove_unary(ops[0]);fol_prove_unary(ops[3]);fol_prove_unary(ops[9]);FolFold folds[10];
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem result=proof_equation(cut_distribution_schema(unary(boolean.P0,X),unary(boolean.P1,X),Y));
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
