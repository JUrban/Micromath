/* Universe closure and comparison build on the finitary rank library.
 * Only the existing raw-universe closure axioms are specialized here. */
static Symbol raw_universe(Symbol index){return unary(definition_symbol(state,"universe.RawUniv"),index);}
static Theorem universe_axiom(const char *name,Symbol a,Symbol b,Symbol target) {
  char key[120];int n=snprintf(key,sizeof(key),"axiom.universe.%s",name);
  theory_require(n>0 && (size_t)n<sizeof(key),"universe axiom identifier");
  Theorem ax=lemma_store_lookup(key,NULL);theory_require(ax!=0,"universe closure axiom present");
  Theorem result=proof_equation(proof_instantiate(ax,a,b));
  return proof_trans(result,fol_equal(get_thm(result)->f,target));
}
static Theorem universe_transitive(Symbol index) {
  return universe_axiom("transitive",index,index,transitive(raw_universe(index)));
}
static Theorem universe_upair(Symbol index,Symbol a,Symbol b,Theorem ma,Theorem mb) {
  Symbol u=raw_universe(index),premise=and(set_in(a,u),set_in(b,u)),conclusion=set_in(set_upair(a,b),u);
  Theorem law=universe_axiom("upair",term(boolean.Pair,a,b),index,term(boolean.Impl,premise,conclusion));
  return bool_implication_transitive(bool_implications_conjoin(ma,mb),proof_as_application(law,boolean.Impl,premise,conclusion));
}
static Theorem universe_iunion(Symbol index,Symbol a,Symbol body,Theorem ma,Theorem values) {
  Symbol u=raw_universe(index),every=all_in(a,set_in(body,ctx_lift(u))),premise=and(set_in(a,u),every),conclusion=set_in(set_iunion(a,body),u);
  values=matched(values,every);
  Theorem law=universe_axiom("iunion",term(boolean.Pair,a,body),index,term(boolean.Impl,premise,conclusion));
  return bool_implication_transitive(bool_implications_conjoin(ma,values),proof_as_application(law,boolean.Impl,premise,conclusion));
}
static Theorem universe_bigunion(Symbol index,Symbol a,Theorem ma) {
  Symbol u=raw_universe(index),guard=get_thm(ma)->x,every=all_in(a,set_in(context.Bvar0,ctx_lift(u)));
  Symbol b=fol_witness(every,false),local=and(guard,set_in(b,a));
  Theorem member=set_theory_transitive_member(u,a,b,logic_from_truth(local,universe_transitive(index)),logic_weaken(local,ma),logic_extract(local,set_in(b,a)));
  Theorem values=fol_all_intro(every,logic_curry(member));
  Theorem result=universe_iunion(index,a,context.Bvar0,ma,values);
  return logic_rewrite_reverse(result,proof_congruence(sets.In,set_definition(sets.Bigunion,a,a),proof_refl(u)));
}
static Theorem universe_successor(Symbol index,Symbol a,Theorem ma) {
  Symbol u=raw_universe(index),single=set_singleton(a),both=set_upair(a,single);
  Theorem singleton=universe_upair(index,a,a,ma,ma);
  singleton=logic_rewrite_reverse(singleton,proof_congruence(sets.In,set_definition(sets.Singleton,a,a),proof_refl(u)));
  Theorem pair=universe_upair(index,a,single,ma,singleton);
  Theorem result=universe_bigunion(index,both,pair);
  Theorem expansion=opened(require_successor(state),a,a);
  expansion=proof_trans(expansion,set_definition(sets.Union2,a,single));
  return logic_rewrite_reverse(result,proof_congruence(sets.In,expansion,proof_refl(u)));
}
static Theorem universe_powerset(Symbol index,Symbol a,Theorem ma) {
  Symbol u=raw_universe(index),premise=set_in(a,u),conclusion=set_in(set_powerset(a),u);
  Theorem law=universe_axiom("powerset",index,a,term(boolean.Impl,premise,conclusion));
  return bool_implication_transitive(ma,proof_as_application(law,boolean.Impl,premise,conclusion));
}
static Theorem universe_naturals(void) {
  Symbol u=raw_universe(Y),empty=boolean.False,nonempty=unary(boolean.Not,eq_value(u,empty)),nat=require_natural(state);
  FolFold fold;fol_fold_begin(&fold,nat);
  Symbol predicate=term(boolean.Impl,ctx_lift(nonempty),set_in(context.Bvar0,ctx_lift(u)));
  Symbol ind=definition_require(state,&set_theory_challenge("nat-weak-induction")->recipe),statement=get_thm(opened(ind,predicate,predicate))->f;
  Theorem induction=set_fact("nat-weak-induction",predicate,predicate,statement);ThmBody law=*get_thm(theory_node(statement).definition),premises=*get_thm(theory_node(law.x).definition);
  Theorem regular=apply(logic_from_truth(nonempty,proof_equation(set_regularity(u))),logic_assume(nonempty));
  Symbol a=fol_witness(get_thm(regular)->y,true);Theorem ma=logic_and_left(fol_exists_eliminate(regular));
  Symbol w=set_subset_witness(empty,a),local=and(nonempty,set_in(w,empty));
  Theorem impossible=logic_rewrite(logic_extract(local,set_in(w,empty)),set_empty(w));
  Theorem point=logic_contradiction(impossible,logic_from_truth(local,boolean_tautology(unary(boolean.Not,empty),0,NULL)),set_in(w,a));
  Theorem sub=set_subset_intro(empty,a,logic_curry(point));
  Theorem mp=logic_rewrite(sub,set_powerset_membership(empty,a));
  Theorem power=universe_powerset(Y,a,ma);
  Theorem zero=set_theory_transitive_member(u,set_powerset(a),empty,logic_from_truth(nonempty,universe_transitive(Y)),power,mp);
  Theorem evaluation=proof_trans(ite_round_definition(ctx_let(empty,predicate)),fol_evaluate(empty,predicate));
  Theorem base=proof_equation(zero);base=proof_trans(base,fol_equal(get_thm(base)->f,get_thm(evaluation)->f));base=proof_trans(base,proof_symm(evaluation));
  Symbol n=fol_witness(premises.y,false),at=get_thm(fol_evaluate(n,fol_body(premises.y,false)))->f;
  ThmBody outer=*get_thm(theory_node(at).definition),inner=*get_thm(theory_node(outer.y).definition);
  Symbol guard=and(and(outer.x,inner.x),nonempty);
  Theorem previous=matched(logic_extract(guard,inner.x),term(boolean.Impl,nonempty,set_in(n,u)));
  previous=apply(previous,logic_extract(guard,nonempty));
  Theorem next=universe_successor(Y,n,previous);
  Theorem step=logic_curry(logic_curry(next));
  Theorem all=fol_all_intro(premises.y,logic_from_truth(boolean.True,proof_equation(step)));
  Theorem result=apply(logic_from_truth(boolean.True,induction),bool_implications_conjoin(logic_from_truth(boolean.True,base),all));
  result=matched(fol_all_eliminate(result,X),term(boolean.Impl,unary(nat,X),term(boolean.Impl,nonempty,set_in(X,u))));
  Symbol g=and(unary(nat,X),nonempty);
  result=logic_from_truth(g,logic_close(result));result=apply(apply(result,logic_extract(g,unary(nat,X))),logic_extract(g,nonempty));
  fol_fold_end(&fold);return result;
}

static Theorem universe_recursive_closure(bool hierarchy) {
  Symbol index=Y,u=raw_universe(index),op=hierarchy?require_hierarchy(state):require_rank(state),outer=hierarchy?sets.Powerset:require_successor(state);
  const char *rec_name=hierarchy?"hierarchy-recursion":"rank-recursion";
  Symbol predicate=term(boolean.Impl,set_in(context.Bvar0,ctx_lift(u)),set_in(unary(op,context.Bvar0),ctx_lift(u)));
  Symbol ind=definition_require(state,&set_theory_challenge("membership-induction")->recipe);
  Theorem induction=proof_equation(proof_instantiate(require_set_theory_theorem(state,set_theory_challenge("membership-induction")),predicate,predicate));
  induction=proof_trans(induction,opened(ind,predicate,predicate));
  Theorem progressive_open=opened(require_membership_progressive(state),predicate,predicate);
  Symbol progress=get_thm(progressive_open)->f,all=quant_all(predicate);
  induction=proof_trans(induction,proof_congruence(boolean.Impl,progressive_open,proof_refl(all)));
  Symbol a=fol_witness(progress,false);
  ThmBody step=*get_thm(theory_node(get_thm(fol_evaluate(a,fol_body(progress,false)))->f).definition);
  Symbol ih=step.x,guard=and(ih,set_in(a,u)),body=unary(outer,unary(op,context.Bvar0)),every=all_in(a,set_in(body,ctx_lift(u)));
  Symbol b=fol_witness(every,false),local=and(guard,set_in(b,a));
  Theorem mb=set_theory_transitive_member(u,a,b,logic_from_truth(local,universe_transitive(index)),logic_extract(local,set_in(a,u)),logic_extract(local,set_in(b,a)));
  Theorem smaller=apply(fol_all_eliminate(logic_extract(local,ih),b),logic_extract(local,set_in(b,a)));
  smaller=matched(smaller,term(boolean.Impl,set_in(b,u),set_in(unary(op,b),u)));
  smaller=apply(smaller,mb);
  Theorem member=hierarchy?universe_powerset(index,unary(op,b),smaller):universe_successor(index,unary(op,b),smaller);
  Theorem values=fol_all_intro(every,logic_curry(member));
  member=universe_iunion(index,a,body,logic_extract(guard,set_in(a,u)),values);
  Theorem flatten=set_bigunion_image(a,body);
  member=logic_rewrite_reverse(member,proof_congruence(sets.In,flatten,proof_refl(u)));
  Symbol value=unary(op,a),rhs=set_bigunion(set_image(a,body));
  Theorem recursion=logic_from_truth(guard,rank_fact(rec_name,a,a,eq_value(value,rhs)));
  member=logic_eq_rewrite(member,logic_eq_symmetry(logic_eq_argument(sets.In,recursion,u,false)));
  Theorem point=matched(logic_curry(member),step.y);
  Theorem progressive=fol_all_intro(progress,logic_from_truth(boolean.True,proof_equation(point)));
  Theorem proven=apply(logic_from_truth(boolean.True,induction),progressive);
  return logic_close(matched(fol_all_eliminate(proven,X),term(boolean.Impl,set_in(X,u),set_in(unary(op,X),u))));
}
static Theorem universe_rank(void){return universe_recursive_closure(false);}
static Theorem universe_hierarchy(void){return universe_recursive_closure(true);}

static Theorem ordinal_part_membership(Symbol x,Symbol a) {
  Symbol part=unary(require_ordinal_part(state),a),predicate=O(context.Bvar0);
  Theorem def=fol_equal(part,set_select(a,predicate));
  Theorem result=proof_trans(proof_congruence(sets.In,proof_refl(x),def),select_equation(x,a,predicate));
  return proof_trans(result,fol_equal(get_thm(result)->f,and(set_in(x,a),O(x))));
}
static Theorem universe_rank_membership(void) {
  Symbol u=raw_universe(Y),height=unary(require_universe_height(state),Y),v=hierarchy_of(height),r=rank_of(X);
  Theorem representation=rank_fact("universe-characterization",Y,Y,eq_value(u,v));
  representation=eq_eliminate(proof_as_application(representation,equality_axioms.Eq,u,v));
  Theorem ordinal=logic_from_truth(boolean.True,rank_fact("universe-height",Y,Y,O(height)));
  Symbol claim=eq_value(set_in(X,v),set_in(r,height));
  Theorem law=rank_fact("hierarchy-membership",X,height,term(boolean.Impl,O(height),claim));
  law=logic_close(bool_implication_transitive(ordinal,proof_as_application(law,boolean.Impl,O(height),claim)));
  Theorem membership=eq_eliminate(proof_as_application(law,equality_axioms.Eq,set_in(X,v),set_in(r,height)));
  Theorem part=proof_congruence(sets.In,proof_refl(r),opened(require_universe_height(state),Y,Y));
  part=proof_trans(part,ordinal_part_membership(r,u));
  Theorem ro=rank_fact("rank-ordinal",X,X,O(r));
  part=proof_trans(part,proof_congruence(boolean.And,proof_refl(set_in(r,u)),proof_symm(ro)));
  Symbol atom=set_in(r,u);part=proof_trans(part,boolean_equation(get_thm(part)->f,atom,1,&atom));
  Theorem result=proof_trans(proof_congruence(sets.In,proof_refl(X),representation),membership);
  return eq_introduce(proof_trans(result,part));
}

static Theorem universe_characterization(void) {
  Symbol index=X,u=raw_universe(index),h=unary(require_ordinal_part(state),u),v=hierarchy_of(h),z=set_subset_witness(u,v),guard=set_in(z,u),rz=rank_of(z);
  Theorem law=rank_fact("universe-rank",z,index,term(boolean.Impl,guard,set_in(rz,u)));
  Theorem rank_member=bool_implication_transitive(logic_assume(guard),proof_as_application(law,boolean.Impl,guard,set_in(rz,u)));
  Theorem rank_ordinal=logic_from_truth(guard,rank_fact("rank-ordinal",z,z,O(rz)));
  Theorem in_height=logic_rewrite_reverse(bool_implications_conjoin(rank_member,rank_ordinal),ordinal_part_membership(rz,u));
  Symbol equivalence=eq_value(set_in(z,v),set_in(rz,h));
  Theorem height=logic_from_truth(guard,rank_fact("universe-height",index,index,O(h)));
  law=rank_fact("hierarchy-membership",z,h,term(boolean.Impl,O(h),equivalence));
  Theorem comparison=bool_implication_transitive(height,proof_as_application(law,boolean.Impl,O(h),equivalence));
  Theorem member=logic_eq_rewrite(in_height,logic_eq_symmetry(comparison));
  Theorem forward=set_subset_intro(u,v,logic_from_truth(boolean.True,proof_equation(member)));

  z=set_subset_witness(v,u);guard=set_in(z,v);
  Symbol body=unary(sets.Powerset,hierarchy_of(context.Bvar0)),im=set_image(h,body),union_value=set_bigunion(im);
  Theorem rec=logic_from_truth(guard,rank_fact("hierarchy-recursion",h,h,eq_value(v,union_value)));
  member=logic_eq_rewrite(logic_assume(guard),logic_eq_argument(sets.In,rec,z,true));
  Theorem ex=logic_rewrite(member,union_membership(z,im));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem tp=fol_exists_eliminate(ex);
  ex=logic_rewrite(logic_and_left(tp),set_image_membership(t,h,body));Symbol b=fol_witness(get_thm(ex)->y,true);Theorem bp=fol_exists_eliminate(ex);
  Symbol hb=hierarchy_of(b),phb=set_powerset(hb);bp=matched(bp,and(set_in(b,h),eq_value(t,phb)));
  Theorem mb=logic_and_left(logic_rewrite(logic_and_left(bp),ordinal_part_membership(b,u)));
  law=rank_fact("universe-hierarchy",b,index,term(boolean.Impl,set_in(b,u),set_in(hb,u)));
  Theorem mh=bool_implication_transitive(mb,proof_as_application(law,boolean.Impl,set_in(b,u),set_in(hb,u)));
  Theorem mp=universe_powerset(index,hb,mh);
  member=logic_eq_rewrite(logic_and_right(tp),logic_eq_argument(sets.In,logic_and_right(bp),z,true));
  member=set_theory_transitive_member(u,phb,z,logic_from_truth(guard,universe_transitive(index)),mp,member);
  Theorem backward=set_subset_intro(v,u,logic_from_truth(boolean.True,proof_equation(member)));
  return logic_close(logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(u,v)));
}
static Theorem universe_linearity(void) {
  Symbol a=raw_universe(X),b=raw_universe(Y),ha=unary(require_universe_height(state),X),hb=unary(require_universe_height(state),Y);
  Symbol eq=eq_value(a,b),ab=set_in(a,b),ba=set_in(b,a),tail=term(boolean.Or,ab,ba),goal=term(boolean.Or,eq,tail);
  Theorem oa=logic_from_truth(boolean.True,rank_fact("universe-height",X,X,O(ha))),ob=logic_from_truth(boolean.True,rank_fact("universe-height",Y,Y,O(hb)));
  Symbol premise=and(O(ha),O(hb)),alternatives=term(boolean.Or,set_in(ha,hb),term(boolean.Or,eq_value(ha,hb),set_in(hb,ha)));
  Theorem law=set_fact("ordinal-comparison",ha,hb,term(boolean.Impl,premise,alternatives));
  Theorem cases=bool_implication_transitive(bool_implications_conjoin(oa,ob),proof_as_application(law,boolean.Impl,premise,alternatives));
  Symbol first_guard=and(boolean.True,set_in(ha,hb)),other=term(boolean.Or,eq_value(ha,hb),set_in(hb,ha)),rest_guard=and(boolean.True,other),equal_guard=and(rest_guard,eq_value(ha,hb)),last_guard=and(rest_guard,set_in(hb,ha));
  Theorem results[2];Symbol guards[]={first_guard,last_guard},heights[]={ha,hb},indexes[]={Y,X},from[]={a,b},to[]={b,a};
  for(unsigned i=0;i<2;++i) {
    Symbol g=guards[i],h=heights[i],index=indexes[i],dest=to[i];
    Symbol part=unary(require_ordinal_part(state),dest);
    Theorem member=matched(logic_extract(g,i?set_in(hb,ha):set_in(ha,hb)),set_in(h,part));
    member=logic_and_left(logic_rewrite(member,ordinal_part_membership(h,dest)));
    law=rank_fact("universe-hierarchy",h,index,term(boolean.Impl,set_in(h,dest),set_in(hierarchy_of(h),dest)));
    member=bool_implication_transitive(member,proof_as_application(law,boolean.Impl,set_in(h,dest),set_in(hierarchy_of(h),dest)));
    Theorem char_law=logic_from_truth(g,rank_fact("universe-characterization",i?Y:X,i?Y:X,eq_value(from[i],hierarchy_of(h))));
    member=logic_eq_rewrite(member,logic_eq_symmetry(logic_eq_argument(sets.In,char_law,dest,false)));
    results[i]=logic_or_intro(logic_or_intro(member,i?ab:ba,i!=0),eq,true);
  }
  Theorem same=fol_object_congruence(logic_extract(equal_guard,eq_value(ha,hb)),hierarchy_of(context.Bvar0));
  same=matched(same,eq_value(hierarchy_of(ha),hierarchy_of(hb)));
  Theorem ca=logic_from_truth(equal_guard,rank_fact("universe-characterization",X,X,eq_value(a,hierarchy_of(ha))));
  Theorem cb=logic_from_truth(equal_guard,rank_fact("universe-characterization",Y,Y,eq_value(b,hierarchy_of(hb))));
  same=logic_eq_transitive(logic_eq_transitive(ca,same),logic_eq_symmetry(cb));
  Theorem middle=logic_or_intro(same,tail,false);
  Theorem rest=logic_or_cases(logic_extract(rest_guard,other),middle,results[1]);
  return logic_close(matched(logic_or_cases(cases,results[0],rest),goal));
}
