/* Descendant interfaces for recursion on set-coded structures.  Constructor
 * children need not be immediate members of their encoding. */
static Theorem tc_fact(Symbol guard,const char *name,Symbol a,Symbol b) {
  return logic_from_truth(guard,property(name,a,b));
}
static Theorem tc_subset_at(Theorem subset,Theorem member,Symbol x,Symbol a,Symbol b) {
  return logic_apply(bool_implication_transitive(subset,set_subset_eliminate(x,a,b)),member);
}
static Theorem tc_root(Symbol guard,Symbol x) {
  return tc_subset_at(tc_fact(guard,"tc-contains",successor(x),Y),
    logic_from_truth(guard,self_successor(x)),x,successor(x),closure(successor(x)));
}
static Theorem tc_rooted_below(Symbol x,Symbol a,Theorem trans,Theorem member) {
  Symbol g=get_thm(member)->x;
  Theorem below=transitive_subset(a,x,trans,member);
  Theorem single=bool_implication_transitive(member,set_singleton_subset_member(x,a));
  Theorem contains=bool_implication_transitive(bool_implications_conjoin(below,single),set_union_subset(x,set_singleton(x),a));
  return apply_match(tc_fact(g,"tc-least",successor(x),a),bool_implications_conjoin(contains,trans));
}
static Theorem tc_members(void) {
  Symbol body=closure(successor(context.Bvar0)),u=term(sets.Iunion,X,body),tc=closure(X);
  /* Membership in the union returns an actual member and its rooted closure. */
  Symbol z=set_subset_witness(set_bigunion(u),u),g=set_in(z,set_bigunion(u));
  Theorem outer=logic_rewrite(logic_assume(g),union_membership(z,u));
  Symbol y=fol_witness(get_thm(outer)->y,true);outer=fol_exists_eliminate(outer);
  Theorem origin=logic_rewrite(logic_and_left(outer),set_iunion_membership(y,X,body));
  Symbol x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  origin=match(origin,and(set_in(x,X),set_in(y,closure(successor(x)))));
  Theorem value=transitive_member(closure(successor(x)),y,z,
    tc_fact(g,"tc-transitive",successor(x),Y),logic_and_right(origin),logic_and_right(outer));
  Theorem target=set_iunion_membership(z,X,body);
  value=fol_exists_intro(get_thm(target)->f,x,bool_implications_conjoin(logic_and_left(origin),value));
  value=logic_rewrite_reverse(value,target);
  Theorem trans=logic_close(set_subset_intro(set_bigunion(u),u,logic_from_truth(boolean.True,proof_equation(value))));
  z=set_subset_witness(X,u);g=set_in(z,X);target=set_iunion_membership(z,X,body);
  value=fol_exists_intro(get_thm(target)->f,z,bool_implications_conjoin(logic_assume(g),tc_root(g,z)));
  value=logic_rewrite_reverse(value,target);
  Theorem contains=logic_close(set_subset_intro(X,u,logic_from_truth(boolean.True,proof_equation(value))));
  Theorem forward=apply_match(tc_fact(boolean.True,"tc-least",X,u),
    bool_implications_conjoin(logic_from_truth(boolean.True,contains),logic_from_truth(boolean.True,trans)));
  z=set_subset_witness(u,tc);g=set_in(z,u);
  origin=logic_rewrite(logic_assume(g),set_iunion_membership(z,X,body));
  x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  origin=match(origin,and(set_in(x,X),set_in(z,closure(successor(x)))));
  Theorem in_tc=tc_subset_at(tc_fact(g,"tc-contains",X,Y),logic_and_left(origin),x,X,tc);
  Theorem bound=tc_rooted_below(x,tc,tc_fact(g,"tc-transitive",X,Y),in_tc);
  value=tc_subset_at(bound,logic_and_right(origin),z,closure(successor(x)),tc);
  Theorem back=set_subset_intro(u,tc,logic_from_truth(boolean.True,proof_equation(value)));
  return logic_close(logic_rewrite(bool_implications_conjoin(forward,back),set_extensionality(tc,u)));
}
static Theorem tc_successor(void) {
  Symbol tc=closure(X),u=set_union2(tc,set_singleton(X)),rooted=closure(successor(X));
  Symbol z=set_subset_witness(set_bigunion(u),u),g=set_in(z,set_bigunion(u));
  Theorem outer=logic_rewrite(logic_assume(g),union_membership(z,u));
  Symbol y=fol_witness(get_thm(outer)->y,true);outer=fol_exists_eliminate(outer);
  Theorem cases=logic_rewrite(logic_and_left(outer),set_union2_membership(y,tc,set_singleton(X)));
  Symbol a=set_in(y,tc),b=set_in(y,set_singleton(X)),ga=and(g,a),gb=and(g,b);
  Theorem first=transitive_member(tc,y,z,tc_fact(ga,"tc-transitive",X,Y),logic_extract(ga,a),logic_weaken(ga,logic_and_right(outer)));
  Theorem equality=logic_rewrite(logic_extract(gb,b),set_singleton_membership(y,X));
  Theorem second=logic_eq_rewrite(logic_weaken(gb,logic_and_right(outer)),logic_eq_argument(sets.In,equality,z,true));
  second=tc_subset_at(tc_fact(gb,"tc-contains",X,Y),second,z,X,tc);
  Theorem value=logic_or_cases(cases,first,second);
  value=logic_rewrite_reverse(logic_or_intro(value,set_in(z,set_singleton(X)),false),set_union2_membership(z,tc,set_singleton(X)));
  Theorem trans=logic_close(set_subset_intro(set_bigunion(u),u,logic_from_truth(boolean.True,proof_equation(value))));
  Theorem contains=bool_implication_transitive(tc_fact(boolean.True,"tc-contains",X,Y),set_union_monotone(X,tc,set_singleton(X)));
  Theorem forward=apply_match(tc_fact(boolean.True,"tc-least",successor(X),u),bool_implications_conjoin(contains,logic_from_truth(boolean.True,trans)));
  z=set_subset_witness(X,successor(X));
  Theorem inclusion=set_subset_intro(X,successor(X),logic_from_truth(boolean.True,proof_equation(successor_left(X,z,logic_assume(set_in(z,X))))));
  Theorem old=apply_match(tc_fact(boolean.True,"tc-monotone",X,successor(X)),inclusion);
  Theorem single=bool_implication_transitive(tc_root(boolean.True,X),set_singleton_subset_member(X,rooted));
  Theorem back=bool_implication_transitive(bool_implications_conjoin(old,single),set_union_subset(tc,set_singleton(X),rooted));
  return logic_close(logic_rewrite(bool_implications_conjoin(forward,back),set_extensionality(rooted,u)));
}
/* Strengthen P(x) to P on the rooted closure of x. Immediate-member
 * induction then supplies exactly all strict descendants at the next step. */
static Theorem tc_induction_step(Symbol guard,Symbol x,Theorem smaller,void *data) {
  Symbol progressive=*(Symbol *)data,all=all_in(closure(x),X),z=fol_witness(all,false),g=and(guard,set_in(z,closure(x)));
  Theorem decomposition=tc_fact(g,"tc-members",x,Y);
  Theorem member=logic_eq_rewrite(logic_extract(g,set_in(z,closure(x))),logic_eq_argument(sets.In,decomposition,z,true));
  Symbol body=closure(successor(context.Bvar0));
  member=logic_rewrite(member,set_iunion_membership(z,x,body));
  Symbol y=fol_witness(get_thm(member)->y,true);member=fol_exists_eliminate(member);
  member=match(member,and(set_in(y,x),set_in(z,closure(successor(y)))));
  Theorem ih=apply_match(fol_all_eliminate(logic_weaken(g,smaller),y),logic_and_left(member));
  ih=match(ih,all_in(closure(successor(y)),X));
  Theorem pz=apply_match(fol_all_eliminate(ih,z),logic_and_right(member));
  Theorem descendants=fol_all_intro(all,logic_curry(pz));
  Theorem px=apply_match(fol_all_eliminate(logic_extract(guard,progressive),x),descendants);
  Theorem joined=proof_equation(set_all_insert(closure(x),x,X));
  Theorem evaluation=proof_trans(ite_round_definition(ctx_let(x,X)),fol_evaluate(x,X));
  px=logic_rewrite_reverse(match(px,get_thm(evaluation)->f),evaluation);
  Theorem whole=match(bool_implications_conjoin(descendants,px),get_thm(joined)->f);
  whole=logic_rewrite_reverse(whole,joined);
  Theorem root=tc_fact(guard,"tc-successor",x,Y);
  Symbol b=context.Bvar0,predicate=all_in(b,ctx_comp(X,ctx_keep(context.Tail)));
  Theorem moved=fol_predicate_congruence(root,predicate);
  whole=match(whole,app(get_thm(moved)->y,equality_axioms.Eq).y);
  return logic_eq_rewrite(whole,logic_eq_symmetry(moved));
}
static Theorem tc_induction(void) {
  ThmBody target=app(statement("tc-induction"),boolean.Impl);Symbol g=target.x;
  Symbol predicate=all_in(closure(successor(context.Bvar0)),ctx_comp(X,ctx_keep(context.Tail)));
  Theorem stronger=induct(g,predicate,tc_induction_step,&g);
  Symbol x=fol_witness(target.y,false);
  Theorem all=match(fol_all_eliminate(stronger,x),all_in(closure(successor(x)),X));
  Theorem result=apply_match(fol_all_eliminate(all,x),tc_root(g,x));
  return fol_all_intro(target.y,result);
}

static Theorem tc_singleton(void) {
  Theorem t=property("tc-members",set_singleton(X),Y);
  t=proof_equation(t);ThmBody eq=app(get_thm(t)->f,equality_axioms.Eq);
  t=eq_eliminate(proof_as_application(t,equality_axioms.Eq,eq.x,eq.y));
  Symbol body=closure(successor(context.Bvar0));
  Theorem step=proof_equation(set_iunion_singleton(X,body));
  t=proof_trans(t,step);t=proof_trans(t,fol_value(X,body));
  Theorem result=proof_equation(eq_introduce(t));
  return proof_trans(result,fol_equal(get_thm(result)->f,statement("tc-singleton")));
}

static Theorem kuratowski_descendants(void) {
  Symbol ab=set_upair(X,Y),code=set_upair(set_singleton(X),ab),tc=closure(code);
  Theorem inside=tc_subset_at(tc_fact(boolean.True,"tc-contains",code,Y),
    logic_from_truth(boolean.True,pair_contains(set_singleton(X),ab,true)),ab,code,tc);
  Theorem trans=tc_fact(boolean.True,"tc-transitive",code,Y);
  Theorem left=transitive_member(tc,ab,X,trans,inside,
    logic_from_truth(boolean.True,pair_contains(X,Y,false)));
  Theorem right=transitive_member(tc,ab,Y,trans,inside,
    logic_from_truth(boolean.True,pair_contains(X,Y,true)));
  return logic_close(bool_implications_conjoin(left,right));
}
