static void component_open_scopes(FolFold opens[4],FolFold paths[8],FolFold extra[5]) {
  open_scopes(opens);path_scopes(paths);
  Symbol ops[]={require_path_component(topology_state),require_select(topology_state),require_intersection(topology_state),require_plane_open_in(topology_state),sets.Disjoint};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
static void component_open_end(FolFold opens[4],FolFold paths[8],FolFold extra[5]) {
  for(int i=4;i>=0;--i)fol_fold_end(extra+i);
  path_end(paths);close_open_scopes(opens);
}
static Theorem path_component_outside(void) {
  const char *deps[]={"path-joined-symmetric","path-joined-transitive","path-joined-endpoints"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  path_context_prepare();FolFold opens[4],paths[8],extra[5];component_open_scopes(opens,paths,extra);
  Symbol a=unary(boolean.P0,X),p=unary(boolean.P1,X),component=require_path_component(topology_state),first=term(component,a,Y),second=term(component,p,Y),rest=set_difference(Y,first),g=unary(boolean.Not,set_in(p,first)),q=set_subset_witness(second,rest),h=term(boolean.And,g,set_in(q,second));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(q,second)),topology_component_member(q,p,Y));
  Symbol k=term(boolean.And,h,set_in(q,first));Theorem at=logic_rewrite(logic_extract(k,set_in(q,first)),topology_component_member(q,a,Y));
  Theorem reverse=topology_implication("path-joined-symmetric",term(boolean.Pair,p,q),Y,logic_weaken(k,logic_and_right(parts)));
  Theorem join=topology_implication("path-joined-transitive",term(boolean.Pair,term(boolean.Pair,a,q),p),Y,bool_implications_conjoin(logic_and_right(at),reverse));
  Theorem py=logic_and_left(topology_implication("path-joined-endpoints",term(boolean.Pair,p,q),Y,logic_weaken(k,logic_and_right(parts))));
  Theorem inside=logic_rewrite_reverse(bool_implications_conjoin(py,join),topology_component_member(p,a,Y));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(inside,logic_extract(k,g),boolean.False));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),absent),set_difference_membership(q,Y,first));
  Theorem result=set_subset_intro(second,rest,logic_curry(member));component_open_end(opens,paths,extra);return result;
}
static Theorem path_component_complement_open(void) {
  const char *deps[]={"path-component-outside","path-component-open","path-component-self"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  path_context_prepare();FolFold opens[4],paths[8],extra[5];component_open_scopes(opens,paths,extra);
  Symbol open=require_plane_open(topology_state),component=require_path_component(topology_state),first=term(component,X,Y),rest=set_difference(Y,first),g=unary(open,Y),c=require_complex_set(topology_state);
  Theorem ambient=logic_and_left(logic_rewrite(logic_assume(g),topology_opened(open,Y,Y)));
  Theorem subset=logic_from_truth(g,set_difference_subset(Y,first)),typed=topology_subset_chain(rest,Y,c,subset,ambient);
  OpenGoal goal=open_goal(rest);Symbol p=goal.point,h=term(boolean.And,g,set_in(p,rest)),second=term(component,p,Y);
  Theorem parts=logic_rewrite(logic_extract(h,set_in(p,rest)),set_difference_membership(p,Y,first));
  Theorem pc=topology_subset_member(p,Y,c,logic_weaken(h,ambient),logic_and_left(parts));
  Theorem self=topology_implication("path-component-self",p,Y,bool_implications_conjoin(pc,logic_and_left(parts)));
  Theorem small_open=topology_implication("path-component-open",p,Y,logic_extract(h,g));
  Theorem contained=topology_implication("path-component-outside",term(boolean.Pair,X,p),Y,logic_and_right(parts));
  Theorem local=open_radius_enlarge(second,p,rest,goal.local,small_open,self,contained);
  Theorem result=open_finish(goal,typed,local);component_open_end(opens,paths,extra);return result;
}
/* A connected set meeting one side of a separation equals that side.
   Keep this schema independent of the kind of reachability used by callers. */
static Theorem connected_separation_side_schema(const Symbol *v) {
  FolFold opens[4],folds[3];open_scopes(opens);
  Symbol ops[]={require_plane_open_in(topology_state),require_intersection(topology_state),sets.Disjoint};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol s=v[0],a=v[1],b=v[2],p=v[3],conn=unary(require_plane_connected(topology_state),s),sep=topology_separation(a,b,s),member=set_in(p,a);
  Symbol g=term(boolean.And,conn,term(boolean.And,sep,member)),ea=eq_value(a,boolean.False),eb=eq_value(b,boolean.False);
  Theorem connection=logic_and_left(logic_assume(g)),rest=logic_and_right(logic_assume(g)),separated=logic_and_left(rest),inside=logic_and_right(rest);
  Theorem cases=connected_no_separation(s,a,b,connection,separated);
  Symbol left=term(boolean.And,g,ea),right=term(boolean.And,g,eb);
  Theorem empty=logic_eq_rewrite(logic_weaken(left,inside),topology_guarded_argument(sets.In,logic_and_right(logic_assume(left)),p,true));
  Theorem falsehood=logic_rewrite(empty,set_empty(p));
  Theorem impossible=logic_contradiction(falsehood,logic_from_truth(left,boolean_tautology(unary(boolean.Not,boolean.False),0,NULL)),eq_value(s,a));
  Theorem cover=logic_and_right(logic_and_right(logic_weaken(right,separated)));
  Theorem reduction=topology_equal_chain(topology_guarded_argument(sets.Union2,logic_and_right(logic_assume(right)),a,true),topology_exact_under(right,set_union_empty_right(a)));
  Theorem equality=topology_equal_chain(logic_eq_symmetry(cover),reduction);
  Theorem result=logic_or_cases(cases,impossible,equality);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  close_open_scopes(opens);return result;
}
static Theorem connected_separation_side_law(Symbol s,Symbol a,Symbol b,Symbol p) {
  const ProofRecipe recipe={.library=true,.name="topology connected separation occupied side.v1",.arity=4,.derive_many=connected_separation_side_schema};
  Symbol v[]={s,a,b,p};return proof_recipe_apply_many(&recipe,v);
}
static Theorem connected_subset_side(Symbol p,Symbol s,Symbol ambient,Symbol side,Symbol other,Theorem conn,Theorem sub,Theorem member,Theorem self,Theorem sep) {
  Symbol g=get_thm(conn)->x;
  sep=separation_restrict(side,other,ambient,s,sep,sub);
  Symbol a=set_intersect2(side,s),b=set_intersect2(other,s);
  Theorem inA=logic_rewrite_reverse(bool_implications_conjoin(self,member),set_intersection_membership(p,side,s));
  Theorem law=connected_separation_side_law(s,a,b,p);
  Theorem equality=bool_implication_transitive(topology_matched(bool_implications_conjoin(conn,bool_implications_conjoin(sep,inA)),get_thm(law)->x),law);
  Theorem contains=logic_from_truth(g,topology_chain(intersection_right_subset(s,side),proof_congruence(sets.Subset,set_lattice_commutative(false,s,side),proof_refl(side))));
  return logic_eq_rewrite(contains,topology_guarded_argument(sets.Subset,logic_eq_symmetry(equality),side,false));
}
static Theorem connected_subset_component(void) {
  const char *deps[]={"path-component-open","path-component-complement-open","path-component-subset","path-component-self","open-relative","relative-open-restrict"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  (void)connected_separation_side_law(X,Y,X,Y);
  path_context_prepare();FolFold opens[4],paths[8],extra[5];component_open_scopes(opens,paths,extra);
  Symbol p=unary(boolean.P0,X),s=unary(boolean.P1,X),component=term(require_path_component(topology_state),p,Y),rest=set_difference(Y,component),open=require_plane_open(topology_state),connected=require_plane_connected(topology_state),c=require_complex_set(topology_state);
  Symbol g=term(boolean.And,unary(open,Y),term(boolean.And,unary(connected,s),term(boolean.And,set_subset(s,Y),set_in(p,s))));
  Theorem conn=logic_extract(g,unary(connected,s)),sub=logic_extract(g,set_subset(s,Y)),member=logic_extract(g,set_in(p,s)),ambient=logic_extract(g,unary(open,Y));
  Theorem typed=logic_and_left(logic_rewrite(conn,topology_opened(connected,s,s))),pc=topology_subset_member(p,s,c,typed,member),py=topology_subset_member(p,s,Y,sub,member);
  Theorem self=topology_implication("path-component-self",p,Y,bool_implications_conjoin(pc,py));
  Theorem inclusions[2],relative[2];inclusions[0]=logic_from_truth(g,topology_truth("path-component-subset",p,Y));
  inclusions[1]=logic_from_truth(g,set_difference_subset(Y,component));
  Symbol sides[]={component,rest};
  for(unsigned i=0;i<2;++i){
    Theorem openness=topology_implication(i?"path-component-complement-open":"path-component-open",p,Y,ambient);
    relative[i]=topology_implication("open-relative",sides[i],Y,bool_implications_conjoin(openness,inclusions[i]));
  }
  Theorem cover=topology_equal_chain(topology_exact_under(g,set_union_difference(component,Y)),bool_implication_transitive(inclusions[0],set_lattice_selected(true,component,Y)));
  Theorem sep=bool_implications_conjoin(bool_implications_conjoin(relative[0],relative[1]),bool_implications_conjoin(logic_from_truth(g,set_disjoint_difference(component,Y)),cover));
  Theorem result=connected_subset_side(p,s,Y,component,rest,conn,sub,member,self,sep);
  component_open_end(opens,paths,extra);return result;
}
static Theorem open_connected_path_connected(void) {
  require_topology_theorem(topology_state,jordan_challenge("connected-subset-component"));path_context_prepare();
  FolFold opens[4],paths[8],extra[5],pcfold;component_open_scopes(opens,paths,extra);
  Symbol pc=require_path_connected(topology_state),connected=require_plane_connected(topology_state),g=term(boolean.And,unary(require_plane_open(topology_state),X),unary(connected,X));proof_recipes_add_constructor(pc);fol_fold_begin(&pcfold,pc);
  Theorem def=topology_opened(pc,X,X);Symbol every=topology_application(get_thm(def)->f,boolean.And).y,points=fol_witness(every,false),p=unary(boolean.P0,points),q=unary(boolean.P1,points);
  ThmBody at=topology_application(get_thm(fol_evaluate(points,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem premise=bool_implications_conjoin(logic_extract(h,unary(require_plane_open(topology_state),X)),bool_implications_conjoin(logic_extract(h,unary(connected,X)),bool_implications_conjoin(logic_from_truth(h,proof_equation(set_subset_reflexive(X))),logic_extract(h,set_in(p,X)))));
  Theorem subset=topology_implication("connected-subset-component",term(boolean.Pair,p,X),X,premise),member=topology_subset_member(q,X,term(require_path_component(topology_state),p,X),subset,logic_extract(h,set_in(q,X)));
  Theorem joined=logic_and_right(logic_rewrite(member,topology_component_member(q,p,X)));
  Theorem alias=topology_chain(topology_opened(require_path_joined(topology_state),term(boolean.Pair,p,q),X),proof_symm(topology_opened(require_path_joined(topology_state),points,X)));
  joined=logic_rewrite(joined,alias);
  Theorem all=fol_all_intro(every,logic_curry(joined)),typed=logic_and_left(logic_rewrite(logic_and_right(logic_assume(g)),topology_opened(connected,X,X)));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(typed,all),def);
  fol_fold_end(&pcfold);component_open_end(opens,paths,extra);return result;
}

Theorem topology_connected_subset_side(Symbol p,Symbol s,Symbol ambient,Symbol side,Symbol other,Theorem conn,Theorem sub,Theorem member,Theorem self,Theorem sep) {
  return connected_subset_side(p,s,ambient,side,other,conn,sub,member,self,sep);
}
