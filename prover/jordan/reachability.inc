/* Finite rectilinear reachability, using local append closure. */
static void rectilinear_region_scopes(FolFold opens[4],FolFold folds[12],FolFold coordinate[8],FolFold axis[3],FolFold extra[6],FolFold regions[3]) {
  open_scopes(opens);walk_scopes(folds,coordinate,axis,extra);
  Symbol ops[]={require_rectilinear_joined(topology_state),require_rectilinear_component(topology_state),require_select(topology_state)};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);if(i==2)fol_fold_binder_begin(regions+i,ops[i],2);else fol_fold_begin(regions+i,ops[i]);}
}
static void rectilinear_region_end(FolFold opens[4],FolFold folds[12],FolFold coordinate[8],FolFold axis[3],FolFold extra[6],FolFold regions[3]) {
  for(int i=2;i>=0;--i)fol_fold_end(regions+i);
  walk_end_scopes(folds,coordinate,axis,extra);close_open_scopes(opens);
}
static Theorem rectilinear_region_member(Symbol p,Symbol a,Symbol s) {
  Theorem def=topology_opened(require_rectilinear_component(topology_state),a,s);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(p),def),set_select_membership(p,sel.x,sel.y));
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(p,s)),fol_evaluate(p,sel.y)));
  return topology_chain(result,fol_equal(get_thm(result)->f,term(boolean.And,set_in(p,s),term(require_rectilinear_joined(topology_state),term(boolean.Pair,a,p),s))));
}
static Theorem rectilinear_component_subset(void) {
  FolFold opens[4],folds[12],coordinate[8],axis[3],extra[6],regions[3];rectilinear_region_scopes(opens,folds,coordinate,axis,extra,regions);
  Theorem def=topology_opened(require_rectilinear_component(topology_state),X,Y);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_equation(set_select_subset(sel.x,sel.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(Y)));
  rectilinear_region_end(opens,folds,coordinate,axis,extra,regions);return result;
}
static Theorem rectilinear_component_self(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectilinear-joined-reflexive"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  FolFold opens[4],folds[12],coordinate[8],axis[3],extra[6],regions[3];rectilinear_region_scopes(opens,folds,coordinate,axis,extra,regions);
  Symbol g=term(boolean.And,set_in(X,require_complex_set(topology_state)),set_in(X,Y));Theorem fixed=complex_fixed(X,logic_and_left(logic_assume(g))),member=logic_and_right(logic_assume(g));
  Theorem normalized=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(fixed),Y,false));
  Theorem joined=topology_implication("rectilinear-joined-reflexive",X,Y,normalized);
  Theorem transport=topology_guarded_argument(require_rectilinear_joined(topology_state),logic_eq_congruence(boolean.Pair,fixed,fixed),Y,false);
  joined=logic_eq_rewrite(topology_matched(joined,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(member,joined),rectilinear_region_member(X,X,Y));
  rectilinear_region_end(opens,folds,coordinate,axis,extra,regions);return result;
}
static Theorem rectilinear_region_open(bool outside) {
  require_topology_theorem(topology_state,jordan_challenge("ball-rectilinear-extension"));require_topology_theorem(topology_state,jordan_challenge("rectilinear-component-subset"));require_topology_theorem(topology_state,jordan_challenge("distance-zero"));path_context_prepare();
  FolFold opens[4],folds[12],coordinate[8],axis[3],extra[6],regions[3];rectilinear_region_scopes(opens,folds,coordinate,axis,extra,regions);
  Symbol region=term(require_rectilinear_component(topology_state),X,Y),s=outside?set_difference(Y,region):region,open=require_plane_open(topology_state),ballop=require_plane_ball(topology_state),lt=require_real_less(topology_state),c=require_complex_set(topology_state),g=unary(open,Y);
  Theorem ambient=logic_and_left(logic_rewrite(logic_assume(g),topology_opened(open,Y,Y)));
  Theorem subset=logic_from_truth(g,outside?set_difference_subset(Y,region):topology_truth("rectilinear-component-subset",X,Y)),typed=topology_subset_chain(s,Y,c,subset,ambient);
  OpenGoal goal=open_goal(s);Symbol p=goal.point,h=term(boolean.And,g,set_in(p,s));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),outside?set_difference_membership(p,Y,region):rectilinear_region_member(p,X,Y));
  Theorem ex=open_radius(Y,p,logic_and_left(logic_assume(h)),logic_and_left(parts));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex);
  Symbol ball=term(ballop,p,r),q=set_subset_witness(ball,s),k=term(boolean.And,h,set_in(q,ball));
  Theorem qb=logic_and_right(logic_assume(k)),py=logic_weaken(k,logic_and_left(parts)),contained=logic_weaken(k,logic_and_right(radius));
  Theorem pc=topology_subset_member(p,Y,c,logic_weaken(k,ambient),py);
  Theorem close=logic_rewrite_reverse(logic_weaken(k,logic_and_right(logic_and_left(radius))),proof_congruence(lt,distance_self(p),proof_refl(r)));
  Theorem pb=logic_rewrite_reverse(bool_implications_conjoin(pc,close),ball_membership(p,p,r));
  Theorem qy=topology_subset_member(q,ball,Y,contained,qb),member;Symbol parameters=term(boolean.Pair,term(boolean.Pair,p,r),Y);
  if(!outside) {
    Theorem route=topology_implication("ball-rectilinear-extension",term(boolean.Pair,term(boolean.Pair,X,p),q),parameters,bool_implications_conjoin(logic_weaken(k,logic_and_right(parts)),bool_implications_conjoin(pb,bool_implications_conjoin(qb,contained))));
    member=logic_rewrite_reverse(bool_implications_conjoin(qy,route),rectilinear_region_member(q,X,Y));
  } else {
    Symbol bad=term(boolean.And,k,set_in(q,region));
    Theorem qp=logic_rewrite(logic_and_right(logic_assume(bad)),rectilinear_region_member(q,X,Y));
    Theorem route=topology_implication("ball-rectilinear-extension",term(boolean.Pair,term(boolean.Pair,X,q),p),parameters,bool_implications_conjoin(logic_and_right(qp),bool_implications_conjoin(logic_weaken(bad,qb),bool_implications_conjoin(logic_weaken(bad,pb),logic_weaken(bad,contained)))));
    Theorem reaches=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(bad,py),route),rectilinear_region_member(p,X,Y));
    Theorem absent=topology_negate_after_contradiction(logic_contradiction(reaches,logic_weaken(bad,logic_and_right(parts)),boolean.False));
    member=logic_rewrite_reverse(bool_implications_conjoin(qy,absent),set_difference_membership(q,Y,region));
  }
  Theorem localSubset=set_subset_intro(ball,s,logic_curry(member));
  Theorem local=fol_exists_intro(goal.local,r,bool_implications_conjoin(logic_and_left(radius),localSubset));
  Theorem result=open_finish(goal,typed,local);rectilinear_region_end(opens,folds,coordinate,axis,extra,regions);return result;
}
static Theorem rectilinear_component_open(void){return rectilinear_region_open(false);}
static Theorem rectilinear_component_complement_open(void){return rectilinear_region_open(true);}
static Theorem connected_subset_rectilinear_component(void) {
  const char *deps[]={"rectilinear-component-open","rectilinear-component-complement-open","rectilinear-component-subset","rectilinear-component-self","open-relative","relative-open-restrict"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  (void)connected_separation_side_law(X,Y,X,Y);path_context_prepare();
  FolFold opens[4],folds[12],coordinate[8],axis[3],extra[6],regions[3];rectilinear_region_scopes(opens,folds,coordinate,axis,extra,regions);
  Symbol p=unary(boolean.P0,X),s=unary(boolean.P1,X),component=term(require_rectilinear_component(topology_state),p,Y),rest=set_difference(Y,component),open=require_plane_open(topology_state),connected=require_plane_connected(topology_state),c=require_complex_set(topology_state);
  Symbol g=term(boolean.And,unary(open,Y),term(boolean.And,unary(connected,s),term(boolean.And,set_subset(s,Y),set_in(p,s))));
  Theorem conn=logic_extract(g,unary(connected,s)),sub=logic_extract(g,set_subset(s,Y)),member=logic_extract(g,set_in(p,s)),ambient=logic_extract(g,unary(open,Y));
  Theorem typed=logic_and_left(logic_rewrite(conn,topology_opened(connected,s,s))),pc=topology_subset_member(p,s,c,typed,member),py=topology_subset_member(p,s,Y,sub,member);
  Theorem self=topology_implication("rectilinear-component-self",p,Y,bool_implications_conjoin(pc,py));
  Theorem inclusions[2],relative[2];inclusions[0]=logic_from_truth(g,topology_truth("rectilinear-component-subset",p,Y));
  inclusions[1]=logic_from_truth(g,set_difference_subset(Y,component));Symbol sides[]={component,rest};
  for(unsigned i=0;i<2;++i) {
    Theorem openness=topology_implication(i?"rectilinear-component-complement-open":"rectilinear-component-open",p,Y,ambient);
    relative[i]=topology_implication("open-relative",sides[i],Y,bool_implications_conjoin(openness,inclusions[i]));
  }
  Theorem cover=topology_equal_chain(topology_exact_under(g,set_union_difference(component,Y)),bool_implication_transitive(inclusions[0],set_lattice_selected(true,component,Y)));
  Theorem sep=bool_implications_conjoin(bool_implications_conjoin(relative[0],relative[1]),bool_implications_conjoin(logic_from_truth(g,set_disjoint_difference(component,Y)),cover));
  Theorem result=connected_subset_side(p,s,Y,component,rest,conn,sub,member,self,sep);
  rectilinear_region_end(opens,folds,coordinate,axis,extra,regions);return result;
}
static Theorem open_connected_rectilinear_joined(void) {
  require_topology_theorem(topology_state,jordan_challenge("connected-subset-rectilinear-component"));path_context_prepare();
  FolFold opens[4],folds[12],coordinate[8],axis[3],extra[6],regions[3];rectilinear_region_scopes(opens,folds,coordinate,axis,extra,regions);
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),open=require_plane_open(topology_state),connected=require_plane_connected(topology_state),joined=require_rectilinear_joined(topology_state);
  Symbol g=term(boolean.And,unary(open,Y),term(boolean.And,unary(connected,Y),term(boolean.And,set_in(p,Y),set_in(q,Y))));
  Theorem premise=bool_implications_conjoin(logic_extract(g,unary(open,Y)),bool_implications_conjoin(logic_extract(g,unary(connected,Y)),bool_implications_conjoin(logic_from_truth(g,proof_equation(set_subset_reflexive(Y))),logic_extract(g,set_in(p,Y)))));
  Theorem subset=topology_implication("connected-subset-rectilinear-component",term(boolean.Pair,p,Y),Y,premise);
  Theorem member=topology_subset_member(q,Y,term(require_rectilinear_component(topology_state),p,Y),subset,logic_extract(g,set_in(q,Y)));
  Theorem result=logic_and_right(logic_rewrite(member,rectilinear_region_member(q,p,Y)));
  Theorem alias=topology_chain(topology_opened(joined,term(boolean.Pair,p,q),Y),proof_symm(topology_opened(joined,X,Y)));
  result=logic_rewrite(result,alias);rectilinear_region_end(opens,folds,coordinate,axis,extra,regions);return result;
}
static Theorem open_path_joined_rectilinear(void) {
  const char *deps[]={"connected-subset-rectilinear-component","path-image-connected","curve-endpoints"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));path_context_prepare();
  FolFold paths[8],opens[4],folds[12],coordinate[8],axis[3],extra[6],regions[3];path_scopes(paths);rectilinear_region_scopes(opens,folds,coordinate,axis,extra,regions);
  FolFold startView;fol_unfold_begin(&startView,require_walk_start(topology_state));
  Symbol path=require_path_joined(topology_state),inside=require_path_in(topology_state),joined=require_rectilinear_joined(topology_state),open=require_plane_open(topology_state),p=unary(boolean.P0,X),q=unary(boolean.P1,X);
  Symbol g=term(boolean.And,unary(open,Y),term(path,X,Y));
  Theorem ex=logic_rewrite(logic_and_right(logic_assume(g)),topology_opened(path,X,Y));Symbol f=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),in=logic_and_left(parts),ends=logic_and_right(parts);
  Symbol image=unary(require_curve_image(topology_state),f);
  Theorem connected=topology_implication("path-image-connected",f,Y,in),subset=logic_and_right(logic_rewrite(in,topology_opened(inside,f,Y)));
  Theorem endpoints=logic_from_truth(g,topology_truth("curve-endpoints",f,f));
  Theorem first=fol_eq_rewrite_bounded(logic_and_left(endpoints),topology_guarded_argument(sets.In,logic_and_left(ends),image,false),NULL);
  Theorem last=fol_eq_rewrite_bounded(logic_and_right(endpoints),topology_guarded_argument(sets.In,logic_and_right(ends),image,false),NULL);
  Theorem contained=topology_implication("connected-subset-rectilinear-component",term(boolean.Pair,p,image),Y,bool_implications_conjoin(logic_and_left(logic_assume(g)),bool_implications_conjoin(connected,bool_implications_conjoin(subset,first))));
  Symbol region=term(require_rectilinear_component(topology_state),p,Y);
  Theorem member=topology_subset_member(q,image,region,topology_matched(contained,set_subset(image,region)),topology_matched(last,set_in(q,image)));
  Theorem result=logic_and_right(logic_rewrite(member,rectilinear_region_member(q,p,Y)));
  result=logic_rewrite(result,topology_chain(topology_opened(joined,term(boolean.Pair,p,q),Y),proof_symm(topology_opened(joined,X,Y))));
  fol_fold_end(&startView);rectilinear_region_end(opens,folds,coordinate,axis,extra,regions);path_end(paths);return result;
}
