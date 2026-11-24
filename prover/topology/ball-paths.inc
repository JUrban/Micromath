static Theorem ball_point_coordinates(void) {
  require_topology_theorem(topology_state,jordan_challenge("maximum-strict-upper"));
  FolFold folds[12],extra[6];ball_segment_scopes(folds,extra);
  Symbol c=unary(boolean.P0,Y),r=unary(boolean.P1,Y),g=set_in(X,term(require_plane_ball(topology_state),c,r)),lt=require_real_less(topology_state),max=require_real_max(topology_state);
  Theorem bound=logic_and_right(logic_rewrite(logic_assume(g),ball_membership(X,c,r))),coordinates=distance_coordinates(X,c);
  bound=logic_rewrite(bound,proof_congruence(lt,coordinates,proof_refl(r)));ThmBody parts=topology_application(get_thm(coordinates)->f,max);
  Theorem result=logic_rewrite(bound,maximum_strict_upper(parts.x,parts.y,r));ball_segment_end(folds,extra);return result;
}
static Theorem ball_corner(void) {
  require_topology_theorem(topology_state,jordan_challenge("ball-point-coordinates"));require_topology_theorem(topology_state,jordan_challenge("ball-coordinates"));
  FolFold folds[12],extra[6];ball_segment_scopes(folds,extra);
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),c=unary(boolean.P0,Y),r=unary(boolean.P1,Y),ball=term(require_plane_ball(topology_state),c,r),g=term(boolean.And,set_in(p,ball),set_in(q,ball));
  Theorem first=topology_implication("ball-point-coordinates",p,Y,logic_and_left(logic_assume(g))),second=topology_implication("ball-point-coordinates",q,Y,logic_and_right(logic_assume(g)));
  Theorem bounds=bool_implications_conjoin(logic_and_left(second),logic_and_right(first));
  Symbol coords=term(boolean.Pair,unary(require_complex_real_part(topology_state),q),unary(require_complex_imag_part(topology_state),p));
  Theorem result=logic_rewrite_reverse(bounds,topology_exact_truth(topology_truth("ball-coordinates",coords,Y)));
  ball_segment_end(folds,extra);return result;
}
/* Supply a concrete path once, without repeating existential/body bookkeeping. */
static Theorem path_join_witness_schema(Symbol f,Symbol points,Symbol s) {
  Symbol path=require_path_in(topology_state),apply=require_graph_apply(topology_state),a=unary(boolean.P0,points),b=unary(boolean.P1,points);
  Symbol g=term(boolean.And,term(path,f,s),term(boolean.And,eq_value(term(apply,f,boolean.False),a),eq_value(term(apply,f,boolean.True),b)));
  Theorem def=topology_opened(require_path_joined(topology_state),points,s),result=fol_exists_intro(get_thm(def)->f,f,logic_assume(g));
  return logic_rewrite_reverse(result,def);
}
static Theorem path_join_witness(Symbol f,Symbol points,Symbol s,Theorem premise) {
  const ProofRecipe recipe={.library=true,.name="topology concrete path joining witness.v1",.arity=3,.derive=path_join_witness_schema};
  Theorem law=proof_recipe_apply(&recipe,f,points,s);
  return bool_implication_transitive(topology_matched(premise,get_thm(law)->x),law);
}
static void ball_path_scopes(FolFold folds[12],FolFold coordinate[8],FolFold paths[4]) {
  topology_coordinate_segment_scopes(folds,coordinate);
  Symbol ops[]={require_path_joined(topology_state),require_path_in(topology_state),require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(paths+i,ops[i]);}
}
static void ball_path_end(FolFold folds[12],FolFold coordinate[8],FolFold paths[4]) {
  for(int i=3;i>=0;--i)fol_fold_end(paths+i);
  topology_coordinate_segment_end(folds,coordinate);
}
static Theorem ball_path_joined(void) {
  const char *deps[]={"ball-corner","horizontal-path-ball","vertical-path-ball","horizontal-segment-endpoints","vertical-segment-endpoints","path-joined-transitive"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *cdeps[]={"cpx-pair-roundtrip","cpx-normalize","cpx-set-membership"};
  for(unsigned i=0;i<3;++i)require_complex_theorem(topology_state,complex_challenge(cdeps[i]));
  path_context_prepare();
  FolFold folds[12],coordinate[8],paths[4];ball_path_scopes(folds,coordinate,paths);
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),c=unary(boolean.P0,Y),r=unary(boolean.P1,Y),ball=term(require_plane_ball(topology_state),c,r),pair=require_complex_pair(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),g=term(boolean.And,set_in(p,ball),set_in(q,ball));
  Symbol rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),corner=term(pair,rq,ip),endpoints[]={p,q};
  Theorem members[]={logic_and_left(logic_assume(g)),logic_and_right(logic_assume(g))},roundtrip[2],normal_members[2];
  for(unsigned i=0;i<2;++i){
    Theorem typed=logic_and_left(logic_rewrite(members[i],ball_membership(endpoints[i],c,r)));
    roundtrip[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",endpoints[i],endpoints[i])),complex_fixed(endpoints[i],typed));
    normal_members[i]=logic_eq_rewrite(members[i],topology_guarded_argument(sets.In,logic_eq_symmetry(roundtrip[i]),ball,false));
  }
  Theorem middle=topology_implication("ball-corner",X,Y,logic_assume(g)),joined[2];
  Symbol coords[]={term(boolean.Pair,rp,rq),term(boolean.Pair,ip,iq)},fixed[]={ip,rq},starts[]={p,corner},ends[]={corner,q};
  for(unsigned i=0;i<2;++i){
    Symbol curve=term(i?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),coords[i],fixed[i]);
    Theorem path=topology_implication(i?"vertical-path-ball":"horizontal-path-ball",coords[i],term(boolean.Pair,fixed[i],Y),bool_implications_conjoin(i?middle:normal_members[0],i?normal_members[1]:middle));
    Theorem values=logic_from_truth(g,topology_truth(i?"vertical-segment-endpoints":"horizontal-segment-endpoints",coords[i],fixed[i]));
    Theorem first=logic_and_left(values),last=logic_and_right(values);
    if(i)last=topology_equal_chain(last,roundtrip[1]);else first=topology_equal_chain(first,roundtrip[0]);
    joined[i]=path_join_witness(curve,term(boolean.Pair,starts[i],ends[i]),ball,bool_implications_conjoin(path,bool_implications_conjoin(first,last)));
  }
  Theorem result=topology_implication("path-joined-transitive",term(boolean.Pair,term(boolean.Pair,p,corner),q),ball,bool_implications_conjoin(joined[0],joined[1]));
  /* Pair need not be onto: only the endpoint projections of X are used. */
  Theorem alias=topology_chain(topology_opened(require_path_joined(topology_state),term(boolean.Pair,p,q),ball),proof_symm(topology_opened(require_path_joined(topology_state),X,ball)));
  result=logic_rewrite(result,alias);ball_path_end(folds,coordinate,paths);return result;
}
static Theorem ball_path_connected(void) {
  require_topology_theorem(topology_state,jordan_challenge("ball-path-joined"));path_context_prepare();
  FolFold folds[8],extra[2];path_scopes(folds);Symbol pc=require_path_connected(topology_state),ballop=require_plane_ball(topology_state),ops[]={pc,ballop};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol ball=term(ballop,X,Y);Theorem def=topology_opened(pc,ball,ball);Symbol every=topology_application(get_thm(def)->f,boolean.And).y,points=fol_witness(every,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(points,fol_body(every,false)))->f,boolean.Impl);Symbol g=term(boolean.And,boolean.True,at.x);
  Theorem joined=topology_implication("ball-path-joined",points,term(boolean.Pair,X,Y),logic_extract(g,at.x));
  Theorem all=fol_all_intro(every,logic_curry(joined));
  Theorem ball_def=topology_opened(ballop,X,Y);ThmBody selection=topology_application(get_thm(ball_def)->f,require_select(topology_state));
  Theorem typed=topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(ball_def),proof_refl(selection.x)));
  Theorem result=topology_chain(logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,typed),all)),proof_symm(def));
  fol_fold_end(extra+1);fol_fold_end(extra);path_end(folds);return result;
}
static Theorem ball_connected(void) {
  require_topology_theorem(topology_state,jordan_challenge("ball-path-connected"));require_topology_theorem(topology_state,jordan_challenge("path-connected"));
  Symbol ball=term(require_plane_ball(topology_state),X,Y);
  return logic_close(topology_implication("path-connected",ball,ball,logic_from_truth(boolean.True,topology_truth("ball-path-connected",X,Y))));
}

static Theorem path_component_open(void) {
  const char *deps[]={"ball-path-joined","path-joined-subset","path-joined-transitive","path-component-subset","distance-zero"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  path_context_prepare();
  FolFold opens[4],paths[8],component_fold;open_scopes(opens);path_scopes(paths);
  Symbol component=require_path_component(topology_state);proof_recipes_add_constructor(component);fol_fold_begin(&component_fold,component);
  Symbol open=require_plane_open(topology_state),ballop=require_plane_ball(topology_state),lt=require_real_less(topology_state),c=require_complex_set(topology_state),s=term(component,X,Y),g=unary(open,Y);
  Theorem ambient=logic_and_left(logic_rewrite(logic_assume(g),topology_opened(open,Y,Y))),subset=logic_from_truth(g,topology_truth("path-component-subset",X,Y));
  Theorem typed=topology_subset_chain(s,Y,c,subset,ambient);
  OpenGoal goal=open_goal(s);Symbol p=goal.point,h=term(boolean.And,g,set_in(p,s));
  Theorem pm=logic_rewrite(logic_extract(h,set_in(p,s)),topology_component_member(p,X,Y));
  Theorem ex=open_radius(Y,p,logic_extract(h,g),logic_and_left(pm));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex);
  Symbol ball=term(ballop,p,r),q=set_subset_witness(ball,s),k=term(boolean.And,h,set_in(q,ball));
  Theorem qp=logic_extract(k,set_in(q,ball)),py=logic_weaken(k,logic_and_left(pm));
  Theorem pc=topology_subset_member(p,Y,c,logic_weaken(k,ambient),py);
  Theorem close=logic_rewrite_reverse(logic_weaken(k,logic_and_right(logic_and_left(radius))),proof_congruence(lt,distance_self(p),proof_refl(r)));
  Theorem pb=logic_rewrite_reverse(bool_implications_conjoin(pc,close),ball_membership(p,p,r));
  Theorem joined=topology_implication("ball-path-joined",term(boolean.Pair,p,q),term(boolean.Pair,p,r),bool_implications_conjoin(pb,qp));
  joined=topology_implication("path-joined-subset",term(boolean.Pair,p,q),term(boolean.Pair,ball,Y),bool_implications_conjoin(joined,logic_weaken(k,logic_and_right(radius))));
  joined=topology_implication("path-joined-transitive",term(boolean.Pair,term(boolean.Pair,X,p),q),Y,bool_implications_conjoin(logic_weaken(k,logic_and_right(pm)),joined));
  Theorem qy=topology_subset_member(q,ball,Y,logic_weaken(k,logic_and_right(radius)),qp);
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(qy,joined),topology_component_member(q,X,Y));
  Theorem contained=set_subset_intro(ball,s,logic_curry(member));
  Theorem local=fol_exists_intro(goal.local,r,bool_implications_conjoin(logic_and_left(radius),contained));
  Theorem result=open_finish(goal,typed,local);
  fol_fold_end(&component_fold);path_end(paths);close_open_scopes(opens);return result;
}
