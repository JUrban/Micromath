/* This stronger path version needs no openness of the ambient set. */
static Theorem path_connected_subset_component(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-joined-subset"));path_context_prepare();
  FolFold folds[8],extra[2];path_scopes(folds);
  Symbol pc=require_path_connected(topology_state),component=require_path_component(topology_state),ops[]={pc,component};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol p=boolean.P0,a=boolean.P1,target=term(component,p,Y),g=term(boolean.And,unary(pc,a),term(boolean.And,set_subset(a,Y),set_in(p,a))),q=set_subset_witness(a,target),h=term(boolean.And,g,set_in(q,a));
  Theorem given=logic_assume(g),parts=logic_rewrite(logic_and_left(given),topology_opened(pc,a,a)),rest=logic_and_right(given);
  Theorem every=fol_all_eliminate(logic_weaken(h,logic_and_right(parts)),term(boolean.Pair,p,q));
  Theorem joined=logic_apply(every,topology_matched(bool_implications_conjoin(logic_weaken(h,logic_and_right(rest)),logic_and_right(logic_assume(h))),topology_application(get_thm(every)->y,boolean.Impl).x));
  Theorem inclusion=logic_weaken(h,logic_and_left(rest));
  joined=topology_implication("path-joined-subset",term(boolean.Pair,p,q),term(boolean.Pair,a,Y),bool_implications_conjoin(joined,inclusion));
  Theorem member=topology_subset_member(q,a,Y,inclusion,logic_and_right(logic_assume(h)));
  member=logic_rewrite_reverse(bool_implications_conjoin(member,joined),topology_component_member(q,p,Y));
  Theorem result=set_subset_intro(a,target,logic_curry(member));
  fol_fold_end(extra+1);fol_fold_end(extra);path_end(folds);return result;
}

/* Ball closure is the reusable interface for crossing a missing grid edge. */
static void closure_scopes(FolFold opens[4],FolFold paths[8],FolFold named[3]) {
  path_context_prepare();open_scopes(opens);path_scopes(paths);
  Symbol ops[]={require_plane_closure(topology_state),require_path_connected(topology_state),require_path_component(topology_state)};
  fol_prove_unary(ops[0]);
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
}
static void closure_end(FolFold opens[4],FolFold paths[8],FolFold named[3]) {
  for(int i=2;i>=0;--i)fol_fold_end(named+i);
  path_end(paths);close_open_scopes(opens);
}
static Theorem closure_member_schema(Symbol point,Symbol set,Symbol unused) {
  (void)unused;Theorem def=topology_opened(require_plane_closure(topology_state),set,set);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(point),def),set_select_membership(point,sel.x,sel.y));
  return topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(point,sel.x)),fol_evaluate(point,sel.y)));
}
static Theorem closure_member(Symbol p,Symbol set) {
  static const ProofRecipe r={.library=true,.name="topology metric closure membership.v1",.arity=2,.equation=true,.derive=closure_member_schema};
  return proof_recipe_apply(&r,p,set,Y);
}
static Theorem closure_contains(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-zero"));
  FolFold opens[4],paths[8],named[3];closure_scopes(opens,paths,named);
  Symbol complexes=require_complex_set(topology_state),closed=unary(require_plane_closure(topology_state),X),g=set_subset(X,complexes),p=set_subset_witness(X,closed),h=term(boolean.And,g,set_in(p,X));
  Theorem definition=closure_member(p,X);Symbol all=topology_application(get_thm(definition)->f,boolean.And).y,r=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(r,fol_body(all,false)))->f,boolean.Impl);Symbol k=term(boolean.And,h,at.x);
  Theorem typed=topology_subset_member(p,X,complexes,logic_extract(h,g),logic_and_right(logic_assume(h)));
  Theorem positive=logic_and_right(logic_and_right(logic_assume(k)));
  Theorem close=logic_rewrite_reverse(positive,proof_congruence(require_real_less(topology_state),distance_self(p),proof_refl(r)));
  Theorem ball=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(k,typed),close),ball_membership(p,p,r));
  Theorem ex=fol_exists_intro(at.y,p,bool_implications_conjoin(ball,logic_extract(k,set_in(p,X))));
  Theorem every=fol_all_intro(all,logic_curry(ex));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(typed,every),definition);
  Theorem result=set_subset_intro(X,closed,logic_curry(member));closure_end(opens,paths,named);return result;
}
static Theorem closure_monotone(void) {
  FolFold opens[4],paths[8],named[3];closure_scopes(opens,paths,named);
  Symbol ca=unary(require_plane_closure(topology_state),X),cb=unary(require_plane_closure(topology_state),Y),g=set_subset(X,Y),p=set_subset_witness(ca,cb),h=term(boolean.And,g,set_in(p,ca));
  Theorem given=logic_rewrite(logic_and_right(logic_assume(h)),closure_member(p,X)),def=closure_member(p,Y);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,r=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(r,fol_body(all,false)))->f,boolean.Impl);Symbol k=term(boolean.And,h,at.x);
  Theorem ex=logic_apply(fol_all_eliminate(logic_weaken(k,logic_and_right(given)),r),logic_and_right(logic_assume(k)));Symbol q=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem member=topology_subset_member(q,X,Y,logic_extract(k,g),logic_and_right(witness));
  Theorem target=fol_exists_intro(at.y,q,bool_implications_conjoin(logic_and_left(witness),member));
  Theorem every=fol_all_intro(all,logic_curry(target));
  Theorem result=set_subset_intro(ca,cb,logic_curry(logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(given),every),def)));
  closure_end(opens,paths,named);return result;
}
static Theorem closure_component(void) {
  const char *deps[]={"ball-path-joined","path-joined-subset","path-component-equal","path-connected-subset-component","distance-zero"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold opens[4],paths[8],named[3];closure_scopes(opens,paths,named);
  Symbol p=boolean.P0,a=boolean.P1,pc=require_path_connected(topology_state),open=require_plane_open(topology_state),closure=require_plane_closure(topology_state),component=require_path_component(topology_state);
  Symbol g=term(boolean.And,unary(open,Y),term(boolean.And,unary(pc,a),term(boolean.And,set_subset(a,Y),term(boolean.And,set_in(p,Y),set_in(p,unary(closure,a))))));
  Theorem openedSet=logic_extract(g,unary(open,Y)),member=logic_extract(g,set_in(p,Y)),ex=open_radius(Y,p,openedSet,member);Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex);Symbol ball=term(require_plane_ball(topology_state),p,r);
  Theorem adherent=logic_rewrite(logic_extract(g,set_in(p,unary(closure,a))),closure_member(p,a));
  Theorem meet=logic_apply(fol_all_eliminate(logic_and_right(adherent),r),logic_and_left(radius));Symbol q=fol_witness(get_thm(meet)->y,true);Theorem chosen=fol_exists_eliminate(meet);
  Theorem close=logic_rewrite_reverse(logic_and_right(logic_and_left(radius)),proof_congruence(require_real_less(topology_state),distance_self(p),proof_refl(r)));
  Theorem self=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(adherent),close),ball_membership(p,p,r));
  Theorem joined=topology_implication("ball-path-joined",term(boolean.Pair,p,q),term(boolean.Pair,p,r),bool_implications_conjoin(self,logic_and_left(chosen)));
  joined=topology_implication("path-joined-subset",term(boolean.Pair,p,q),term(boolean.Pair,ball,Y),bool_implications_conjoin(joined,logic_and_right(radius)));
  Theorem equal=topology_implication("path-component-equal",term(boolean.Pair,p,q),Y,joined);
  Theorem contained=topology_implication("path-connected-subset-component",term(boolean.Pair,q,a),Y,bool_implications_conjoin(logic_extract(g,unary(pc,a)),bool_implications_conjoin(logic_extract(g,set_subset(a,Y)),logic_and_right(chosen))));
  Theorem change=topology_guarded_argument(sets.Subset,logic_eq_symmetry(equal),a,true);
  Theorem result=logic_eq_rewrite(topology_matched(contained,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  (void)component;closure_end(opens,paths,named);return result;
}

PROFILE_STATIC_PROOF(connected_closure_component,(void),()) {
  const char *deps[]={"connected-subset-component","closure-monotone","closure-component","path-component-path-connected","path-component-subset","path-component-self"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold opens[4],paths[8],named[3],connectedFold;closure_scopes(opens,paths,named);
  Symbol connected=require_plane_connected(topology_state);proof_recipes_add_constructor(connected);fol_fold_begin(&connectedFold,connected);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("connected-closure-component")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g=law.x,p=boolean.P0,a=boolean.P1,component=require_path_component(topology_state),closure=require_plane_closure(topology_state),target=term(component,p,Y),q=set_subset_witness(a,target),h=term(boolean.And,g,set_in(q,a)),cq=term(component,q,Y);
  Theorem given=logic_weaken(h,logic_assume(g)),opened=logic_and_left(given),rest=logic_and_right(given),conn=logic_and_left(rest);rest=logic_and_right(rest);Theorem included=fol_align_conclusion_bounded(logic_and_left(rest),set_subset(a,Y),NULL),points=logic_and_right(rest),qm=logic_and_right(logic_assume(h));
  Theorem located=topology_implication("connected-subset-component",term(boolean.Pair,q,a),Y,bool_implications_conjoin(opened,bool_implications_conjoin(conn,bool_implications_conjoin(included,qm))));
  Theorem closures=topology_implication("closure-monotone",a,cq,located);
  Theorem adherent=topology_subset_member(p,unary(closure,a),unary(closure,cq),closures,fol_align_conclusion_bounded(logic_and_right(points),set_in(p,unary(closure,a)),NULL));
  Theorem typed=logic_and_left(fol_rewrite(opened,topology_opened(require_plane_open(topology_state),Y,Y)));
  Theorem path=topology_implication("path-component-path-connected",q,Y,typed),sub=logic_from_truth(h,topology_truth("path-component-subset",q,Y));
  Theorem trapped=topology_implication("closure-component",term(boolean.Pair,p,cq),Y,bool_implications_conjoin(opened,bool_implications_conjoin(path,bool_implications_conjoin(sub,bool_implications_conjoin(logic_and_left(points),adherent)))));
  Theorem qIn=topology_subset_member(q,a,Y,included,qm),qTyped=topology_subset_member(q,Y,require_complex_set(topology_state),typed,qIn);
  Theorem self=topology_implication("path-component-self",q,Y,bool_implications_conjoin(qTyped,qIn));
  Theorem member=topology_subset_member(q,cq,target,trapped,self),result=set_subset_intro(a,target,logic_curry(member));
  fol_fold_end(&connectedFold);closure_end(opens,paths,named);return result;
}

static Theorem disjoint_complement_subset(void) {
  FolFold opens[4],paths[8],named[3],comp;closure_scopes(opens,paths,named);fol_fold_begin(&comp,require_plane_complement(topology_state));
  Symbol complexes=require_complex_set(topology_state),outside=unary(require_plane_complement(topology_state),Y),g=term(boolean.And,set_subset(X,complexes),term(sets.Disjoint,X,Y)),p=set_subset_witness(X,outside),h=term(boolean.And,g,set_in(p,X));
  Theorem given=logic_and_left(logic_assume(h)),member=logic_and_right(logic_assume(h));
  Theorem typed=topology_subset_member(p,X,complexes,logic_and_left(given),member),absent=set_disjoint_member(X,Y,p,logic_and_right(given),member);
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(typed,absent),plane_complement_member(p,Y));
  result=set_subset_intro(X,outside,logic_curry(result));fol_fold_end(&comp);closure_end(opens,paths,named);return result;
}

/* Identifies crossing witnesses without reopening the paths or geometry. */
static Theorem path_component_common_point(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-component-equal"));
  FolFold opens[4],paths[8],named[3];closure_scopes(opens,paths,named);
  Symbol a=boolean.P0,b=boolean.P1,ambient=unary(boolean.P0,Y),p=unary(boolean.P1,Y),component=require_path_component(topology_state);
  Symbol ca=term(component,a,ambient),cb=term(component,b,ambient),cp=term(component,p,ambient),g=term(boolean.And,set_in(p,ca),set_in(p,cb));
  Theorem given=logic_assume(g),left=logic_and_right(logic_rewrite(logic_and_left(given),topology_component_member(p,a,ambient))),right=logic_and_right(logic_rewrite(logic_and_right(given),topology_component_member(p,b,ambient)));
  left=topology_implication("path-component-equal",term(boolean.Pair,a,p),ambient,left);
  right=topology_implication("path-component-equal",term(boolean.Pair,b,p),ambient,right);
  right=logic_rewrite(right,eq_symmetric_values(cb,cp));
  Theorem result=topology_equal_chain(left,right);closure_end(opens,paths,named);return result;
}
static Theorem path_component_common_subset(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-component-common-point"));
  FolFold opens[4],paths[8],named[3];closure_scopes(opens,paths,named);
  Symbol ambient=unary(boolean.P0,Y),c=unary(boolean.P1,Y),component=require_path_component(topology_state),a=term(component,boolean.P0,ambient),b=term(component,boolean.P1,ambient);
  Symbol g=term(boolean.And,unary(boolean.Not,term(equality_axioms.Eq,c,boolean.False)),term(boolean.And,set_subset(c,a),set_subset(c,b))),p=set_nonempty_witness(c);
  Theorem given=logic_assume(g),member=bool_implication_transitive(logic_and_left(given),set_nonempty_member(c)),parts=logic_and_right(given);
  Theorem left=topology_subset_member(p,c,a,logic_and_left(parts),member),right=topology_subset_member(p,c,b,logic_and_right(parts),member);
  Theorem result=topology_implication("path-component-common-point",X,term(boolean.Pair,ambient,p),bool_implications_conjoin(left,right));
  closure_end(opens,paths,named);return result;
}

static Theorem path_component_members_joined(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-joined-symmetric"));
  require_topology_theorem(topology_state,jordan_challenge("path-joined-transitive"));
  FolFold opens[4],paths[8],named[3];closure_scopes(opens,paths,named);
  Symbol a=boolean.P0,b=boolean.P1,p=unary(boolean.P0,Y),ambient=unary(boolean.P1,Y),component=term(require_path_component(topology_state),p,ambient);
  Symbol g=term(boolean.And,set_in(a,component),set_in(b,component));Theorem given=logic_assume(g);
  Theorem left=logic_and_right(logic_rewrite(logic_and_left(given),topology_component_member(a,p,ambient))),right=logic_and_right(logic_rewrite(logic_and_right(given),topology_component_member(b,p,ambient)));
  left=topology_implication("path-joined-symmetric",term(boolean.Pair,p,a),ambient,left);
  Theorem result=topology_implication("path-joined-transitive",term(boolean.Pair,term(boolean.Pair,a,p),b),ambient,bool_implications_conjoin(left,right));
  Symbol joined=require_path_joined(topology_state);
  result=logic_rewrite(result,topology_chain(topology_opened(joined,term(boolean.Pair,a,b),ambient),proof_symm(topology_opened(joined,X,ambient))));
  result=walk_finish("path-component-members-joined",result);closure_end(opens,paths,named);return result;
}

static Theorem plane_complement_antitone(void) {
  FolFold opens[4];open_scopes(opens);Symbol comp=require_plane_complement(topology_state);FolFold fold;fol_fold_begin(&fold,comp);
  Symbol a=unary(comp,Y),b=unary(comp,X),g=set_subset(X,Y),p=set_subset_witness(a,b),h=term(boolean.And,g,set_in(p,a));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),plane_complement_member(p,Y));
  Symbol k=term(boolean.And,h,set_in(p,X));
  Theorem member=topology_subset_member(p,X,Y,logic_extract(k,g),logic_and_right(logic_assume(k)));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(member,logic_weaken(k,logic_and_right(parts)),boolean.False));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),absent),plane_complement_member(p,X));
  result=set_subset_intro(a,b,logic_curry(result));fol_fold_end(&fold);close_open_scopes(opens);return result;
}

static Theorem plane_subset_complement_cover(void) {
  FolFold opens[4];open_scopes(opens);Symbol comp=require_plane_complement(topology_state);FolFold fold;fol_fold_begin(&fold,comp);
  Symbol outside=unary(comp,X),plane=require_complex_set(topology_state),unionSet=set_union2(Y,outside),g=set_subset(X,Y),p=set_subset_witness(plane,unionSet),h=term(boolean.And,g,set_in(p,plane));
  Symbol test=set_in(p,X),yes=term(boolean.And,h,test),no=term(boolean.And,h,unary(boolean.Not,test));
  Theorem member=topology_subset_member(p,X,Y,logic_extract(yes,g),logic_and_right(logic_assume(yes)));
  Theorem left=logic_or_intro(member,set_in(p,outside),false);
  Theorem right=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(no,set_in(p,plane)),logic_and_right(logic_assume(no))),plane_complement_member(p,X));
  right=logic_or_intro(right,set_in(p,Y),true);
  Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(test)));
  Theorem result=logic_rewrite_reverse(logic_or_cases(cases,left,right),set_union2_membership(p,Y,outside));
  result=set_subset_intro(plane,unionSet,logic_curry(result));fol_fold_end(&fold);close_open_scopes(opens);return result;
}

static Theorem component_enclosure_cover(void) {
  const char *deps[]={"plane-subset-complement-cover","path-component-self","path-component-common-point"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold opens[4],paths[8],named[3],compFold;closure_scopes(opens,paths,named);
  Symbol comp=require_plane_complement(topology_state);fol_fold_begin(&compFold,comp);
  Symbol plane=require_complex_set(topology_state),a=boolean.P0,b=boolean.P1,ambient=unary(boolean.P0,Y),p=unary(boolean.P1,Y),component=require_path_component(topology_state),fixed=term(component,p,ambient),outside=unary(comp,a);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("component-enclosure-cover")->recipe);ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=goal.x,z=fol_witness(goal.y,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(goal.y,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem given=logic_weaken(h,logic_assume(g)),rest=logic_and_right(given),member=topology_matched(logic_and_right(logic_assume(h)),set_in(z,ambient));
  Theorem typed=topology_subset_member(z,ambient,plane,topology_matched(logic_and_left(given),set_subset(ambient,plane)),member);
  Theorem cover=topology_implication("plane-subset-complement-cover",a,b,logic_and_left(rest));
  Symbol both=set_union2(b,outside);Theorem cases=topology_subset_member(z,plane,both,topology_matched(cover,set_subset(plane,both)),typed);
  cases=logic_rewrite(cases,set_union2_membership(z,b,outside));
  Symbol no=term(boolean.And,h,set_in(z,outside)),yes=term(boolean.And,h,set_in(z,b));
  Theorem inFixed=topology_subset_member(z,outside,fixed,topology_matched(logic_weaken(no,logic_and_right(rest)),set_subset(outside,fixed)),logic_and_right(logic_assume(no)));
  Theorem self=topology_implication("path-component-self",z,ambient,bool_implications_conjoin(logic_weaken(no,typed),logic_weaken(no,member)));
  Theorem same=topology_implication("path-component-common-point",term(boolean.Pair,z,p),term(boolean.Pair,ambient,z),bool_implications_conjoin(self,inFixed));
  ThmBody alternatives=topology_application(at.y,boolean.Or);
  Theorem left=logic_or_intro(topology_matched(logic_and_right(logic_assume(yes)),alternatives.x),alternatives.y,false),right=logic_or_intro(topology_matched(same,alternatives.y),alternatives.x,true);
  Theorem result=fol_all_intro(goal.y,logic_curry(logic_or_cases(cases,left,right)));
  fol_fold_end(&compFold);closure_end(opens,paths,named);return result;
}

Theorem topology_closure_member(Symbol point, Symbol set) { return closure_member(point,set); }
Theorem topology_open_radius(Symbol set, Symbol point, Theorem open, Theorem member) { return open_radius(set,point,open,member); }
