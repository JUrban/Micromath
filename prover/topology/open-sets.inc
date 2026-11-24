/* Introduction/elimination for the ball-basis definition of openness. */
typedef struct {Symbol set,every,point,local;Theorem definition;} OpenGoal;
static OpenGoal open_goal(Symbol set) {
  OpenGoal goal={.set=set};goal.definition=topology_opened(require_plane_open(topology_state),set,set);
  goal.every=topology_application(get_thm(goal.definition)->f,boolean.And).y;
  goal.point=fol_witness(goal.every,false);
  Theorem at=fol_evaluate(goal.point,fol_body(goal.every,false));
  goal.local=topology_application(get_thm(at)->f,boolean.Impl).y;
  return goal;
}
static Theorem open_finish(OpenGoal goal,Theorem typed,Theorem local) {
  Theorem all=fol_all_intro(goal.every,logic_curry(local));
  return logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,all),get_thm(goal.definition)->f),goal.definition);
}
static Theorem open_radius(Symbol set,Symbol point,Theorem open,Theorem member) {
  Theorem conditions=logic_rewrite(open,topology_opened(require_plane_open(topology_state),set,set));
  return logic_apply(fol_all_eliminate(logic_and_right(conditions),point),member);
}
Theorem topology_subset_chain(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc) {
  return bool_implication_transitive(bool_implications_conjoin(ab,bc),set_subset_transitive(a,b,c));
}
/* Turn a radius for an open subset into a radius for the containing set. */
static Theorem open_radius_enlarge(Symbol small,Symbol point,Symbol large,Symbol target,
                                   Theorem openness,Theorem member,Theorem subset) {
  Theorem ex=open_radius(small,point,openness,member);
  Symbol radius=fol_witness(get_thm(ex)->y,true);
  Theorem witness=fol_exists_eliminate(ex),ball_subset=logic_and_right(witness);
  Theorem enlarged=topology_subset_chain(term(require_plane_ball(topology_state),point,radius),small,large,ball_subset,subset);
  return fol_exists_intro(target,radius,bool_implications_conjoin(logic_and_left(witness),enlarged));
}
static void open_scopes(FolFold folds[4]) {
  Symbol ops[]={require_plane_ball(topology_state),require_plane_open(topology_state),require_real(topology_state),require_real_less(topology_state)};
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));fol_prove_unary(ops[1]);fol_prove_unary(ops[2]);
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static void close_open_scopes(FolFold folds[4]){for(int i=3;i>=0;--i)fol_fold_end(folds+i);}
static Theorem open_empty(void) {
  FolFold folds[4];open_scopes(folds);OpenGoal goal=open_goal(boolean.False);
  Symbol g=term(boolean.And,boolean.True,set_in(goal.point,boolean.False));
  Theorem member=logic_extract(g,set_in(goal.point,boolean.False));
  /* membership is false, so every proposed local conclusion follows. */
  Theorem falsehood=logic_rewrite(member,set_empty(goal.point));
  Theorem negfalse=logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
  Theorem local=logic_contradiction(falsehood,negfalse,goal.local);
  Theorem typed=logic_from_truth(boolean.True,proof_equation(set_empty_subset(require_complex_set(topology_state))));
  Theorem result=logic_close(open_finish(goal,typed,local));close_open_scopes(folds);return result;
}
static Theorem open_plane(void) {
  Theorem positive=real_one_positive(topology_state);
  FolFold folds[4];open_scopes(folds);Symbol c=require_complex_set(topology_state);OpenGoal goal=open_goal(c);
  Symbol g=term(boolean.And,boolean.True,set_in(goal.point,c)),one=boolean.True;
  Symbol ball=require_plane_ball(topology_state);Theorem def=topology_opened(ball,goal.point,one);
  ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem subset=topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(c)));
  /* One is a positive real, via the rational embedding already in the library. */
  /* Use real-normalize-valid(1), then normalize 1 exactly. */
  Theorem realone=topology_chain(real_truth(topology_state,"real-normalize-valid",one,one),proof_diagonal_congruence(require_real(topology_state),real_one_normalized(topology_state)));
  Theorem local=fol_exists_intro(goal.local,one,bool_implications_conjoin(
    bool_implications_conjoin(logic_from_truth(g,realone),logic_from_truth(g,positive)),logic_from_truth(g,subset)));
  Theorem typed=logic_from_truth(boolean.True,proof_equation(set_subset_reflexive(c)));
  Theorem result=logic_close(open_finish(goal,typed,local));close_open_scopes(folds);return result;
}
static Theorem union_subset_side(Symbol a,Symbol b,bool second) {
  Symbol u=set_union2(a,b),s=second?b:a,w=set_subset_witness(s,u),m=set_in(w,s);
  Theorem in=logic_or_intro(logic_assume(m),set_in(w,second?a:b),second);
  in=logic_rewrite_reverse(in,set_union2_membership(w,a,b));
  return logic_close(set_subset_intro(s,u,logic_from_truth(boolean.True,proof_equation(in))));
}
static Theorem open_union(void) {
  FolFold folds[4];open_scopes(folds);Symbol open=require_plane_open(topology_state),c=require_complex_set(topology_state),u=set_union2(X,Y);
  Symbol ox=unary(open,X),oy=unary(open,Y),g=term(boolean.And,ox,oy);
  OpenGoal goal=open_goal(u);Symbol h=term(boolean.And,g,set_in(goal.point,u));
  Theorem cases=logic_rewrite(logic_extract(h,set_in(goal.point,u)),set_union2_membership(goal.point,X,Y)),branches[2];
  Theorem inclusions[]={union_subset_side(X,Y,false),union_subset_side(X,Y,true)};
  for(unsigned i=0;i<2;++i) {
    Symbol s=i?Y:X,op=i?oy:ox,m=set_in(goal.point,s),k=term(boolean.And,h,m);
    branches[i]=open_radius_enlarge(s,goal.point,u,goal.local,logic_extract(k,op),logic_extract(k,m),logic_from_truth(k,inclusions[i]));
  }
  Theorem local=logic_or_cases(cases,branches[0],branches[1]);
  Symbol w=set_subset_witness(u,c),k=term(boolean.And,g,set_in(w,u));
  cases=logic_rewrite(logic_extract(k,set_in(w,u)),set_union2_membership(w,X,Y));
  for(unsigned i=0;i<2;++i) {
    Symbol s=i?Y:X,op=i?oy:ox,m=set_in(w,s),l=term(boolean.And,k,m);
    Theorem typed=logic_and_left(logic_rewrite(logic_extract(l,op),topology_opened(open,s,s)));
    Theorem at=bool_implication_transitive(typed,set_subset_eliminate(w,s,c));
    branches[i]=logic_apply(at,logic_extract(l,m));
  }
  Theorem typed=set_subset_intro(u,c,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=open_finish(goal,typed,local);close_open_scopes(folds);return result;
}
static Theorem ball_radius_inclusion(Symbol point,Symbol r,Symbol s,Theorem order) {
  Symbol ball=require_plane_ball(topology_state),d=require_plane_distance(topology_state),a=term(ball,point,r),b=term(ball,point,s);
  Symbol w=set_subset_witness(a,b),g=get_thm(order)->x,h=term(boolean.And,g,set_in(w,a));
  Theorem member=logic_rewrite(logic_extract(h,set_in(w,a)),ball_membership(w,point,r));
  Theorem close=topology_strict_weak(term(d,w,point),r,s,logic_and_right(member),logic_weaken(h,order));
  Theorem target=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(member),close),ball_membership(w,point,s));
  return set_subset_intro(a,b,logic_curry(target));
}
static Theorem intersection_subset(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem ac) {
  Symbol target=set_intersect2(b,c),w=set_subset_witness(a,target),g=get_thm(ab)->x,h=term(boolean.And,g,set_in(w,a));
  Theorem mb=logic_apply(bool_implication_transitive(logic_weaken(h,ab),set_subset_eliminate(w,a,b)),logic_extract(h,set_in(w,a)));
  Theorem mc=logic_apply(bool_implication_transitive(logic_weaken(h,ac),set_subset_eliminate(w,a,c)),logic_extract(h,set_in(w,a)));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(mb,mc),set_intersection_membership(w,b,c));
  return set_subset_intro(a,target,logic_curry(result));
}
static Theorem open_intersection(void) {
  const char *deps[]={"real-min-comm","real-le-min","real-min-valid"};
  for(unsigned i=0;i<3;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[4];open_scopes(folds);Symbol open=require_plane_open(topology_state),c=require_complex_set(topology_state),s=set_intersect2(X,Y),min=require_real_min(topology_state);
  proof_recipes_add_constructor(min);FolFold minfold;fol_fold_begin(&minfold,min);
  Symbol ox=unary(open,X),oy=unary(open,Y),g=term(boolean.And,ox,oy);OpenGoal goal=open_goal(s);
  Symbol h=term(boolean.And,g,set_in(goal.point,s));
  Theorem member=logic_rewrite(logic_extract(h,set_in(goal.point,s)),set_intersection_membership(goal.point,X,Y));
  Theorem ex[2],witness[2];Symbol radius[2];
  for(unsigned i=0;i<2;++i) {
    ex[i]=open_radius(i?Y:X,goal.point,logic_extract(h,i?oy:ox),i?logic_and_right(member):logic_and_left(member));
    radius[i]=fol_witness(get_thm(ex[i])->y,true);witness[i]=fol_exists_eliminate(ex[i]);
  }
  Symbol r=term(min,radius[0],radius[1]),ball=term(require_plane_ball(topology_state),goal.point,r);
  Theorem subsets[2];
  for(unsigned i=0;i<2;++i) {
    Theorem smaller=ball_radius_inclusion(goal.point,r,radius[i],logic_from_truth(h,min_bound(radius[0],radius[1],i)));
    subsets[i]=topology_subset_chain(ball,term(require_plane_ball(topology_state),goal.point,radius[i]),i?Y:X,smaller,logic_and_right(witness[i]));
  }
  Theorem sub=intersection_subset(ball,X,Y,subsets[0],subsets[1]);
  Theorem positive=min_positive(radius[0],radius[1],logic_and_right(logic_and_left(witness[0])),logic_and_right(logic_and_left(witness[1])));
  Theorem valid=logic_from_truth(h,real_truth(topology_state,"real-min-valid",radius[0],radius[1]));
  Theorem local=fol_exists_intro(goal.local,r,bool_implications_conjoin(bool_implications_conjoin(valid,positive),sub));
  Symbol w=set_subset_witness(s,c),k=term(boolean.And,g,set_in(w,s));
  Theorem inside=logic_and_left(logic_rewrite(logic_extract(k,set_in(w,s)),set_intersection_membership(w,X,Y)));
  Theorem tx=logic_and_left(logic_rewrite(logic_extract(k,ox),topology_opened(open,X,X)));
  Theorem typed=set_subset_intro(s,c,logic_curry(logic_apply(bool_implication_transitive(tx,set_subset_eliminate(w,X,c)),inside)));
  Theorem result=open_finish(goal,typed,local);fol_fold_end(&minfold);close_open_scopes(folds);return result;
}
static Theorem bigunion_membership(Symbol element,Symbol family) {
  return set_bigunion_membership(element,family);
}
static Theorem bigunion_contains_schema(Symbol a,Symbol family,Symbol unused) {
  (void)unused;Symbol u=set_bigunion(family),g=set_in(a,family),w=set_subset_witness(a,u),h=term(boolean.And,g,set_in(w,a));
  Theorem form=bigunion_membership(w,family);
  Theorem witness=bool_implications_conjoin(logic_extract(h,g),logic_extract(h,set_in(w,a)));
  Theorem member=fol_exists_intro(get_thm(form)->f,a,witness);
  member=logic_rewrite_reverse(member,form);
  return set_subset_intro(a,u,logic_curry(member));
}
static Theorem bigunion_contains(Symbol a,Symbol family,Theorem member) {
  const ProofRecipe r={.library=true,.name="topology indexed union contains member set.v1",.arity=3,.derive=bigunion_contains_schema};
  Theorem law=proof_recipe_apply(&r,a,family,Y);
  return bool_implication_transitive(topology_matched(member,get_thm(law)->x),law);
}
static Theorem open_bigunion(void) {
  FolFold folds[4];open_scopes(folds);Symbol open=require_plane_open(topology_state),c=require_complex_set(topology_state),u=set_bigunion(X);
  Symbol g=quant_all_implies(set_in(context.Bvar0,ctx_lift(X)),unary(open,context.Bvar0));
  OpenGoal goal=open_goal(u);Symbol h=term(boolean.And,g,set_in(goal.point,u));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(goal.point,u)),bigunion_membership(goal.point,X));
  Symbol a=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem member=logic_and_left(witness),inside=logic_and_right(witness);
  Theorem openness=logic_apply(fol_all_eliminate(logic_extract(h,g),a),member);
  Theorem local=open_radius_enlarge(a,goal.point,u,goal.local,openness,inside,bigunion_contains(a,X,member));
  Symbol w=set_subset_witness(u,c),k=term(boolean.And,g,set_in(w,u));
  ex=logic_rewrite(logic_extract(k,set_in(w,u)),bigunion_membership(w,X));
  a=fol_witness(get_thm(ex)->y,true);witness=fol_exists_eliminate(ex);
  openness=logic_apply(fol_all_eliminate(logic_extract(k,g),a),logic_and_left(witness));
  Theorem typed=logic_and_left(logic_rewrite(openness,topology_opened(open,a,a)));
  Theorem at=logic_apply(bool_implication_transitive(typed,set_subset_eliminate(w,a,c)),logic_and_right(witness));
  typed=set_subset_intro(u,c,logic_curry(at));
  Theorem result=open_finish(goal,typed,local);close_open_scopes(folds);return result;
}
