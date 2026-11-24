static void bounded_scopes(FolFold folds[7]) {
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  Symbol ops[]={require_plane_bounded(topology_state),require_plane_ball(topology_state),require_real(topology_state),require_real_less(topology_state),require_real_le(topology_state),require_plane_distance(topology_state),require_real_max(topology_state)};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static void bounded_end(FolFold folds[7]){for(int i=6;i>=0;--i)fol_fold_end(folds+i);}
static Theorem bounded_intro(Symbol a,Symbol r,Theorem real,Theorem positive,Theorem subset) {
  Theorem def=topology_opened(require_plane_bounded(topology_state),a,a);
  return logic_rewrite_reverse(fol_exists_intro(get_thm(def)->f,r,
    bool_implications_conjoin(bool_implications_conjoin(real,positive),subset)),def);
}
static Theorem real_one_valid(void) {
  return topology_chain(real_truth(topology_state,"real-normalize-valid",boolean.True,boolean.True),
    proof_diagonal_congruence(require_real(topology_state),real_one_normalized(topology_state)));
}
static Theorem ball_radius_monotone_schema(Symbol a,Symbol r,Symbol s) {
  Symbol ball=require_plane_ball(topology_state),distance=require_plane_distance(topology_state),g=term(require_real_le(topology_state),r,s),small=term(ball,a,r),large=term(ball,a,s);
  Symbol w=set_subset_witness(small,large),h=term(boolean.And,g,set_in(w,small));
  Theorem parts=logic_rewrite(logic_extract(h,set_in(w,small)),ball_membership(w,a,r));
  Theorem close=topology_strict_weak(term(distance,w,a),r,s,logic_and_right(parts),logic_extract(h,g));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),close),ball_membership(w,a,s));
  return set_subset_intro(small,large,logic_curry(member));
}
static Theorem ball_radius_monotone(Symbol a,Symbol r,Symbol s,Theorem order) {
  const ProofRecipe recipe={.library=true,.name="topology ball radius monotone.v1",.arity=3,.derive=ball_radius_monotone_schema};
  return bool_implication_transitive(order,proof_recipe_apply(&recipe,a,r,s));
}
static Theorem bounded_empty(void) {
  real_one_positive(topology_state);real_one_valid();
  FolFold folds[7];bounded_scopes(folds);Symbol g=boolean.True,z=boolean.False,one=boolean.True;
  Theorem result=logic_close(bounded_intro(z,one,logic_from_truth(g,real_one_valid()),logic_from_truth(g,real_one_positive(topology_state)),
    logic_from_truth(g,proof_equation(set_empty_subset(term(require_plane_ball(topology_state),z,one))))));
  bounded_end(folds);return result;
}
static Theorem bounded_subset(void) {
  FolFold folds[7];bounded_scopes(folds);Symbol bounded=require_plane_bounded(topology_state),ball=require_plane_ball(topology_state);
  Symbol g=term(boolean.And,unary(bounded,X),set_subset(Y,X));
  Theorem ex=logic_rewrite(logic_extract(g,unary(bounded,X)),topology_opened(bounded,X,X));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem subset=topology_subset_chain(Y,X,term(ball,boolean.False,r),logic_extract(g,set_subset(Y,X)),logic_and_right(at));
  Theorem result=bounded_intro(Y,r,logic_and_left(logic_and_left(at)),logic_and_right(logic_and_left(at)),subset);
  bounded_end(folds);return result;
}
static void bounded_order_prepare(void) {
  const char *deps[]={"real-max-valid","real-max-comm","real-max-assoc","real-max-idempotent","real-normalize-idempotent","real-le-transitive"};
  for(unsigned i=0;i<6;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
}
static Theorem bounded_union(void) {
  bounded_order_prepare();
  FolFold folds[7];bounded_scopes(folds);Symbol bounded=require_plane_bounded(topology_state),ball=require_plane_ball(topology_state),max=require_real_max(topology_state);
  Symbol g=term(boolean.And,unary(bounded,X),unary(bounded,Y)),r[2];Theorem at[2];
  for(unsigned i=0;i<2;++i){Symbol a=i?Y:X;Theorem ex=logic_rewrite(logic_extract(g,unary(bounded,a)),topology_opened(bounded,a,a));r[i]=fol_witness(get_thm(ex)->y,true);at[i]=fol_exists_eliminate(ex);}
  Symbol radius=term(max,r[0],r[1]),large=term(ball,boolean.False,radius);Theorem bounds[2],subsets[2];
  for(unsigned i=0;i<2;++i){
    bounds[i]=logic_from_truth(g,max_bound(r[0],r[1],i));
    Theorem included=ball_radius_monotone(boolean.False,r[i],radius,bounds[i]);
    subsets[i]=topology_subset_chain(i?Y:X,term(ball,boolean.False,r[i]),large,logic_and_right(at[i]),included);
  }
  Theorem subset=bool_implication_transitive(bool_implications_conjoin(subsets[0],subsets[1]),set_union_subset(X,Y,large));
  Theorem positive=topology_strict_weak(boolean.False,r[0],radius,logic_and_right(logic_and_left(at[0])),bounds[0]);
  Theorem real=logic_from_truth(g,real_truth(topology_state,"real-max-valid",r[0],r[1]));
  Theorem result=bounded_intro(set_union2(X,Y),radius,real,positive,subset);
  bounded_end(folds);return result;
}
static Theorem bounded_ball(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-triangle"));
  bounded_order_prepare();real_one_positive(topology_state);
  FolFold folds[7],arithmetic[6];bounded_scopes(folds);proximity_scopes(arithmetic);
  Symbol ball=require_plane_ball(topology_state),distance=require_plane_distance(topology_state),add=require_real_add(topology_state),max=require_real_max(topology_state);
  Symbol d=term(distance,X,boolean.False),bound=term(add,Y,d),radius=term(max,boolean.True,bound),small=term(ball,X,Y),large=term(ball,boolean.False,radius);
  Symbol w=set_subset_witness(small,large),g=term(boolean.And,boolean.True,set_in(w,small));
  Theorem member=logic_rewrite(logic_extract(g,set_in(w,small)),ball_membership(w,X,Y));
  Symbol dw=term(distance,w,X),total=term(add,dw,d),origin=term(distance,w,boolean.False);
  Theorem shifted=strict_add(dw,Y,d,logic_and_right(member));
  Theorem triangle=logic_from_truth(g,topology_truth("distance-triangle",term(boolean.Pair,w,X),boolean.False));
  Theorem close=topology_weak_strict(origin,total,bound,triangle,shifted);
  close=topology_strict_weak(origin,bound,radius,close,logic_from_truth(g,max_bound(boolean.True,bound,true)));
  Theorem inside=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(member),close),ball_membership(w,boolean.False,radius));
  Theorem subset=set_subset_intro(small,large,logic_curry(inside));
  Theorem positive=topology_strict_weak(boolean.False,boolean.True,radius,logic_from_truth(boolean.True,real_one_positive(topology_state)),logic_from_truth(boolean.True,max_bound(boolean.True,bound,false)));
  Theorem real=logic_from_truth(boolean.True,real_truth(topology_state,"real-max-valid",boolean.True,bound));
  Theorem result=logic_close(bounded_intro(small,radius,real,positive,subset));
  proximity_end(arithmetic);bounded_end(folds);return result;
}
static Theorem bounded_finite_union(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-union-closure"));
  require_topology_theorem(topology_state,jordan_challenge("bounded-empty"));require_topology_theorem(topology_state,jordan_challenge("bounded-union"));
  FolFold folds[7],finitefold;bounded_scopes(folds);fol_fold_begin(&finitefold,require_finite(topology_state));
  Symbol bounded=require_plane_bounded(topology_state),predicate=unary(bounded,context.Bvar0);
  Symbol finite=unary(require_finite(topology_state),X),every=quant_all_implies(set_in(context.Bvar0,ctx_lift(X)),predicate),g=term(boolean.And,finite,every);
  Theorem law=topology_cardinal_truth("finite-union-closure",X,predicate);
  ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And),rest=topology_application(premise.y,boolean.And),tail=topology_application(rest.y,boolean.And);
  Theorem empty=logic_from_truth(g,topology_truth("bounded-empty",X,Y));
  Theorem evaluation=topology_chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
  empty=logic_rewrite_reverse(topology_matched(empty,get_thm(evaluation)->f),evaluation);
  Symbol pair=fol_witness(tail.x,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),both=term(boolean.And,unary(bounded,a),unary(bounded,b)),h=term(boolean.And,g,both);
  Theorem next=topology_implication("bounded-union",a,b,logic_extract(h,both));
  Theorem closure=fol_all_intro(tail.x,logic_curry(next));
  Theorem assumptions=bool_implications_conjoin(logic_extract(g,finite),bool_implications_conjoin(empty,bool_implications_conjoin(closure,logic_extract(g,every))));
  Theorem result=bool_implication_transitive(topology_matched(assumptions,statement.x),proof_as_application(law,boolean.Impl,statement.x,statement.y));
  evaluation=topology_chain(ite_round_definition(ctx_let(set_bigunion(X),predicate)),fol_evaluate(set_bigunion(X),predicate));
  result=logic_rewrite(result,evaluation);fol_fold_end(&finitefold);bounded_end(folds);return result;
}
static Symbol bounded_open_family(void) {
  Symbol predicate=term(boolean.And,unary(require_plane_open(topology_state),context.Bvar0),unary(require_plane_bounded(topology_state),context.Bvar0));
  return set_select(set_powerset(require_complex_set(topology_state)),predicate);
}
static Theorem bounded_open_member(Symbol u) {
  ThmBody d=topology_application(bounded_open_family(),require_select(topology_state));
  return topology_chain(set_select_membership(u,d.x,d.y),proof_congruence(boolean.And,
    proof_symm(set_powerset_membership(u,require_complex_set(topology_state))),fol_evaluate(u,d.y)));
}
static Theorem compact_bounded(void) {
  const char *deps[]={"bounded-ball","bounded-subset","bounded-finite-union","ball-open","distance-zero"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  real_one_positive(topology_state);
  FolFold bounds[7],compacts[4],openfold,selectfold;bounded_scopes(bounds);compact_scopes(compacts);
  fol_fold_begin(&openfold,require_plane_open(topology_state));fol_fold_begin(&selectfold,require_select(topology_state));
  Symbol compact=require_plane_compact(topology_state),open=require_plane_open(topology_state),ball=require_plane_ball(topology_state),bounded=require_plane_bounded(topology_state),c=require_complex_set(topology_state);
  Symbol family=bounded_open_family(),g=unary(compact,X),w=set_subset_witness(X,set_bigunion(family)),h=term(boolean.And,g,set_in(w,X));
  Theorem comp=logic_rewrite(logic_assume(g),topology_opened(compact,X,X));
  Theorem wc=topology_subset_member(w,X,c,logic_weaken(h,logic_and_left(comp)),logic_extract(h,set_in(w,X)));
  Symbol neighborhood=term(ball,w,boolean.True);
  Theorem op=logic_from_truth(h,topology_truth("ball-open",w,boolean.True));
  Theorem nc=logic_and_left(logic_rewrite(op,topology_opened(open,neighborhood,neighborhood)));
  Theorem bd=logic_from_truth(h,topology_truth("bounded-ball",w,boolean.True));
  Theorem in_family=logic_rewrite_reverse(bool_implications_conjoin(nc,bool_implications_conjoin(op,bd)),bounded_open_member(neighborhood));
  Theorem close=logic_from_truth(h,real_one_positive(topology_state));
  close=logic_rewrite(close,proof_congruence(require_real_less(topology_state),proof_symm(distance_self(w)),proof_refl(boolean.True)));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(wc,close),ball_membership(w,w,boolean.True));
  Theorem covered=fol_exists_intro(get_thm(bigunion_membership(w,family))->f,neighborhood,bool_implications_conjoin(in_family,member));
  covered=logic_rewrite_reverse(covered,bigunion_membership(w,family));
  Theorem subset=set_subset_intro(X,set_bigunion(family),logic_curry(covered));
  Theorem def=topology_opened(require_plane_open_cover(topology_state),X,family);Symbol all=topology_application(get_thm(def)->f,boolean.And).y;
  w=fol_witness(all,false);h=term(boolean.And,g,set_in(w,family));
  Theorem props=logic_rewrite(logic_extract(h,set_in(w,family)),bounded_open_member(w));
  Theorem every=fol_all_intro(all,logic_curry(logic_and_left(logic_and_right(props))));
  Theorem cover=logic_rewrite_reverse(bool_implications_conjoin(subset,every),def);
  Theorem finite=logic_apply(fol_all_eliminate(logic_and_right(comp),family),cover);
  Theorem ex=logic_rewrite(finite,topology_opened(require_plane_finite_subcover(topology_state),X,family));
  Symbol selected=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  all=quant_all_implies(set_in(context.Bvar0,ctx_lift(selected)),unary(bounded,context.Bvar0));
  w=fol_witness(all,false);h=term(boolean.And,g,set_in(w,selected));
  member=topology_subset_member(w,selected,family,logic_weaken(h,logic_and_left(logic_and_right(at))),logic_extract(h,set_in(w,selected)));
  props=logic_rewrite(member,bounded_open_member(w));
  every=fol_all_intro(all,logic_curry(logic_and_right(logic_and_right(props))));
  bd=topology_implication("bounded-finite-union",selected,selected,bool_implications_conjoin(logic_and_left(at),every));
  Theorem result=topology_implication("bounded-subset",set_bigunion(selected),X,bool_implications_conjoin(bd,logic_and_right(logic_and_right(at))));
  fol_fold_end(&selectfold);fol_fold_end(&openfold);compact_end(compacts);bounded_end(bounds);return result;
}

Theorem topology_ball_radius_monotone(Symbol a,Symbol r,Symbol s,Theorem order){return ball_radius_monotone(a,r,s,order);}
