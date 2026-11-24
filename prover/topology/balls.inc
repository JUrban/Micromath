/* Metric balls use the reusable selection theorem and the radius gap r-d.
 * Strictness already gives room; there is no need to halve the gap. */
static Theorem ball_membership_schema(Symbol w,Symbol x,Symbol r) {
  FolFold distance,less;
  fol_fold_begin(&distance,require_plane_distance(topology_state));
  fol_fold_begin(&less,require_real_less(topology_state));
  Symbol ball=require_plane_ball(topology_state);Theorem def=topology_opened(ball,x,r);
  ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem t=proof_congruence(sets.In,proof_refl(w),def);
  t=topology_chain(t,set_select_membership(w,selection.x,selection.y));
  t=topology_chain(t,proof_congruence(boolean.And,proof_refl(set_in(w,selection.x)),fol_evaluate(w,selection.y)));
  fol_fold_end(&less);fol_fold_end(&distance);return t;
}
static Theorem ball_membership(Symbol w,Symbol x,Symbol radius) {
  const ProofRecipe r={.library=true,.name="topology ball membership.v1",.arity=3,.equation=true,.derive=ball_membership_schema};
  return proof_recipe_apply(&r,w,x,radius);
}

/* x in ball(z,r) -> ball(x,r-d(x,z)) subset ball(z,r). */
static Theorem ball_gap_inclusion(Symbol x,Symbol z,Symbol r,Theorem inside) {
  Symbol ball=require_plane_ball(topology_state),d=require_plane_distance(topology_state),lt=require_real_less(topology_state),sub=require_real_sub(topology_state),add=require_real_add(topology_state);
  Symbol dx=term(d,x,z),delta=term(sub,r,dx),small=term(ball,x,delta),large=term(ball,z,r);
  Symbol w=set_subset_witness(small,large),g=get_thm(inside)->x,h=term(boolean.And,g,set_in(w,small));
  Theorem member=logic_rewrite(logic_extract(h,set_in(w,small)),ball_membership(w,x,delta));
  Symbol wx=term(d,w,x),wz=term(d,w,z),sum=term(add,wx,dx);
  Theorem shifted=strict_add(wx,delta,dx,logic_and_right(member));
  /* (r-d)+d = toReal(r). */
  Symbol neg=require_real_neg(topology_state);
  Theorem cancellation=proof_congruence(add,topology_opened(sub,r,dx),proof_refl(dx));
  cancellation=topology_chain(cancellation,real_eq("real-add-assoc",term(boolean.Pair,r,unary(neg,dx)),dx));
  Theorem zero=topology_chain(real_eq("real-add-comm",unary(neg,dx),dx),real_eq("real-add-inverse",dx,dx));
  cancellation=topology_chain(cancellation,proof_congruence(add,proof_refl(r),zero));
  cancellation=topology_chain(cancellation,real_eq("real-add-zero",r,r));
  shifted=logic_rewrite(shifted,proof_congruence(lt,proof_refl(sum),cancellation));
  shifted=logic_rewrite(shifted,comparison_second_normalized(lt,sum,r));
  Theorem triangle=logic_from_truth(h,topology_truth("distance-triangle",term(boolean.Pair,w,x),z));
  Theorem close=topology_weak_strict(wz,sum,r,triangle,shifted);
  Theorem target=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(member),close),ball_membership(w,z,r));
  return set_subset_intro(small,large,logic_curry(target));
}
static Theorem ball_open(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-triangle"));
  Symbol ball=require_plane_ball(topology_state),open=require_plane_open(topology_state),d=require_plane_distance(topology_state),lt=require_real_less(topology_state);
  Symbol real=require_real(topology_state),sub=require_real_sub(topology_state),neg=require_real_neg(topology_state),set=term(ball,X,Y);
  fol_prove_constant(require_complex_set(topology_state));fol_prove_unary(open);
  Symbol ops[]={ball,d,lt,real,sub,neg,require_real_max(topology_state),require_to_real(topology_state)};FolFold folds[8];
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem def=topology_opened(open,set,set);ThmBody conjunction=topology_application(get_thm(def)->f,boolean.And);
  Symbol every=conjunction.y,w=fol_witness(every,false),member=set_in(w,set);
  Theorem at=fol_evaluate(w,fol_body(every,false));ThmBody implication=topology_application(get_thm(at)->f,boolean.Impl);
  Symbol exists=implication.y,g=term(boolean.And,boolean.True,member),dx=term(d,w,X),delta=term(sub,Y,dx);
  Theorem assumption=logic_extract(g,member);
  Theorem bound=logic_and_right(logic_rewrite(assumption,ball_membership(w,X,Y)));
  Theorem positive=strict_add(dx,Y,unary(neg,dx),bound);
  positive=logic_rewrite(positive,proof_congruence(lt,real_eq("real-add-inverse",dx,dx),proof_symm(topology_opened(sub,Y,dx))));
  Theorem valid=logic_from_truth(g,real_truth(topology_state,"real-sub-valid",Y,dx));
  Theorem subset=ball_gap_inclusion(w,X,Y,assumption);
  Theorem witness=bool_implications_conjoin(bool_implications_conjoin(valid,positive),subset);
  Theorem ex=fol_exists_intro(exists,delta,witness);
  Theorem all=fol_all_intro(every,logic_curry(ex));
  Theorem ball_def=topology_opened(ball,X,Y);ThmBody selection=topology_application(get_thm(ball_def)->f,require_select(topology_state));
  Theorem typed=topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(ball_def),proof_refl(selection.x)));
  Theorem t=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,typed),all));
  t=topology_chain(t,proof_symm(def));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return t;
}

Theorem topology_ball_membership(Symbol p,Symbol c,Symbol r){return ball_membership(p,c,r);}
