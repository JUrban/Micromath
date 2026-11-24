/* Point separation uses unequal radii r and d-r. Density supplies 0<r<d;
 * no division or new numerical arithmetic is required. */
static Theorem distance_normalized(Symbol x,Symbol y) {
  Symbol to=require_to_real(topology_state),max=require_real_max(topology_state);
  Theorem form=distance_coordinates(x,y);ThmBody parts=topology_application(get_thm(form)->f,max);
  Theorem t=topology_chain(proof_diagonal_congruence(to,form),real_operation_normalized(topology_state,max,parts.x,parts.y));
  return topology_chain(t,proof_symm(form));
}
static Theorem distance_positive(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-zero"));
  require_topology_theorem(topology_state,jordan_challenge("distance-nonnegative"));
  FolFold folds[6];proximity_scopes(folds);
  Symbol d=term(require_plane_distance(topology_state),X,Y),to=require_to_cpx(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),z=boolean.False;
  Symbol same=eq_value(unary(to,X),unary(to,Y)),g=unary(boolean.Not,same),nonpositive=term(le,d,z),h=term(boolean.And,g,nonpositive);
  Theorem both=bool_implications_conjoin(logic_extract(h,nonpositive),logic_from_truth(h,topology_truth("distance-nonnegative",X,Y)));
  Theorem eq=logic_rewrite(both,real_eq("real-le-antisymmetric",d,z));
  eq=logic_rewrite(eq,proof_congruence(equality_axioms.Eq,distance_normalized(X,Y),zero_normalized()));
  Theorem equal=logic_rewrite(eq,topology_exact_truth(topology_truth("distance-zero",X,Y)));
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(topology_matched(equal,same),logic_extract(h,g),boolean.False));
  Theorem result=logic_rewrite_reverse(denied,topology_opened(lt,z,d));
  proximity_end(folds);return result;
}
static Theorem balls_disjoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-triangle"));
  require_topology_theorem(topology_state,jordan_challenge("distance-symmetric"));
  FolFold folds[6];proximity_scopes(folds);
  Symbol d=require_plane_distance(topology_state),ball=require_plane_ball(topology_state),add=require_real_add(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),r=unary(boolean.P0,Y),s=unary(boolean.P1,Y);
  Symbol first=term(ball,a,r),second=term(ball,b,s),sum=term(add,r,s),distance=term(d,a,b),g=term(le,sum,distance);
  Theorem def=set_disjoint_definition(first,second);Symbol all=get_thm(def)->f,w=fol_witness(all,false);
  Symbol h=term(boolean.And,g,set_in(w,first)),k=term(boolean.And,h,set_in(w,second));
  Theorem wr=logic_and_right(logic_rewrite(logic_extract(k,set_in(w,first)),ball_membership(w,a,r)));
  Theorem ws=logic_and_right(logic_rewrite(logic_extract(k,set_in(w,second)),ball_membership(w,b,s)));
  Symbol wa=term(d,w,a),wb=term(d,w,b),middle=term(add,r,wb),total=term(add,wa,wb);
  Theorem lower=strict_add(wa,r,wb,wr),upper=strict_add(wb,s,r,ws);
  upper=logic_rewrite(upper,proof_congruence(lt,real_eq("real-add-comm",wb,r),real_eq("real-add-comm",s,r)));
  Theorem close=topology_weak_strict(total,middle,sum,topology_strict_to_weak(total,middle,lower),upper);
  Theorem triangle=logic_from_truth(k,topology_truth("distance-triangle",term(boolean.Pair,a,w),b));
  triangle=logic_rewrite(triangle,proof_congruence(le,proof_refl(distance),proof_congruence(add,topology_exact_truth(topology_truth("distance-symmetric",a,w)),proof_refl(wb))));
  close=topology_weak_strict(distance,total,sum,triangle,close);
  Theorem denied=logic_rewrite(close,topology_opened(lt,distance,sum));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(logic_extract(k,g),denied,boolean.False));
  Theorem result=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  proximity_end(folds);return result;
}
static Theorem plane_hausdorff(void) {
  const char *deps[]={"distance-positive","balls-disjoint","real-right-neighbor","ball-open","distance-zero"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold basics[6];proximity_scopes(basics);
  Symbol ops[]={require_plane_open(topology_state),require_plane_ball(topology_state),require_real(topology_state),require_to_cpx(topology_state),sets.Disjoint};FolFold folds[5];
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol c=require_complex_set(topology_state),to=require_to_cpx(topology_state),d=term(require_plane_distance(topology_state),X,Y),lt=require_real_less(topology_state),sub=require_real_sub(topology_state);
  Symbol g=term(boolean.And,term(boolean.And,set_in(X,c),set_in(Y,c)),unary(boolean.Not,eq_value(X,Y)));
  Theorem nx=complex_fixed(X,logic_extract(g,set_in(X,c))),ny=complex_fixed(Y,logic_extract(g,set_in(Y,c)));
  Theorem normalized=topology_guarded_argument(equality_axioms.Eq,nx,unary(to,Y),false);
  normalized=topology_equal_chain(normalized,topology_guarded_argument(equality_axioms.Eq,ny,X,true));
  Theorem distinct=logic_eq_rewrite(logic_extract(g,unary(boolean.Not,eq_value(X,Y))),
    fol_object_congruence(logic_eq_symmetry(normalized),unary(boolean.Not,context.Bvar0)));
  Theorem positive=topology_implication("distance-positive",X,Y,distinct);
  Theorem ex=topology_implication("real-right-neighbor",term(boolean.Pair,boolean.False,d),d,bool_implications_conjoin(positive,positive));
  Symbol r=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem rp=logic_and_left(logic_and_right(at)),rd=logic_and_left(logic_and_right(logic_and_right(at)));
  Symbol s=term(sub,d,r);Theorem sp=strict_add(r,d,unary(require_real_neg(topology_state),r),rd);
  sp=logic_rewrite(sp,proof_congruence(lt,real_eq("real-add-inverse",r,r),proof_symm(topology_opened(sub,d,r))));
  Symbol u=term(require_plane_ball(topology_state),X,r),v=term(require_plane_ball(topology_state),Y,s);
  Theorem sums=topology_chain(real_eq("real-add-comm",r,s),subtract_add_cancel(d,r));
  sums=topology_chain(sums,distance_normalized(X,Y));
  Theorem bound=logic_from_truth(g,topology_chain(le_reflexive(d),proof_congruence(require_real_le(topology_state),proof_symm(sums),proof_refl(d))));
  Theorem disjoint=topology_implication("balls-disjoint",term(boolean.Pair,X,Y),term(boolean.Pair,r,s),bound);
  Theorem xm=logic_rewrite(rp,proof_congruence(lt,proof_symm(distance_self(X)),proof_refl(r)));
  xm=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(g,set_in(X,c)),xm),ball_membership(X,X,r));
  Theorem ym=logic_rewrite(sp,proof_congruence(lt,proof_symm(distance_self(Y)),proof_refl(s)));
  ym=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(g,set_in(Y,c)),ym),ball_membership(Y,Y,s));
  Theorem opens=bool_implications_conjoin(logic_from_truth(g,topology_truth("ball-open",X,r)),logic_from_truth(g,topology_truth("ball-open",Y,s)));
  Symbol statement=definition_require(topology_state,&jordan_challenge("plane-hausdorff")->recipe);
  ThmBody shape=topology_application(get_thm(topology_opened(statement,X,Y))->f,boolean.Impl);
  Theorem result=fol_exists_intro(shape.y,term(boolean.Pair,u,v),bool_implications_conjoin(opens,bool_implications_conjoin(bool_implications_conjoin(xm,ym),disjoint)));
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  proximity_end(basics);return result;
}
/* Reusable neighborhood interface for finite-family and compact separation. */
static Theorem point_separated_intro(Symbol p,Symbol a,Symbol neighborhood,
                                     Theorem open,Theorem member,Theorem disjoint) {
  Theorem def=topology_opened(require_plane_point_separated(topology_state),p,a);
  return logic_rewrite_reverse(fol_exists_intro(get_thm(def)->f,neighborhood,
    bool_implications_conjoin(open,bool_implications_conjoin(member,disjoint))),def);
}
static void separation_scopes(FolFold folds[4]) {
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  Symbol ops[]={require_plane_point_separated(topology_state),require_plane_open(topology_state),sets.Disjoint,require_intersection(topology_state)};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static Theorem point_separated_empty(void) {
  require_topology_theorem(topology_state,jordan_challenge("open-plane"));
  FolFold folds[4];separation_scopes(folds);
  Symbol c=require_complex_set(topology_state),g=set_in(X,c),z=boolean.False;
  Theorem def=set_disjoint_definition(c,z);Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,c));
  Theorem absent=topology_chain(proof_diagonal_congruence(boolean.Not,set_empty(w)),proof_equation(bool_evaluate(unary(boolean.Not,z))));
  Theorem disjoint=logic_rewrite_reverse(fol_all_intro(all,logic_curry(logic_from_truth(h,proof_symm(absent)))),def);
  Theorem result=point_separated_intro(X,z,c,logic_from_truth(g,topology_truth("open-plane",X,Y)),logic_assume(g),disjoint);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem point_separated_subset(void) {
  FolFold folds[4];separation_scopes(folds);
  Symbol sep=require_plane_point_separated(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);
  Symbol g=term(boolean.And,term(sep,X,a),set_subset(b,a));
  Theorem ex=logic_rewrite(logic_extract(g,term(sep,X,a)),topology_opened(sep,X,a));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem def=set_disjoint_definition(u,b);Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,u)),k=term(boolean.And,h,set_in(w,b));
  Theorem member=topology_subset_member(w,b,a,logic_extract(k,set_subset(b,a)),logic_extract(k,set_in(w,b)));
  Theorem denied=set_disjoint_member(u,a,w,logic_weaken(k,logic_and_right(logic_and_right(at))),logic_extract(k,set_in(w,u)));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(member,denied,boolean.False));
  Theorem disjoint=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  Theorem result=point_separated_intro(X,b,u,logic_and_left(at),logic_and_left(logic_and_right(at)),disjoint);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem point_separated_union(void) {
  require_topology_theorem(topology_state,jordan_challenge("open-intersection"));
  FolFold folds[4];separation_scopes(folds);
  Symbol sep=require_plane_point_separated(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),sides[]={a,b};
  Symbol g=term(boolean.And,term(sep,X,a),term(sep,X,b)),neighborhoods[2];Theorem witnesses[2];
  for(unsigned i=0;i<2;++i){
    Theorem ex=logic_rewrite(logic_extract(g,term(sep,X,sides[i])),topology_opened(sep,X,sides[i]));
    neighborhoods[i]=fol_witness(get_thm(ex)->y,true);witnesses[i]=fol_exists_eliminate(ex);
  }
  Symbol u=set_intersect2(neighborhoods[0],neighborhoods[1]),sum=set_union2(a,b);
  Theorem open=topology_implication("open-intersection",neighborhoods[0],neighborhoods[1],
    bool_implications_conjoin(logic_and_left(witnesses[0]),logic_and_left(witnesses[1])));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(logic_and_right(witnesses[0])),logic_and_left(logic_and_right(witnesses[1]))),
    set_intersection_membership(X,neighborhoods[0],neighborhoods[1]));
  Theorem def=set_disjoint_definition(u,sum);Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,u)),k=term(boolean.And,h,set_in(w,sum));
  Theorem both=logic_rewrite(logic_extract(k,set_in(w,u)),set_intersection_membership(w,neighborhoods[0],neighborhoods[1]));
  Theorem choice=logic_rewrite(logic_extract(k,set_in(w,sum)),set_union2_membership(w,a,b)),cases[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=term(boolean.And,k,set_in(w,sides[i]));
    Theorem absent=set_disjoint_member(neighborhoods[i],sides[i],w,logic_weaken(local,logic_and_right(logic_and_right(witnesses[i]))),logic_weaken(local,i?logic_and_right(both):logic_and_left(both)));
    cases[i]=logic_contradiction(logic_extract(local,set_in(w,sides[i])),absent,boolean.False);
  }
  Theorem absent=topology_negate_after_contradiction(logic_or_cases(choice,cases[0],cases[1]));
  Theorem disjoint=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  Theorem result=point_separated_intro(X,sum,u,open,member,disjoint);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
