/* Relative openness is witnessed by one ambient open set. Keep the witness
 * interface explicit so later separation proofs need not unfold open balls. */
static Theorem relative_intro(Symbol a,Symbol ambient,Symbol witness,
                              Theorem subset,Theorem open,Theorem equation) {
  FolFold intersection,select;
  fol_fold_begin(&intersection,require_intersection(topology_state));
  fol_fold_begin(&select,require_select(topology_state));
  Theorem def=topology_opened(require_plane_open_in(topology_state),a,ambient);
  Symbol ex=topology_application(get_thm(def)->f,boolean.And).y;
  Theorem body=bool_implications_conjoin(open,equation);
  Theorem exists=fol_exists_intro(ex,witness,body);
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(subset,exists),get_thm(def)->f),def);
  fol_fold_end(&select);fol_fold_end(&intersection);return result;
}
static Theorem open_relative(void) {
  FolFold folds[4];open_scopes(folds);
  Symbol open=require_plane_open(topology_state),g=term(boolean.And,unary(open,X),set_subset(X,Y));
  Theorem sub=logic_extract(g,set_subset(X,Y));
  Theorem eq=bool_implication_transitive(sub,set_lattice_selected(false,X,Y));
  Theorem result=relative_intro(X,Y,X,sub,logic_extract(g,unary(open,X)),logic_eq_symmetry(eq));
  close_open_scopes(folds);return result;
}
static Theorem relative_open_ambient(void) {
  require_topology_theorem(topology_state,jordan_challenge("open-intersection"));
  FolFold folds[4];open_scopes(folds);
  FolFold interfold,select;fol_fold_begin(&interfold,require_intersection(topology_state));fol_fold_begin(&select,require_select(topology_state));
  Symbol open=require_plane_open(topology_state),relative=require_plane_open_in(topology_state);
  Symbol g=term(boolean.And,term(relative,X,Y),unary(open,Y));
  Theorem def=logic_rewrite(logic_extract(g,term(relative,X,Y)),topology_opened(relative,X,Y));
  Theorem ex=logic_and_right(def);Symbol w=fol_witness(get_thm(ex)->y,true);
  Theorem at=fol_exists_eliminate(ex);
  Theorem law=topology_truth("open-intersection",w,Y);
  ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  law=proof_as_application(law,boolean.Impl,shape.x,shape.y);
  Theorem intersection=bool_implication_transitive(bool_implications_conjoin(logic_and_left(at),logic_extract(g,unary(open,Y))),law);
  Theorem change=fol_object_congruence(logic_eq_symmetry(logic_and_right(at)),unary(open,context.Bvar0));
  /* openC is unary: object congruence supplies the duplicated argument. */
  Theorem result=logic_eq_rewrite(intersection,change);
  fol_fold_end(&select);fol_fold_end(&interfold);
  close_open_scopes(folds);return result;
}
static Theorem relative_open_self(void) {
  require_topology_theorem(topology_state,jordan_challenge("open-plane"));
  FolFold folds[4];open_scopes(folds);
  Symbol c=require_complex_set(topology_state),g=set_subset(X,c);
  Theorem eq=bool_implication_transitive(logic_assume(g),set_lattice_selected(false,X,c));
  eq=topology_equal_chain(topology_exact_under(g,set_lattice_commutative(false,c,X)),eq);
  Theorem result=relative_intro(X,X,c,logic_from_truth(g,proof_equation(set_subset_reflexive(X))),
    logic_from_truth(g,topology_truth("open-plane",X,Y)),logic_eq_symmetry(eq));
  close_open_scopes(folds);return result;
}
static Theorem relative_open_empty(void) {
  require_topology_theorem(topology_state,jordan_challenge("open-empty"));
  FolFold folds[4];open_scopes(folds);
  Theorem sub=logic_from_truth(boolean.True,proof_equation(set_empty_subset(X)));
  Theorem eq=bool_implication_transitive(sub,set_lattice_selected(false,boolean.False,X));
  Theorem result=relative_intro(boolean.False,X,boolean.False,sub,
    logic_from_truth(boolean.True,topology_truth("open-empty",X,Y)),logic_eq_symmetry(eq));
  close_open_scopes(folds);return logic_close(result);
}
/* The restriction equation uses associativity and comparable selection only:
 * (U intersect B) intersect C = U intersect (B intersect C) = U intersect C. */
static Theorem intersection_right_subset(Symbol a,Symbol b) {
  Symbol inter=set_intersect2(a,b),w=set_subset_witness(inter,b),m=set_in(w,inter);
  Theorem member=logic_and_right(logic_rewrite(logic_assume(m),set_intersection_membership(w,a,b)));
  return logic_close(set_subset_intro(inter,b,logic_from_truth(boolean.True,proof_equation(member))));
}
static Theorem relative_open_restrict(void) {
  FolFold folds[4];open_scopes(folds);
  Symbol inter=require_intersection(topology_state),relative=require_plane_open_in(topology_state);
  FolFold fi,fs;fol_fold_begin(&fi,inter);fol_fold_begin(&fs,require_select(topology_state));
  Symbol a=term(boolean.P0,X,X),b=term(boolean.P1,X,X),c=Y;
  Symbol premise=term(relative,a,b),sub=set_subset(c,b),g=term(boolean.And,premise,sub);
  Theorem ex=logic_and_right(logic_rewrite(logic_extract(g,premise),topology_opened(relative,a,b)));
  Symbol u=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem eq=topology_guarded_argument(inter,logic_and_right(at),c,false);
  eq=topology_equal_chain(eq,topology_exact_under(g,set_lattice_associative(false,u,b,c)));
  Theorem select=bool_implication_transitive(logic_extract(g,sub),set_lattice_selected(false,c,b));
  select=topology_equal_chain(topology_exact_under(g,set_lattice_commutative(false,b,c)),select);
  eq=topology_equal_chain(eq,topology_guarded_argument(inter,select,u,true));
  Theorem contained=logic_from_truth(g,intersection_right_subset(a,c));
  Theorem result=relative_intro(set_intersect2(a,c),c,u,contained,logic_and_left(at),eq);
  fol_fold_end(&fs);fol_fold_end(&fi);close_open_scopes(folds);return result;
}
static Theorem relative_open_transitive(void) {
  require_topology_theorem(topology_state,jordan_challenge("open-intersection"));
  FolFold folds[4];open_scopes(folds);
  Symbol inter=require_intersection(topology_state),relative=require_plane_open_in(topology_state);
  FolFold fi,fs;fol_fold_begin(&fi,inter);fol_fold_begin(&fs,require_select(topology_state));
  Symbol a=term(boolean.P0,X,X),b=term(boolean.P1,X,X),c=Y;
  Symbol ab=term(relative,a,b),bc=term(relative,b,c),g=term(boolean.And,ab,bc);
  Theorem first=logic_rewrite(logic_extract(g,ab),topology_opened(relative,a,b));
  Theorem second=logic_rewrite(logic_extract(g,bc),topology_opened(relative,b,c));
  Theorem subset=topology_subset_chain(a,b,c,topology_matched(logic_and_left(first),set_subset(a,b)),topology_matched(logic_and_left(second),set_subset(b,c)));
  Theorem ex=logic_and_right(first);Symbol u=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  ex=logic_and_right(second);Symbol v=fol_witness(get_thm(ex)->y,true);Theorem bt=fol_exists_eliminate(ex);
  Theorem eq=topology_equal_chain(logic_and_right(at),topology_guarded_argument(inter,logic_and_right(bt),u,true));
  eq=topology_equal_chain(eq,topology_exact_under(g,proof_symm(set_lattice_associative(false,u,v,c))));
  Theorem law=topology_truth("open-intersection",u,v);ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  law=proof_as_application(law,boolean.Impl,shape.x,shape.y);
  Theorem open=bool_implication_transitive(bool_implications_conjoin(logic_and_left(at),logic_and_left(bt)),law);
  Theorem result=relative_intro(a,c,set_intersect2(u,v),subset,open,eq);
  fol_fold_end(&fs);fol_fold_end(&fi);close_open_scopes(folds);return result;
}
static Theorem relative_open_union(void) {
  require_topology_theorem(topology_state,jordan_challenge("open-union"));
  FolFold folds[4];open_scopes(folds);
  Symbol inter=require_intersection(topology_state),relative=require_plane_open_in(topology_state);
  FolFold fi,fs;fol_fold_begin(&fi,inter);fol_fold_begin(&fs,require_select(topology_state));
  Symbol a=term(boolean.P0,X,X),b=term(boolean.P1,X,X),c=Y,s=set_union2(a,b);
  Symbol ac=term(relative,a,c),bc=term(relative,b,c),g=term(boolean.And,ac,bc);
  Theorem parts[2],at[2];Symbol u[2];
  for(unsigned i=0;i<2;++i) {
    parts[i]=logic_rewrite(logic_extract(g,i?bc:ac),topology_opened(relative,i?b:a,c));
    Theorem ex=logic_and_right(parts[i]);u[i]=fol_witness(get_thm(ex)->y,true);at[i]=fol_exists_eliminate(ex);
  }
  Symbol w=set_subset_witness(s,c),h=term(boolean.And,g,set_in(w,s));Theorem branches[2];
  Theorem cases=logic_rewrite(logic_extract(h,set_in(w,s)),set_union2_membership(w,a,b));
  for(unsigned i=0;i<2;++i) {
    Symbol side=i?b:a,m=set_in(w,side),k=term(boolean.And,h,m);
    Theorem sub=logic_weaken(k,topology_matched(logic_and_left(parts[i]),set_subset(side,c)));
    branches[i]=logic_apply(bool_implication_transitive(sub,set_subset_eliminate(w,side,c)),logic_extract(k,m));
  }
  Theorem subset=set_subset_intro(s,c,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem eq=topology_guarded_argument(sets.Union2,logic_and_right(at[0]),b,false);
  eq=topology_equal_chain(eq,topology_guarded_argument(sets.Union2,logic_and_right(at[1]),set_intersect2(u[0],c),true));
  eq=topology_equal_chain(eq,topology_exact_under(g,proof_symm(set_lattice_distributive(false,u[0],u[1],c))));
  Theorem law=topology_truth("open-union",u[0],u[1]);ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  law=proof_as_application(law,boolean.Impl,shape.x,shape.y);
  Theorem open=bool_implication_transitive(bool_implications_conjoin(logic_and_left(at[0]),logic_and_left(at[1])),law);
  Theorem result=relative_intro(s,c,set_union2(u[0],u[1]),subset,open,eq);
  fol_fold_end(&fs);fol_fold_end(&fi);close_open_scopes(folds);return result;
}
/* Restrict the ambient witness's ball directly; no metric properties enter. */
static Theorem relative_open_radius(void) {
  FolFold folds[4];open_scopes(folds);FolFold fi,fs;
  Symbol inter=require_intersection(topology_state),relative=require_plane_open_in(topology_state),ball=require_plane_ball(topology_state);
  fol_fold_begin(&fi,inter);fol_fold_begin(&fs,require_select(topology_state));
  Symbol a=term(boolean.P0,X,X),s=term(boolean.P1,X,X),p=Y;
  Symbol g=term(boolean.And,term(relative,a,s),set_in(p,a));
  Theorem definition=logic_rewrite(logic_extract(g,term(relative,a,s)),topology_opened(relative,a,s));
  Theorem ex=logic_and_right(definition);Symbol u=fol_witness(get_thm(ex)->y,true);
  Theorem at=fol_exists_eliminate(ex),eq=logic_and_right(at);
  Theorem member=logic_eq_rewrite(logic_extract(g,set_in(p,a)),topology_guarded_argument(sets.In,eq,p,true));
  member=logic_and_left(logic_rewrite(member,set_intersection_membership(p,u,s)));
  Theorem radius=open_radius(u,p,logic_and_left(at),member);Symbol r=fol_witness(get_thm(radius)->y,true);
  Theorem witness=fol_exists_eliminate(radius),inside=logic_and_right(witness);
  Symbol b=term(ball,p,r),small=set_intersect2(b,s),w=set_subset_witness(small,a),h=term(boolean.And,g,set_in(w,small));
  Theorem wm=logic_rewrite(logic_extract(h,set_in(w,small)),set_intersection_membership(w,b,s));
  Theorem wu=logic_apply(bool_implication_transitive(logic_weaken(h,inside),set_subset_eliminate(w,b,u)),logic_and_left(wm));
  Theorem target=logic_rewrite_reverse(bool_implications_conjoin(wu,logic_and_right(wm)),set_intersection_membership(w,u,s));
  target=logic_eq_rewrite(target,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(h,eq)),w,true));
  Theorem subset=set_subset_intro(small,a,logic_curry(target));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("relative-open-radius")->recipe);
  ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Theorem result=fol_exists_intro(statement.y,r,bool_implications_conjoin(logic_and_left(witness),subset));
  fol_fold_end(&fs);fol_fold_end(&fi);close_open_scopes(folds);return result;
}
