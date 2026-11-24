/* Cover the compact set by open sets individually avoidable near the external
 * point. Finite-family separation then avoids their entire union. */
static Symbol avoiding_open_family(Symbol p) {
  Symbol body=term(boolean.And,unary(require_plane_open(topology_state),context.Bvar0),
    term(require_plane_point_separated(topology_state),ctx_lift(p),context.Bvar0));
  return set_select(set_powerset(require_complex_set(topology_state)),body);
}
static Theorem avoiding_family_member(Symbol u,Symbol p) {
  Symbol f=avoiding_open_family(p),c=require_complex_set(topology_state);ThmBody d=topology_application(f,require_select(topology_state));
  return topology_chain(set_select_membership(u,d.x,d.y),proof_congruence(boolean.And,
    proof_symm(set_powerset_membership(u,c)),fol_evaluate(u,d.y)));
}
static Theorem compact_point_separation(void) {
  const char *deps[]={"plane-hausdorff","point-separated-finite","point-separated-subset"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold basic[4],folds[4],select;compact_scopes(basic);separation_scopes(folds);fol_fold_begin(&select,require_select(topology_state));
  Symbol p=X,s=Y,c=require_complex_set(topology_state),compact=require_plane_compact(topology_state),open=require_plane_open(topology_state);
  Symbol outside=unary(boolean.Not,set_in(p,s)),g=term(boolean.And,unary(compact,s),term(boolean.And,set_in(p,c),outside));
  Theorem comp=logic_rewrite(logic_extract(g,unary(compact,s)),topology_opened(compact,s,s));
  Symbol family=avoiding_open_family(p),w=set_subset_witness(s,set_bigunion(family)),h=term(boolean.And,g,set_in(w,s));
  Theorem wc=topology_subset_member(w,s,c,logic_weaken(h,logic_and_left(comp)),logic_extract(h,set_in(w,s)));
  Symbol same=eq_value(p,w),k=term(boolean.And,h,same);
  Theorem impossible=logic_eq_rewrite(logic_extract(k,set_in(w,s)),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_extract(k,same)),s,false));
  Theorem different=topology_negate_after_contradiction(logic_contradiction(impossible,logic_extract(k,outside),boolean.False));
  Theorem ex=topology_implication("plane-hausdorff",p,w,bool_implications_conjoin(bool_implications_conjoin(logic_extract(h,set_in(p,c)),wc),different));
  Symbol pair=fol_witness(get_thm(ex)->y,true),u=unary(boolean.P0,pair),v=unary(boolean.P1,pair);Theorem at=fol_exists_eliminate(ex);
  Theorem opens=logic_and_left(at),rest=logic_and_right(at),members=logic_and_left(rest);
  Theorem separated=point_separated_intro(p,v,u,logic_and_left(opens),logic_and_left(members),logic_and_right(rest));
  Theorem vc=logic_and_left(logic_rewrite(logic_and_right(opens),topology_opened(open,v,v)));
  Theorem fm=logic_rewrite_reverse(bool_implications_conjoin(vc,bool_implications_conjoin(logic_and_right(opens),separated)),avoiding_family_member(v,p));
  Theorem covered=fol_exists_intro(get_thm(bigunion_membership(w,family))->f,v,bool_implications_conjoin(fm,logic_and_right(members)));
  covered=logic_rewrite_reverse(covered,bigunion_membership(w,family));
  Theorem subset=set_subset_intro(s,set_bigunion(family),logic_curry(covered));
  Theorem coverdef=topology_opened(require_plane_open_cover(topology_state),s,family);Symbol all=topology_application(get_thm(coverdef)->f,boolean.And).y;
  w=fol_witness(all,false);h=term(boolean.And,g,set_in(w,family));
  Theorem props=logic_rewrite(logic_extract(h,set_in(w,family)),avoiding_family_member(w,p));
  Theorem every=fol_all_intro(all,logic_curry(logic_and_left(logic_and_right(props))));
  Theorem cover=logic_rewrite_reverse(bool_implications_conjoin(subset,every),coverdef);
  Theorem subcover=logic_apply(fol_all_eliminate(logic_and_right(comp),family),cover);
  ex=logic_rewrite(subcover,topology_opened(require_plane_finite_subcover(topology_state),s,family));
  Symbol selected=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex);
  all=separated_family(p,selected);w=fol_witness(all,false);h=term(boolean.And,g,set_in(w,selected));
  fm=topology_subset_member(w,selected,family,logic_weaken(h,logic_and_left(logic_and_right(chosen))),logic_extract(h,set_in(w,selected)));
  props=logic_rewrite(fm,avoiding_family_member(w,p));
  every=fol_all_intro(all,logic_curry(logic_and_right(logic_and_right(props))));
  separated=topology_implication("point-separated-finite",p,selected,
    bool_implications_conjoin(logic_extract(g,set_in(p,c)),bool_implications_conjoin(logic_and_left(chosen),every)));
  Theorem result=topology_implication("point-separated-subset",p,term(boolean.Pair,set_bigunion(selected),s),
    bool_implications_conjoin(separated,logic_and_right(logic_and_right(chosen))));
  fol_fold_end(&select);for(int i=3;i>=0;--i)fol_fold_end(folds+i);compact_end(basic);return result;
}
static Theorem plane_complement_member(Symbol p,Symbol a) {
  Theorem def=topology_opened(require_plane_complement(topology_state),a,a);ThmBody d=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem t=topology_chain(proof_congruence(sets.In,proof_refl(p),def),set_select_membership(p,d.x,d.y));
  return topology_chain(t,proof_congruence(boolean.And,proof_refl(set_in(p,d.x)),fol_evaluate(p,d.y)));
}
Theorem topology_complement_member(Symbol p,Symbol a) {return plane_complement_member(p,a);}
static Theorem compact_closed(void) {
  require_topology_theorem(topology_state,jordan_challenge("compact-point-separation"));
  FolFold basics[4],topology_separation[4];open_scopes(basics);separation_scopes(topology_separation);
  Symbol compact=require_plane_compact(topology_state),closed=require_plane_closed(topology_state),complement=require_plane_complement(topology_state),c=require_complex_set(topology_state);
  FolFold compactfold,complementfold;fol_fold_begin(&compactfold,compact);fol_fold_begin(&complementfold,complement);
  Symbol g=unary(compact,X),other=unary(complement,X);
  Theorem typed=logic_and_left(logic_rewrite(logic_assume(g),topology_opened(compact,X,X)));
  Theorem def=topology_opened(require_plane_open(topology_state),other,other);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,p=fol_witness(all,false),h=term(boolean.And,g,set_in(p,other));
  Theorem pm=logic_rewrite(logic_extract(h,set_in(p,other)),plane_complement_member(p,X));
  Theorem separated=topology_implication("compact-point-separation",p,X,bool_implications_conjoin(logic_extract(h,g),pm));
  Theorem ex=logic_rewrite(separated,topology_opened(require_plane_point_separated(topology_state),p,X));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem uc=logic_and_left(logic_rewrite(logic_and_left(at),topology_opened(require_plane_open(topology_state),u,u)));
  Symbol w=set_subset_witness(u,other),k=term(boolean.And,h,set_in(w,u));
  Theorem wc=topology_subset_member(w,u,c,logic_weaken(k,uc),logic_extract(k,set_in(w,u)));
  Theorem absent=set_disjoint_member(u,X,w,logic_weaken(k,logic_and_right(logic_and_right(at))),logic_extract(k,set_in(w,u)));
  Theorem inside=logic_rewrite_reverse(bool_implications_conjoin(wc,absent),plane_complement_member(w,X));
  Theorem inclusion=set_subset_intro(u,other,logic_curry(inside));
  ex=open_radius(u,p,logic_and_left(at),logic_and_left(logic_and_right(at)));
  Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex);
  Theorem small=topology_subset_chain(term(require_plane_ball(topology_state),p,r),u,other,logic_and_right(radius),inclusion);
  ThmBody instance=topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Theorem local=fol_exists_intro(instance.y,r,bool_implications_conjoin(logic_and_left(radius),small));
  Theorem every=fol_all_intro(all,logic_curry(local));
  Theorem compdef=topology_opened(complement,X,X);ThmBody select=topology_application(get_thm(compdef)->f,require_select(topology_state));
  Theorem contained=topology_chain(proof_equation(set_select_subset(select.x,select.y)),proof_congruence(sets.Subset,proof_symm(compdef),proof_refl(c)));
  Theorem openness=logic_rewrite_reverse(bool_implications_conjoin(logic_from_truth(g,contained),every),def);
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(typed,openness),topology_opened(closed,X,X));
  fol_fold_end(&complementfold);fol_fold_end(&compactfold);
  for(int i=3;i>=0;--i)fol_fold_end(topology_separation+i);
  close_open_scopes(basics);return result;
}
