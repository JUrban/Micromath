/* The converse to the local ball criterion uses a set of all suitable ambient
 * open neighborhoods. This avoids a new choice function for every application. */
static Symbol local_open_family(Symbol a,Symbol s) {
  Symbol u=context.Bvar0;
  Symbol predicate=term(boolean.And,unary(require_plane_open(topology_state),u),
    set_subset(set_intersect2(u,ctx_lift(s)),ctx_lift(a)));
  return set_select(set_powerset(require_complex_set(topology_state)),predicate);
}
static Theorem local_family_member(Symbol u,Symbol a,Symbol s) {
  Symbol family=local_open_family(a,s),c=require_complex_set(topology_state);
  ThmBody def=topology_application(family,require_select(topology_state));
  Theorem t=set_select_membership(u,def.x,def.y);
  Theorem at=fol_evaluate(u,def.y);
  return topology_chain(t,proof_congruence(boolean.And,proof_symm(set_powerset_membership(u,c)),at));
}
static Theorem local_open_converse(Symbol a,Symbol s,Symbol condition) {
  Symbol g=condition,c=require_complex_set(topology_state),open=require_plane_open(topology_state),ball=require_plane_ball(topology_state);
  Theorem given=logic_assume(g),subset=logic_and_left(given),rest=logic_and_right(given),typed=logic_and_left(rest),local=logic_and_right(rest);
  Symbol family=local_open_family(a,s),u=set_bigunion(family),inter=set_intersect2(u,s);
  /* Every member of the family is open, so its union is open. */
  Theorem law=topology_truth("open-bigunion",family,family);
  ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  Symbol w=fol_witness(shape.x,false),h=term(boolean.And,g,set_in(w,family));
  Theorem props=logic_rewrite(logic_extract(h,set_in(w,family)),local_family_member(w,a,s));
  Theorem every=fol_all_intro(shape.x,logic_curry(logic_and_left(logic_and_right(props))));
  Theorem openness=bool_implication_transitive(every,proof_as_application(law,boolean.Impl,shape.x,shape.y));
  /* Each point in A belongs to one of its positive-radius neighborhoods. */
  Symbol p=set_subset_witness(a,inter),k=term(boolean.And,g,set_in(p,a));
  Theorem pm=logic_extract(k,set_in(p,a));
  Theorem ex=logic_apply(fol_all_eliminate(logic_weaken(k,local),p),pm);
  Symbol r=fol_witness(get_thm(ex)->y,true);Theorem radius=fol_exists_eliminate(ex),positive=logic_and_right(logic_and_left(radius));
  Symbol neighborhood=term(ball,p,r);
  Theorem openball=topology_truth("ball-open",p,r);
  Theorem balltyped=logic_and_left(logic_rewrite(logic_from_truth(k,openball),topology_opened(open,neighborhood,neighborhood)));
  Theorem fm=logic_rewrite_reverse(bool_implications_conjoin(balltyped,bool_implications_conjoin(logic_from_truth(k,openball),logic_and_right(radius))),local_family_member(neighborhood,a,s));
  Theorem pc=topology_subset_member(p,a,c,logic_weaken(k,typed),pm);
  Theorem close=logic_rewrite(positive,proof_congruence(require_real_less(topology_state),proof_symm(distance_self(p)),proof_refl(r)));
  Theorem pb=logic_rewrite_reverse(bool_implications_conjoin(pc,close),ball_membership(p,p,r));
  Theorem member=fol_exists_intro(get_thm(bigunion_membership(p,family))->f,neighborhood,bool_implications_conjoin(fm,pb));
  member=logic_rewrite_reverse(member,bigunion_membership(p,family));
  Theorem ps=topology_subset_member(p,a,s,logic_weaken(k,subset),pm);
  member=logic_rewrite_reverse(bool_implications_conjoin(member,ps),set_intersection_membership(p,u,s));
  Theorem forward=set_subset_intro(a,inter,logic_curry(member));
  /* Conversely, each chosen neighborhood meets S only inside A. */
  p=set_subset_witness(inter,a);k=term(boolean.And,g,set_in(p,inter));
  Theorem parts=logic_rewrite(logic_extract(k,set_in(p,inter)),set_intersection_membership(p,u,s));
  ex=logic_rewrite(logic_and_left(parts),bigunion_membership(p,family));
  w=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  props=logic_rewrite(logic_and_left(at),local_family_member(w,a,s));
  Symbol small=set_intersect2(w,s);
  Theorem inside=logic_rewrite_reverse(bool_implications_conjoin(logic_and_right(at),logic_and_right(parts)),set_intersection_membership(p,w,s));
  member=topology_subset_member(p,small,a,logic_and_right(logic_and_right(props)),inside);
  Theorem reverse=set_subset_intro(inter,a,logic_curry(member));
  Theorem equation=logic_rewrite(topology_matched(bool_implications_conjoin(forward,reverse),term(boolean.And,set_subset(a,inter),set_subset(inter,a))),set_extensionality(a,inter));
  return relative_intro(a,s,u,subset,openness,equation);
}
static Theorem relative_open_local(void) {
  const char *deps[]={"relative-open-radius","ball-open","open-bigunion","distance-zero"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold basics[4];open_scopes(basics);
  Symbol ops[]={require_plane_open_in(topology_state),require_intersection(topology_state),require_select(topology_state)};FolFold folds[3];
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("relative-open-local")->recipe);
  ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,equality_axioms.Eq);
  Symbol relative=statement.x,condition=statement.y;
  Theorem def=logic_rewrite(logic_assume(relative),topology_opened(ops[0],X,Y)),sub=logic_and_left(def);
  Theorem ex=logic_and_right(def);Symbol u=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Symbol c=require_complex_set(topology_state),w=set_subset_witness(X,c),g=term(boolean.And,relative,set_in(w,X));
  Theorem inside=logic_eq_rewrite(logic_extract(g,set_in(w,X)),topology_guarded_argument(sets.In,logic_weaken(g,logic_and_right(at)),w,true));
  inside=logic_and_left(logic_rewrite(inside,set_intersection_membership(w,u,Y)));
  Theorem uc=logic_and_left(logic_rewrite(logic_weaken(g,logic_and_left(at)),topology_opened(require_plane_open(topology_state),u,u)));
  Theorem typed=set_subset_intro(X,c,logic_curry(topology_subset_member(w,u,c,uc,inside)));
  Symbol all=topology_application(topology_application(condition,boolean.And).y,boolean.And).y,p=fol_witness(all,false);
  g=term(boolean.And,relative,set_in(p,X));
  Theorem radius=topology_implication("relative-open-radius",term(boolean.Pair,X,Y),p,logic_assume(g));
  Theorem local=fol_all_intro(all,logic_curry(radius));
  Theorem forward=topology_matched(bool_implications_conjoin(sub,bool_implications_conjoin(typed,local)),condition);
  Theorem reverse=local_open_converse(X,Y,condition);
  Theorem result=eq_introduce(bool_implies_antisymm(forward,reverse));
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  close_open_scopes(basics);return result;
}

/* Canonical open representatives let cover proofs use an image family, rather
 * than choosing a new ambient witness at every point or every application. */
static Theorem open_envelope(void) {
  require_topology_theorem(topology_state,jordan_challenge("open-bigunion"));
  FolFold folds[4];open_scopes(folds);
  FolFold inter,select;fol_fold_begin(&inter,require_intersection(topology_state));fol_fold_begin(&select,require_select(topology_state));
  Symbol family=local_open_family(X,Y),envelope=require_plane_open_envelope(topology_state);
  Theorem law=topology_truth("open-bigunion",family,family);
  ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  Symbol w=fol_witness(shape.x,false),g=term(boolean.And,boolean.True,set_in(w,family));
  Theorem props=logic_rewrite(logic_extract(g,set_in(w,family)),local_family_member(w,X,Y));
  Theorem every=fol_all_intro(shape.x,logic_curry(logic_and_left(logic_and_right(props))));
  Theorem result=logic_close(bool_implication_transitive(every,proof_as_application(law,boolean.Impl,shape.x,shape.y)));
  Theorem named=topology_opened(envelope,X,Y);
  named=topology_chain(named,fol_equal(get_thm(named)->f,set_bigunion(family)));
  result=topology_chain(result,proof_diagonal_congruence(require_plane_open(topology_state),proof_symm(named)));
  fol_fold_end(&select);fol_fold_end(&inter);close_open_scopes(folds);return result;
}
static Theorem relative_open_envelope(void) {
  FolFold basics[4];open_scopes(basics);
  FolFold folds[3];Symbol ops[]={require_plane_open_in(topology_state),require_intersection(topology_state),require_select(topology_state)};
  for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol a=X,s=Y,g=term(ops[0],a,s),family=local_open_family(a,s),u=set_bigunion(family),inter=set_intersect2(u,s);
  Theorem given=logic_rewrite(logic_assume(g),topology_opened(ops[0],a,s));
  Theorem ex=logic_and_right(given);Symbol original=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem typed=logic_and_left(logic_rewrite(logic_and_left(at),topology_opened(require_plane_open(topology_state),original,original)));
  Theorem contained=logic_eq_rewrite(logic_from_truth(g,proof_equation(set_subset_reflexive(a))),
    topology_guarded_argument(sets.Subset,logic_and_right(at),a,false));
  Theorem in_family=logic_rewrite_reverse(bool_implications_conjoin(typed,
    bool_implications_conjoin(logic_and_left(at),contained)),local_family_member(original,a,s));
  Theorem enlarged=bigunion_contains(original,family,in_family);
  Symbol p=set_subset_witness(a,inter),h=term(boolean.And,g,set_in(p,a));
  Theorem parts=logic_rewrite(logic_eq_rewrite(logic_extract(h,set_in(p,a)),
    topology_guarded_argument(sets.In,logic_weaken(h,logic_and_right(at)),p,true)),set_intersection_membership(p,original,s));
  Theorem member=topology_subset_member(p,original,u,logic_weaken(h,enlarged),logic_and_left(parts));
  member=logic_rewrite_reverse(bool_implications_conjoin(member,logic_and_right(parts)),set_intersection_membership(p,u,s));
  Theorem forward=set_subset_intro(a,inter,logic_curry(member));
  p=set_subset_witness(inter,a);h=term(boolean.And,g,set_in(p,inter));
  parts=logic_rewrite(logic_extract(h,set_in(p,inter)),set_intersection_membership(p,u,s));
  ex=logic_rewrite(logic_and_left(parts),bigunion_membership(p,family));
  Symbol w=fol_witness(get_thm(ex)->y,true);Theorem origin=fol_exists_eliminate(ex);
  Theorem props=logic_rewrite(logic_and_left(origin),local_family_member(w,a,s));
  member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_right(origin),logic_and_right(parts)),set_intersection_membership(p,w,s));
  member=topology_subset_member(p,set_intersect2(w,s),a,logic_and_right(logic_and_right(props)),member);
  Theorem backward=set_subset_intro(inter,a,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(a,inter));
  Theorem named=topology_opened(require_plane_open_envelope(topology_state),a,s);
  named=topology_chain(named,fol_equal(get_thm(named)->f,u));
  result=logic_rewrite_reverse(result,proof_congruence(equality_axioms.Eq,proof_refl(a),proof_congruence(require_intersection(topology_state),named,proof_refl(s))));
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  close_open_scopes(basics);return result;
}
