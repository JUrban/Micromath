static Symbol ball_family_body(void) {
  return term(require_plane_ball(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
}
static Symbol positive_index_radii(Symbol indices) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(indices)),radius_positive(unary(boolean.P1,context.Bvar0)));
}
static Symbol lower_index_radii(Symbol indices,Symbol delta) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(indices)),term(require_real_le(topology_state),ctx_lift(delta),unary(boolean.P1,context.Bvar0)));
}
/* Keep selection and the common lower bound together, so downstream cover
 * arguments never have to rebuild the finite radius image. */
static Theorem compact_ball_cover_radius(void) {
  const char *deps[]={"finite-positive-lower-bound","finite-subcover-indexed","ball-open"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-image"));
  FolFold basics[4],folds[12],imagefold,openfold;compact_scopes(basics);topology_uniform_scopes(folds);
  fol_fold_begin(&openfold,require_plane_open(topology_state));fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol compact=require_plane_compact(topology_state),ball=require_plane_ball(topology_state),body=ball_family_body(),family=set_image(Y,body);
  Symbol cover=set_subset(X,set_bigunion(family)),positives=positive_index_radii(Y),g=term(boolean.And,unary(compact,X),term(boolean.And,cover,positives));
  Symbol openness=quant_all_implies(set_in(context.Bvar0,ctx_lift(family)),unary(require_plane_open(topology_state),context.Bvar0));
  Symbol u=fol_witness(openness,false),h=term(boolean.And,g,set_in(u,family));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(u,family)),set_image_membership(u,Y,body));
  Symbol i=fol_witness(get_thm(ex)->y,true),p=unary(boolean.P0,i),r=unary(boolean.P1,i);Theorem origin=fol_exists_eliminate(ex);
  origin=topology_matched(origin,term(boolean.And,set_in(i,Y),eq_value(u,term(ball,p,r))));
  Theorem open=logic_from_truth(h,topology_truth("ball-open",p,r));
  open=logic_eq_rewrite(open,fol_predicate_congruence(logic_eq_symmetry(logic_and_right(origin)),unary(require_plane_open(topology_state),context.Bvar0)));
  Theorem openall=fol_all_intro(openness,logic_curry(open));
  Theorem cov=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(g,cover),openall),topology_opened(require_plane_open_cover(topology_state),X,family));
  Theorem compactparts=logic_rewrite(logic_extract(g,unary(compact,X)),topology_opened(compact,X,X));
  Theorem finite=logic_apply(fol_all_eliminate(logic_and_right(compactparts),family),cov);
  Theorem selected=topology_implication("finite-subcover-indexed",term(boolean.Pair,X,Y),body,finite);
  Symbol j=fol_witness(get_thm(selected)->y,true);Theorem jp=fol_exists_eliminate(selected);
  jp=topology_matched(jp,term(boolean.And,unary(require_finite(topology_state),j),term(boolean.And,set_subset(j,Y),set_subset(X,set_bigunion(set_image(j,body))))));
  Symbol radiusbody=unary(boolean.P1,context.Bvar0),radii=set_image(j,radiusbody);
  Theorem law=topology_cardinal_truth("finite-image",j,radiusbody);ThmBody implication=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem finite_radii=bool_implication_transitive(topology_matched(logic_and_left(jp),implication.x),proof_as_application(law,boolean.Impl,implication.x,implication.y));
  Symbol positiveall=radius_all_positive(radii),v=fol_witness(positiveall,false);h=term(boolean.And,g,set_in(v,radii));
  ex=logic_rewrite(logic_extract(h,set_in(v,radii)),set_image_membership(v,j,radiusbody));
  i=fol_witness(get_thm(ex)->y,true);origin=fol_exists_eliminate(ex);r=unary(boolean.P1,i);
  origin=topology_matched(origin,term(boolean.And,set_in(i,j),eq_value(v,r)));
  Theorem ini=topology_subset_member(i,j,Y,logic_weaken(h,logic_and_left(logic_and_right(jp))),logic_and_left(origin));
  Theorem positive=logic_apply(fol_all_eliminate(logic_extract(h,positives),i),ini);
  positive=logic_eq_rewrite(positive,fol_predicate_congruence(logic_eq_symmetry(logic_and_right(origin)),radius_positive(context.Bvar0)));
  Theorem allpositive=fol_all_intro(positiveall,logic_curry(positive));
  Theorem lower=topology_implication("finite-positive-lower-bound",radii,radii,bool_implications_conjoin(finite_radii,allpositive));
  Symbol delta=fol_witness(get_thm(lower)->y,true);Theorem dp=fol_exists_eliminate(lower);
  Symbol bound=lower_index_radii(j,delta);i=fol_witness(bound,false);h=term(boolean.And,g,set_in(i,j));r=unary(boolean.P1,i);
  Theorem inradii=image_value_member(j,radiusbody,i,r,logic_extract(h,set_in(i,j)));
  Theorem dr=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(dp)),r),inradii);
  Theorem bounds=fol_all_intro(bound,logic_curry(dr));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("compact-ball-cover-radius")->recipe);
  Symbol exists=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(exists,term(boolean.Pair,delta,j),bool_implications_conjoin(logic_and_left(dp),bool_implications_conjoin(jp,bounds)));
  fol_fold_end(&imagefold);fol_fold_end(&openfold);topology_uniform_end(folds);compact_end(basics);return result;
}
