static Theorem closed_point_ball(void) {
  require_topology_theorem(topology_state,jordan_challenge("positive-radius-split"));
  FolFold folds[12],openfold,compfold;topology_uniform_scopes(folds);fol_fold_begin(&openfold,require_plane_open(topology_state));fol_fold_begin(&compfold,require_plane_complement(topology_state));
  Symbol closed=require_plane_closed(topology_state),comp=require_plane_complement(topology_state),other=unary(comp,Y),ball=require_plane_ball(topology_state),add=require_real_add(topology_state);
  Symbol g=term(boolean.And,unary(closed,Y),set_in(X,other));
  Theorem properties=logic_rewrite(logic_extract(g,unary(closed,Y)),topology_opened(closed,Y,Y));
  Theorem ex=open_radius(other,X,logic_and_right(properties),logic_extract(g,set_in(X,other)));
  Symbol delta=fol_witness(get_thm(ex)->y,true);Theorem dp=fol_exists_eliminate(ex);
  ex=topology_implication("positive-radius-split",delta,delta,logic_and_right(logic_and_left(dp)));
  Symbol r=fol_witness(get_thm(ex)->y,true);Theorem rp=fol_exists_eliminate(ex);
  Theorem inclusion=ball_radius_monotone(X,term(add,r,r),delta,logic_and_right(rp));
  inclusion=topology_subset_chain(term(ball,X,term(add,r,r)),term(ball,X,delta),other,inclusion,logic_and_right(dp));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("closed-point-ball")->recipe);
  Symbol exists=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(exists,r,bool_implications_conjoin(logic_and_left(rp),inclusion));
  fol_fold_end(&compfold);fol_fold_end(&openfold);topology_uniform_end(folds);return result;
}
static Theorem ball_complement_gap(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-triangle"));require_topology_theorem(topology_state,jordan_challenge("distance-symmetric"));
  FolFold folds[12],compfold;topology_uniform_scopes(folds);fol_fold_begin(&compfold,require_plane_complement(topology_state));
  Symbol p=unary(boolean.P0,X),r=unary(boolean.P1,X),d=require_plane_distance(topology_state),ball=require_plane_ball(topology_state),add=require_real_add(topology_state),lt=require_real_less(topology_state);
  Symbol c=require_complex_set(topology_state),other=unary(require_plane_complement(topology_state),Y),small=term(ball,p,r),large=term(ball,p,term(add,r,r));
  Symbol typed=set_subset(Y,c),sub=set_subset(large,other),g=term(boolean.And,typed,sub);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("ball-complement-gap")->recipe),all=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Symbol pair=fol_witness(all,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),h=term(boolean.And,g,term(boolean.And,set_in(a,small),set_in(b,Y)));
  Symbol ab=term(d,a,b),bad=term(lt,ab,r),k=term(boolean.And,h,bad);
  Theorem near=logic_and_right(logic_rewrite(logic_extract(k,set_in(a,small)),ball_membership(a,p,r)));
  Theorem ba=logic_rewrite(logic_extract(k,bad),proof_congruence(lt,topology_exact_truth(topology_truth("distance-symmetric",a,b)),proof_refl(r)));
  Theorem sum=weak_strict_sum(term(d,b,a),r,term(d,a,p),r,topology_strict_to_weak(term(d,b,a),r,ba),near);
  Theorem tri=logic_from_truth(k,topology_truth("distance-triangle",term(boolean.Pair,b,a),p));
  near=topology_weak_strict(term(d,b,p),term(add,term(d,b,a),term(d,a,p)),term(add,r,r),tri,sum);
  Theorem bc=topology_subset_member(b,Y,c,logic_extract(k,typed),logic_extract(k,set_in(b,Y)));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(bc,near),ball_membership(b,p,term(add,r,r)));
  member=topology_subset_member(b,large,other,logic_extract(k,sub),member);
  Theorem absent=logic_and_right(logic_rewrite(member,plane_complement_member(b,Y)));
  Theorem negative=topology_negate_after_contradiction(logic_contradiction(logic_extract(k,set_in(b,Y)),absent,boolean.False));
  Theorem lower=logic_rewrite(negative,not_less(ab,r));
  Theorem result=fol_all_intro(all,logic_curry(lower));fol_fold_end(&compfold);topology_uniform_end(folds);return result;
}
static Symbol avoiding_ball_indices(Symbol a,Symbol b) {
  Symbol v=context.Bvar0,p=unary(boolean.P0,v),r=unary(boolean.P1,v),add=require_real_add(topology_state),ball=require_plane_ball(topology_state);
  Symbol other=unary(require_plane_complement(topology_state),ctx_lift(b));
  Symbol property=term(boolean.And,radius_positive(r),set_subset(term(ball,p,term(add,r,r)),other));
  return set_select(term(sets.CartProd,a,require_real_set(topology_state)),property);
}
static Theorem avoiding_ball_index_member(Symbol a,Symbol b,Symbol i) {
  ThmBody def=topology_application(avoiding_ball_indices(a,b),require_select(topology_state));
  return topology_chain(set_select_membership(i,def.x,def.y),proof_congruence(boolean.And,proof_refl(set_in(i,def.x)),fol_evaluate(i,def.y)));
}
static Theorem compact_closed_separation(void) {
  const char *deps[]={"closed-point-ball","ball-complement-gap","compact-ball-cover-radius","distance-zero"};
  for(unsigned n=0;n<4;++n)require_topology_theorem(topology_state,jordan_challenge(deps[n]));
  FolFold basics[4],folds[12],compfold,selectfold,imagefold;compact_scopes(basics);topology_uniform_scopes(folds);
  fol_fold_begin(&compfold,require_plane_complement(topology_state));fol_fold_binder_begin(&selectfold,require_select(topology_state),2);fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol compact=require_plane_compact(topology_state),closed=require_plane_closed(topology_state),separated=require_plane_metric_separated(topology_state),ball=require_plane_ball(topology_state),d=require_plane_distance(topology_state);
  Symbol c=require_complex_set(topology_state),reals=require_real_set(topology_state),g=term(boolean.And,unary(compact,X),term(boolean.And,unary(closed,Y),set_disjoint(X,Y)));
  Theorem xc=logic_and_left(logic_rewrite(logic_extract(g,unary(compact,X)),topology_opened(compact,X,X)));
  Theorem yc=logic_and_left(logic_rewrite(logic_extract(g,unary(closed,Y)),topology_opened(closed,Y,Y)));
  Symbol indices=avoiding_ball_indices(X,Y),body=ball_family_body(),family=set_image(indices,body),x=set_subset_witness(X,set_bigunion(family)),h=term(boolean.And,g,set_in(x,X));
  Theorem xm=logic_extract(h,set_in(x,X)),typed=topology_subset_member(x,X,c,logic_weaken(h,xc),xm);
  Theorem absent=set_disjoint_member(X,Y,x,logic_extract(h,set_disjoint(X,Y)),xm);
  Theorem outside=logic_rewrite_reverse(bool_implications_conjoin(typed,absent),plane_complement_member(x,Y));
  Theorem ex=topology_implication("closed-point-ball",x,Y,bool_implications_conjoin(logic_extract(h,unary(closed,Y)),outside));
  Symbol r=fol_witness(get_thm(ex)->y,true),i=term(boolean.Pair,x,r),neighborhood=term(ball,x,r);Theorem rp=fol_exists_eliminate(ex);
  Theorem productlaw=set_product_membership(i,X,reals),shape=logic_from_truth(h,proof_equation(eq_introduce(proof_refl(i))));
  Theorem coords=bool_implications_conjoin(xm,real_member(logic_and_left(logic_and_left(rp)),r));
  Theorem inproduct=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(shape,coords),get_thm(productlaw)->f),productlaw);
  Theorem indexlaw=avoiding_ball_index_member(X,Y,i);
  Theorem ini=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(inproduct,rp),get_thm(indexlaw)->f),indexlaw);
  Theorem infamily=image_value_member(indices,body,i,neighborhood,ini);
  Theorem near=logic_rewrite_reverse(logic_and_right(logic_and_left(rp)),proof_congruence(require_real_less(topology_state),distance_self(x),proof_refl(r)));
  Theorem inball=logic_rewrite_reverse(bool_implications_conjoin(typed,near),ball_membership(x,x,r));
  Theorem unionlaw=bigunion_membership(x,family);
  Theorem covered=logic_rewrite_reverse(fol_exists_intro(get_thm(unionlaw)->f,neighborhood,bool_implications_conjoin(infamily,inball)),unionlaw);
  Theorem covers=set_subset_intro(X,set_bigunion(family),logic_curry(covered));
  Symbol positives=positive_index_radii(indices);i=fol_witness(positives,false);h=term(boolean.And,g,set_in(i,indices));
  Theorem props=logic_rewrite(logic_extract(h,set_in(i,indices)),avoiding_ball_index_member(X,Y,i));
  Theorem allpositive=fol_all_intro(positives,logic_curry(logic_and_left(logic_and_right(props))));
  Theorem selected=topology_implication("compact-ball-cover-radius",X,indices,bool_implications_conjoin(logic_extract(g,unary(compact,X)),bool_implications_conjoin(covers,allpositive)));
  Symbol chosen=fol_witness(get_thm(selected)->y,true),delta=unary(boolean.P0,chosen),j=unary(boolean.P1,chosen);Theorem parts=fol_exists_eliminate(selected);
  Theorem dp=logic_and_left(parts),jp=logic_and_left(logic_and_right(parts)),bounds=logic_and_right(logic_and_right(parts));
  Symbol selectedballs=set_image(j,body);jp=topology_matched(jp,term(boolean.And,unary(require_finite(topology_state),j),term(boolean.And,set_subset(j,indices),set_subset(X,set_bigunion(selectedballs)))));
  Theorem outer=topology_opened(separated,X,Y);Symbol exists=topology_application(topology_application(get_thm(outer)->f,boolean.And).y,boolean.And).y;
  Symbol every=topology_application(get_thm(fol_evaluate(delta,fol_body(exists,true)))->f,boolean.And).y,pair=fol_witness(every,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair);
  h=term(boolean.And,g,term(boolean.And,set_in(a,X),set_in(b,Y)));
  covered=topology_subset_member(a,X,set_bigunion(selectedballs),logic_weaken(h,logic_and_right(logic_and_right(jp))),logic_extract(h,set_in(a,X)));
  ex=logic_rewrite(covered,bigunion_membership(a,selectedballs));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem chosenball=fol_exists_eliminate(ex);
  ex=logic_rewrite(logic_and_left(chosenball),set_image_membership(u,j,body));i=fol_witness(get_thm(ex)->y,true);Theorem origin=fol_exists_eliminate(ex);
  Symbol center=unary(boolean.P0,i);r=unary(boolean.P1,i);neighborhood=term(ball,center,r);
  origin=topology_matched(origin,term(boolean.And,set_in(i,j),eq_value(u,neighborhood)));
  ini=topology_subset_member(i,j,indices,logic_weaken(h,logic_and_left(logic_and_right(jp))),logic_and_left(origin));
  props=logic_rewrite(ini,avoiding_ball_index_member(X,Y,i));
  inball=logic_eq_rewrite(logic_and_right(chosenball),topology_guarded_argument(sets.In,logic_and_right(origin),a,true));
  Theorem gap=topology_implication("ball-complement-gap",term(boolean.Pair,center,r),Y,bool_implications_conjoin(logic_weaken(h,yc),logic_and_right(logic_and_right(props))));
  gap=fol_all_eliminate(gap,term(boolean.Pair,a,b));
  gap=logic_apply(gap,topology_matched(bool_implications_conjoin(inball,logic_extract(h,set_in(b,Y))),topology_application(get_thm(gap)->y,boolean.Impl).x));
  Theorem dr=logic_apply(fol_all_eliminate(logic_weaken(h,bounds),i),logic_and_left(origin));
  Theorem result=topology_transitive(delta,r,term(d,a,b),dr,gap);
  result=fol_all_intro(every,logic_curry(result));
  result=fol_exists_intro(exists,delta,bool_implications_conjoin(dp,result));
  result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(xc,bool_implications_conjoin(yc,result)),get_thm(outer)->f),outer);
  fol_fold_end(&imagefold);fol_fold_end(&selectfold);fol_fold_end(&compfold);topology_uniform_end(folds);compact_end(basics);return result;
}
static Theorem compact_metric_separation(void) {
  require_topology_theorem(topology_state,jordan_challenge("compact-closed"));require_topology_theorem(topology_state,jordan_challenge("compact-closed-separation"));
  Symbol compact=require_plane_compact(topology_state),g=term(boolean.And,unary(compact,X),term(boolean.And,unary(compact,Y),set_disjoint(X,Y)));
  Theorem closed=topology_implication("compact-closed",Y,Y,logic_extract(g,unary(compact,Y)));
  return topology_implication("compact-closed-separation",X,Y,bool_implications_conjoin(logic_extract(g,unary(compact,X)),bool_implications_conjoin(closed,logic_extract(g,set_disjoint(X,Y)))));
}

/* Use the existing ball basis once, at the neighborhood interface. */
static Theorem point_separated_ball(void) {
  FolFold folds[12],topology_separation[4];topology_uniform_scopes(folds);separation_scopes(topology_separation);
  Symbol sep=require_plane_point_separated(topology_state),ball=require_plane_ball(topology_state),g=term(sep,X,Y);
  Theorem ex=logic_rewrite(logic_assume(g),topology_opened(sep,X,Y));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex),rest=logic_and_right(at);
  Theorem radius=open_radius(u,X,logic_and_left(at),logic_and_left(rest));Symbol r=fol_witness(get_thm(radius)->y,true);Theorem rp=fol_exists_eliminate(radius);
  Theorem apart=logic_rewrite(logic_and_right(rest),set_disjoint_symmetric(u,Y)),law=set_disjoint_subset(Y,u,term(ball,X,r));
  apart=bool_implication_transitive(topology_matched(bool_implications_conjoin(apart,logic_and_right(rp)),get_thm(law)->x),law);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("point-separated-ball")->recipe),target=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(target,r,bool_implications_conjoin(logic_and_left(rp),apart));
  for(int k=3;k>=0;--k)fol_fold_end(topology_separation+k);
  topology_uniform_end(folds);return result;
}
