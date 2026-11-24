/* Compactness is transferred through the indexed family of relative-open
 * pullbacks. The finite-selection theorem keeps original covering sets. */
static Theorem continuous_image_compact(void) {
  const char *deps[]={"compact-relative-cover","finite-subcover-indexed","continuous-preimage-open","relative-open-restrict"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold basics[4];compact_scopes(basics);
  Symbol continuous=require_real_complex_continuous(topology_state),compact=require_plane_compact(topology_state),relative=require_plane_open_in(topology_state);
  Symbol imageop=require_curve_image_on(topology_state),apply=require_graph_apply(topology_state),pre=require_curve_preimage(topology_state),open=require_plane_open(topology_state);
  Symbol ops[]={continuous,relative,imageop,apply,pre,require_intersection(topology_state),require_select(topology_state),open};FolFold folds[8],imagefold;
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol f=X,s=Y,reals=require_real_set(topology_state),c=require_complex_set(topology_state),image=term(imageop,f,s);
  Symbol cont=unary(continuous,f),sub=set_subset(s,reals),g=term(boolean.And,cont,term(boolean.And,sub,unary(compact,s)));
  Symbol w=set_subset_witness(image,c),h=term(boolean.And,g,set_in(w,image));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,image)),curve_image_member(w,f,s));
  Symbol p=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem pr=topology_subset_member(p,s,reals,logic_extract(h,sub),logic_and_left(witness));
  Theorem vc=topology_curve_map_output(f,p,logic_extract(h,cont),pr);
  Theorem eq=topology_matched(logic_and_right(witness),eq_value(w,term(apply,f,p)));
  Theorem wc=logic_eq_rewrite(vc,topology_guarded_argument(sets.In,logic_eq_symmetry(eq),c,false));
  Theorem typed=set_subset_intro(image,c,logic_curry(wc));

  Theorem definition=topology_opened(compact,image,image);Symbol all=topology_application(get_thm(definition)->f,boolean.And).y;
  Symbol cover=fol_witness(all,false),cov=term(require_plane_open_cover(topology_state),image,cover),k=term(boolean.And,g,cov);
  Theorem given=logic_rewrite(logic_extract(k,cov),topology_opened(require_plane_open_cover(topology_state),image,cover));
  Symbol body=set_intersect2(term(pre,ctx_lift(f),context.Bvar0),ctx_lift(s)),family=set_image(cover,body);
  Symbol relativeall=quant_all_implies(set_in(context.Bvar0,ctx_lift(family)),term(relative,context.Bvar0,ctx_lift(s)));
  w=fol_witness(relativeall,false);h=term(boolean.And,k,set_in(w,family));
  ex=logic_rewrite(logic_extract(h,set_in(w,family)),set_image_membership(w,cover,body));
  Symbol u=fol_witness(get_thm(ex)->y,true);witness=fol_exists_eliminate(ex);
  Symbol pull=curve_pullback(f,u,s);witness=topology_matched(witness,term(boolean.And,set_in(u,cover),eq_value(w,pull)));
  Theorem openness=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(given)),u),logic_and_left(witness));
  Theorem preopen=topology_implication("continuous-preimage-open",f,u,bool_implications_conjoin(logic_extract(h,cont),openness));
  Theorem rel=topology_implication("relative-open-restrict",term(boolean.Pair,term(pre,f,u),reals),s,bool_implications_conjoin(preopen,logic_extract(h,sub)));
  rel=logic_eq_rewrite(rel,topology_guarded_argument(relative,logic_eq_symmetry(logic_and_right(witness)),s,false));
  Theorem relatives=fol_all_intro(relativeall,logic_curry(rel));
  /* The pullback family covers S. */
  p=set_subset_witness(s,set_bigunion(family));h=term(boolean.And,k,set_in(p,s));
  Symbol value=term(apply,f,p);Theorem pm=logic_extract(h,set_in(p,s));
  Theorem im=curve_image_intro(f,s,p,pm);
  Theorem covered=topology_subset_member(value,image,set_bigunion(cover),logic_weaken(h,logic_and_left(given)),im);
  ex=logic_rewrite(covered,bigunion_membership(value,cover));u=fol_witness(get_thm(ex)->y,true);witness=fol_exists_eliminate(ex);
  pull=curve_pullback(f,u,s);
  Theorem inside=pullback_into(f,u,s,p,pm,logic_and_right(witness),logic_extract(h,sub));
  Theorem law=set_image_membership(pull,cover,body);
  Theorem refl=logic_from_truth(h,proof_equation(eq_introduce(proof_refl(pull))));
  Theorem member=fol_exists_intro(get_thm(law)->f,u,bool_implications_conjoin(logic_and_left(witness),refl));
  member=logic_rewrite_reverse(member,law);
  covered=fol_exists_intro(get_thm(bigunion_membership(p,family))->f,pull,bool_implications_conjoin(member,inside));
  covered=logic_rewrite_reverse(covered,bigunion_membership(p,family));
  Theorem subset=set_subset_intro(s,set_bigunion(family),logic_curry(covered));
  Theorem finite=topology_implication("compact-relative-cover",s,family,
    bool_implications_conjoin(logic_extract(k,unary(compact,s)),bool_implications_conjoin(subset,relatives)));
  Theorem chosen=topology_implication("finite-subcover-indexed",term(boolean.Pair,s,cover),body,finite);
  Symbol indices=fol_witness(get_thm(chosen)->y,true);Theorem parts=fol_exists_eliminate(chosen);
  Symbol selected=set_image(indices,body);
  parts=topology_matched(parts,term(boolean.And,unary(require_finite(topology_state),indices),term(boolean.And,set_subset(indices,cover),set_subset(s,set_bigunion(selected)))));
  /* Their original covering sets cover the entire image. */
  w=set_subset_witness(image,set_bigunion(indices));h=term(boolean.And,k,set_in(w,image));
  ex=logic_rewrite(logic_extract(h,set_in(w,image)),curve_image_member(w,f,s));
  p=fol_witness(get_thm(ex)->y,true);witness=fol_exists_eliminate(ex);
  eq=topology_matched(logic_and_right(witness),eq_value(w,term(apply,f,p)));
  covered=topology_subset_member(p,s,set_bigunion(selected),logic_weaken(h,logic_and_right(logic_and_right(parts))),logic_and_left(witness));
  ex=logic_rewrite(covered,bigunion_membership(p,selected));Symbol v=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  ex=logic_rewrite(logic_and_left(at),set_image_membership(v,indices,body));u=fol_witness(get_thm(ex)->y,true);Theorem origin=fol_exists_eliminate(ex);
  pull=curve_pullback(f,u,s);origin=topology_matched(origin,term(boolean.And,set_in(u,indices),eq_value(v,pull)));
  inside=logic_eq_rewrite(logic_and_right(at),topology_guarded_argument(sets.In,logic_and_right(origin),p,true));
  inside=logic_and_right(pullback_parts(f,u,s,p,inside));
  inside=logic_eq_rewrite(inside,topology_guarded_argument(sets.In,logic_eq_symmetry(eq),u,false));
  covered=fol_exists_intro(get_thm(bigunion_membership(w,indices))->f,u,bool_implications_conjoin(logic_and_left(origin),inside));
  covered=logic_rewrite_reverse(covered,bigunion_membership(w,indices));
  subset=set_subset_intro(image,set_bigunion(indices),logic_curry(covered));
  Theorem subcover=finite_subcover_intro(image,cover,indices,logic_and_left(parts),logic_and_left(logic_and_right(parts)),subset);
  Theorem every=fol_all_intro(all,logic_curry(subcover));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,every),get_thm(definition)->f),definition);
  fol_fold_end(&imagefold);for(int i=7;i>=0;--i)fol_fold_end(folds+i);compact_end(basics);return result;
}
