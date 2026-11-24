static Theorem curve_image_monotone_schema(Symbol f,Symbol a,Symbol b) {
  Theorem subset=logic_assume(set_subset(a,b));
  Symbol apply=require_graph_apply(topology_state),body=term(apply,ctx_lift(f),context.Bvar0),image=require_curve_image_on(topology_state);
  Theorem result=bool_implication_transitive(subset,set_image_monotone(a,b,body));
  Theorem change=proof_congruence(sets.Subset,proof_symm(topology_opened(image,f,a)),proof_symm(topology_opened(image,f,b)));
  return logic_rewrite(topology_matched(result,get_thm(change)->out),change);
}
Theorem topology_curve_image_monotone(Symbol f,Symbol a,Symbol b,Theorem subset) {
  const ProofRecipe recipe={.library=true,.name="topology curve image monotonicity.v1",.arity=3,.derive=curve_image_monotone_schema};
  return bool_implication_transitive(subset,proof_recipe_apply(&recipe,f,a,b));
}
static Theorem compact_curve_inverse(void) {
  const char *deps[]={"compact-relative-complement","continuous-image-compact","compact-closed"};
  for(unsigned n=0;n<3;++n)require_topology_theorem(topology_state,jordan_challenge(deps[n]));
  topology_curve_image_monotone(X,X,Y,logic_assume(set_subset(X,Y)));
  FolFold basics[4],folds[9],imagefold,selectfold;compact_scopes(basics);
  Symbol continuous=require_real_complex_continuous(topology_state),compact=require_plane_compact(topology_state),relative=require_plane_open_in(topology_state),image=require_curve_image_on(topology_state),apply=require_graph_apply(topology_state),injective=require_graph_injective_on(topology_state),inverse=require_inverse_continuous_curve(topology_state);
  Symbol ops[]={continuous,relative,image,apply,injective,require_plane_open(topology_state),require_plane_complement(topology_state),require_intersection(topology_state),require_plane_closed(topology_state)};
  for(unsigned n=0;n<9;++n){proof_recipes_add_constructor(ops[n]);fol_fold_begin(folds+n,ops[n]);}
  fol_fold_binder_begin(&imagefold,sets.Image,2);fol_fold_binder_begin(&selectfold,require_select(topology_state),2);
  Symbol reals=require_real_set(topology_state),c=require_complex_set(topology_state),cont=unary(continuous,X),sub=set_subset(Y,reals),inj=term(injective,X,Y);
  Symbol g=term(boolean.And,cont,term(boolean.And,sub,term(boolean.And,unary(compact,Y),inj)));
  Theorem outer=topology_opened(inverse,X,Y);Symbol all=topology_application(topology_application(topology_application(get_thm(outer)->f,boolean.And).y,boolean.And).y,boolean.And).y;
  Symbol u=fol_witness(all,false),rel=term(relative,u,Y),h=term(boolean.And,g,rel),rest=set_difference(Y,u);
  Theorem us=logic_and_left(logic_rewrite(logic_extract(h,rel),topology_opened(relative,u,Y)));
  Theorem restcompact=topology_implication("compact-relative-complement",Y,u,bool_implications_conjoin(logic_extract(h,unary(compact,Y)),logic_extract(h,rel)));
  ThmBody rd=topology_application(rest,require_select(topology_state));Theorem rs=logic_from_truth(h,proof_equation(set_select_subset(rd.x,rd.y)));
  Theorem rr=topology_subset_chain(rest,Y,reals,rs,logic_extract(h,sub));
  Symbol iu=term(image,X,u),is=term(image,X,Y),ir=term(image,X,rest),witness=unary(require_plane_complement(topology_state),ir),intersection=set_intersect2(witness,is);
  Theorem ircompact=topology_implication("continuous-image-compact",X,rest,bool_implications_conjoin(logic_extract(h,cont),bool_implications_conjoin(rr,restcompact)));
  Theorem irclosed=topology_implication("compact-closed",ir,ir,ircompact);
  Theorem open=logic_and_right(logic_rewrite(irclosed,topology_opened(require_plane_closed(topology_state),ir,ir)));
  Theorem subset=topology_curve_image_monotone(X,u,Y,us),directions[2];
  Symbol x=set_subset_witness(iu,intersection),k=term(boolean.And,h,set_in(x,iu));
  Theorem ex=logic_rewrite(logic_extract(k,set_in(x,iu)),curve_image_member(x,X,u));Symbol a=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  at=topology_matched(at,term(boolean.And,set_in(a,u),eq_value(x,term(apply,X,a))));
  Theorem as=topology_subset_member(a,u,Y,logic_weaken(k,us),logic_and_left(at));
  Theorem ar=topology_subset_member(a,Y,reals,logic_extract(k,sub),as);
  Theorem xc=topology_curve_map_output(X,a,logic_extract(k,cont),ar);
  xc=logic_eq_rewrite(xc,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(at)),c,false));
  Symbol bad=term(boolean.And,k,set_in(x,ir));
  ex=logic_rewrite(logic_extract(bad,set_in(x,ir)),curve_image_member(x,X,rest));Symbol b=fol_witness(get_thm(ex)->y,true);Theorem bt=fol_exists_eliminate(ex);
  bt=topology_matched(bt,term(boolean.And,set_in(b,rest),eq_value(x,term(apply,X,b))));
  Theorem bp=logic_rewrite(logic_and_left(bt),set_difference_membership(b,Y,u));
  Theorem equal=topology_equal_chain(logic_eq_symmetry(logic_weaken(bad,logic_and_right(at))),logic_and_right(bt));
  Theorem law=fol_all_eliminate(logic_rewrite(logic_extract(bad,inj),topology_opened(injective,X,Y)),term(boolean.Pair,a,b));
  law=logic_apply(law,topology_matched(bool_implications_conjoin(logic_weaken(bad,as),logic_and_left(bp)),topology_application(get_thm(law)->y,boolean.Impl).x));
  equal=logic_apply(law,topology_matched(equal,topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem bu=logic_eq_rewrite(logic_weaken(bad,logic_and_left(at)),topology_guarded_argument(sets.In,equal,u,false));
  Theorem outside=topology_negate_after_contradiction(logic_contradiction(bu,logic_and_right(bp),boolean.False));
  outside=logic_rewrite_reverse(bool_implications_conjoin(xc,outside),plane_complement_member(x,ir));
  Theorem xs=topology_subset_member(x,iu,is,logic_weaken(k,subset),logic_extract(k,set_in(x,iu)));
  Theorem inside=logic_rewrite_reverse(bool_implications_conjoin(outside,xs),set_intersection_membership(x,witness,is));
  directions[0]=set_subset_intro(iu,intersection,logic_curry(inside));
  x=set_subset_witness(intersection,iu);k=term(boolean.And,h,set_in(x,intersection));
  Theorem parts=logic_rewrite(logic_extract(k,set_in(x,intersection)),set_intersection_membership(x,witness,is));
  outside=logic_and_right(logic_rewrite(logic_and_left(parts),plane_complement_member(x,ir)));
  ex=logic_rewrite(logic_and_right(parts),curve_image_member(x,X,Y));a=fol_witness(get_thm(ex)->y,true);at=fol_exists_eliminate(ex);
  at=topology_matched(at,term(boolean.And,set_in(a,Y),eq_value(x,term(apply,X,a))));
  Symbol notau=unary(boolean.Not,set_in(a,u));bad=term(boolean.And,k,notau);
  Theorem inrest=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(bad,logic_and_left(at)),logic_extract(bad,notau)),set_difference_membership(a,Y,u));
  Theorem inimage=curve_image_intro(X,rest,a,inrest);
  inimage=logic_eq_rewrite(inimage,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(bad,logic_and_right(at))),ir,false));
  Theorem au=topology_negate_after_contradiction(logic_contradiction(inimage,logic_weaken(bad,outside),boolean.False));
  au=logic_rewrite(au,proof_equation_symm(proof_instantiate(boolean.involution,set_in(a,u),Y)));
  inside=curve_image_intro(X,u,a,au);
  inside=logic_eq_rewrite(inside,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(at)),iu,false));
  directions[1]=set_subset_intro(intersection,iu,logic_curry(inside));
  Theorem same=logic_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(iu,intersection));
  Theorem result=relative_intro(iu,is,witness,subset,open,same);
  result=fol_all_intro(all,logic_curry(result));
  Theorem typed=logic_and_left(logic_rewrite(logic_extract(g,cont),topology_opened(continuous,X,X)));
  result=logic_rewrite_reverse(bool_implications_conjoin(typed,bool_implications_conjoin(logic_extract(g,sub),bool_implications_conjoin(logic_extract(g,inj),result))),outer);
  fol_fold_end(&selectfold);fol_fold_end(&imagefold);for(int n=8;n>=0;--n)fol_fold_end(folds+n);compact_end(basics);return result;
}
