static Theorem presentation_checked_mirror_fit(DefinitionState *s,Symbol target){
 const char *const deps[]={"presentation-valid-mirror","map-counterexample-valid","minimal-map-noncolorable",
  "minimal-map-eligible","map-discharge-mirror-field-pairs","map-mirror-face-back","map-discharge-fit-selectors",
  "map-discharge-mirror-fit","discharge-mirror-rows","discharge-mirror-valid","discharge-part-normal",
  "presentation-typed-part-fit","map-face-cycle-coordinate","orbit-self"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-nonempty-valid",X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)scalar_fact(s,"ordinal-zero-order",X,Y,false);
 Symbol valid=four_color_presentation_scope_require(s,PS_VALID),fit=four_color_presentation_scope_require(s,PS_FIT),
  raw=require_discharge_map_exact_fit(s),norm=require_to_discharge_part(s),list=require_is_list(s),
  minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),face=require_map_face(s),
  finite=require_is_finite_map(s),plain=require_map_plain(s),eligible=require_map_eligible(s),
  map_mirror=require_map_mirror(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  part_mirror=four_color_discharge_require(s,DR_MIRROR),part_valid=four_color_discharge_require(s,DR_VALID),
  box=four_color_discharge_require(s,DR_BOX),nat=require_to_nat(s),len=require_list_length(s),b=context.Bvar0,z=boolean.False;
 FolOperator ops[]={{valid,0,2},{fit,0,2},{raw,0,2},{norm,0,1},{list,0,1},{minimal,0,1},{darts,0,1},{face,0,1},
  {finite,0,1},{plain,0,1},{eligible,0,1},{map_mirror,0,1},{at,0,2},{orbit,0,2},{card,0,1},{part_mirror,0,1},
  {part_valid,0,1},{box,0,1},{nat,0,1},{len,0,1},{require_map_edge(s),0,1},{require_inverse(s),0,1},{require_natural(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,hub=p0(X),part=p1(X),m=p0(Y),a=p1(Y),r=unary(map_mirror,m),rr=unary(map_mirror,r);
 Symbol back=term(at,unary(face,r),a),point=pair(r,back),cycle=term(orbit,m,a),arity=unary(card,cycle);
 Symbol mirrored=unary(part_mirror,part);
 Theorem given=logic_assume(g),live=logic_and_left(given),rest=logic_and_right(given);
 Theorem good=logic_and_left(rest),width=logic_and_left(logic_and_right(rest)),fits=logic_and_right(logic_and_right(rest));
 Theorem old=fol_rewrite(live,opened(valid,hub,Y));
 Theorem old_min=logic_and_left(old),old_at=logic_and_left(logic_and_right(old));
 Theorem old_nc=apply(scope_law(s,deps[2],m,Y,g),old_min);
 Theorem old_finite=logic_and_left(apply(scope_law(s,deps[1],m,Y,g),old_nc));
 Theorem allowed=fol_rewrite(apply(scope_law(s,deps[3],m,Y,g),old_min),opened(eligible,m,m));
 Theorem geometry=bool_implications_conjoin(old_finite,logic_and_left(logic_and_right(logic_and_right(allowed))));
 Theorem next=apply(scope_law(s,deps[0],hub,Y,g),live);
 Theorem mv=fol_rewrite(next,opened(valid,hub,point));
 Theorem mv_min=logic_and_left(mv),mv_at=logic_and_left(logic_and_right(mv)),
  mv_arity=logic_and_left(logic_and_right(logic_and_right(mv)));
 Theorem mv_nc=apply(scope_law(s,deps[2],r,Y,g),mv_min);
 Theorem mv_finite=logic_and_left(apply(scope_law(s,deps[1],r,Y,g),mv_nc));
 Theorem width_at=presentation_fit_chain(width,logic_eq_symmetry(mv_arity));
 Theorem actual=bool_implications_conjoin(mv_finite,bool_implications_conjoin(mv_min,mv_at));
 Theorem exact_fit=apply(scope_law(s,deps[7],part,point,g),
  bool_implications_conjoin(actual,bool_implications_conjoin(good,width_at)));
 Theorem fields=apply(scope_law(s,deps[4],m,Y,g),geometry),twice=logic_and_right(fields);
 Theorem to_anchor=apply(scope_law(s,deps[5],m,a,g),bool_implications_conjoin(geometry,old_at));
 Theorem double_face=logic_and_right(logic_and_right(twice));
 Theorem change=fol_object_congruence(double_face,term(at,b,ctx_lift(back)));
 change=presentation_fit_chain(change,logic_and_left(logic_and_right(to_anchor)));
 Theorem point_swap=fol_object_congruence(change,term(raw,ctx_lift(part),pair(ctx_lift(rr),b)));
 Theorem selectors=apply(scope_law(s,deps[6],pair(rr,m),pair(part,a),g),twice);
 exact_fit=presentation_fit_chain(presentation_fit_chain(exact_fit,point_swap),selectors);

 Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",cycle,Y));
 Theorem inside=presentation_rotation_nonempty(s,m,a,arity,old_at,natural);
 Theorem nonempty=set_member_nonempty(arity,z,inside);
 Theorem old_width=presentation_fit_chain(width,logic_eq_symmetry(logic_and_left(logic_and_right(logic_and_right(old)))));
 Theorem rewrite_len=fol_object_congruence(old_width,unary(boolean.Not,eq_value(b,z)));
 Theorem size=fol_eq_rewrite_bounded(nonempty,logic_eq_symmetry(rewrite_len),NULL);
 Theorem old_list=apply(logic_from_truth(g,list_truth(s,"list-nonempty-valid",part,Y)),size);
 Theorem normal=apply(scope_law(s,deps[10],part,Y,g),bool_implications_conjoin(old_list,good));
 Symbol canonical=pair(m,a);
 Theorem valid_view=chain(opened(valid,hub,Y),proof_symm(opened(valid,hub,canonical)));
 Theorem form=apply(scope_law(s,deps[11],pair(hub,part),canonical,g),
  bool_implications_conjoin(fol_rewrite(live,valid_view),bool_implications_conjoin(normal,width)));
 Theorem fit_view=chain(opened(fit,unary(box,part),pair(hub,canonical)),
  proof_symm(opened(fit,unary(box,part),pair(hub,Y))));
 form=presentation_fit_chain(form,presentation_typed_under(g,fit_view));
 exact_fit=presentation_fit_chain(exact_fit,form);
 Theorem rows=scope_law(s,deps[8],part,Y,g);
 Theorem new_good=apply(scope_law(s,deps[9],part,Y,g),good);
 Theorem new_normal=apply(scope_law(s,deps[10],mirrored,Y,g),bool_implications_conjoin(logic_and_left(rows),new_good));
 Theorem new_width=presentation_fit_chain(logic_and_left(logic_and_right(rows)),width);
 form=apply(scope_law(s,deps[11],pair(hub,mirrored),point,g),
  bool_implications_conjoin(next,bool_implications_conjoin(new_normal,new_width)));
 exact_fit=presentation_fit_chain(logic_eq_symmetry(form),exact_fit);
 Theorem out=fol_eq_rewrite_bounded(fits,logic_eq_symmetry(exact_fit),NULL);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(next,out),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
