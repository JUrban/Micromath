static Theorem presentation_valid_mirror(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-counterexample-valid","minimal-map-eligible","map-mirror-valid","map-mirror-minimal",
  "map-discharge-mirror-field-pairs","map-mirror-face-orbit","map-discharge-face-step","map-discharge-charge-mirror",
  "map-discharge-charge-same-face","minimal-map-noncolorable"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol valid=four_color_presentation_scope_require(s,PS_VALID),finite=require_is_finite_map(s),plain=require_map_plain(s),
  eligible=require_map_eligible(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),face=require_map_face(s),
  mirror=require_map_mirror(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  charge=require_map_discharge_charge(s),le=require_integer_le(s),normal=require_to_nat(s),b=context.Bvar0,z=boolean.False;
 FolOperator ops[]={{valid,0,2},{finite,0,1},{plain,0,1},{eligible,0,1},{minimal,0,1},{darts,0,1},{face,0,1},
  {mirror,0,1},{at,0,2},{orbit,0,2},{card,0,1},{charge,0,2},{le,0,2},{normal,0,1},{require_map_edge(s),0,1},{require_inverse(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,map=p0(Y),anchor=p1(Y),reflected=unary(mirror,map),back=term(at,unary(face,reflected),anchor);
 Theorem given=fol_rewrite(logic_assume(g),opened(valid,X,Y));
 Theorem min=logic_and_left(given),rest=logic_and_right(given),live=logic_and_left(rest);
 Theorem size=logic_and_left(logic_and_right(rest)),positive=logic_and_right(logic_and_right(rest));
 Theorem noncolorable=apply(scope_law(s,deps[9],map,Y,g),min);
 Theorem original=logic_and_left(apply(scope_law(s,deps[0],map,Y,g),noncolorable));
 Theorem accepted=apply(scope_law(s,deps[1],map,Y,g),min);
 accepted=fol_rewrite(accepted,opened(eligible,map,map));
 Theorem geometry=bool_implications_conjoin(original,logic_and_left(logic_and_right(logic_and_right(accepted))));
 Theorem reflected_map=apply(scope_law(s,deps[2],map,Y,g),geometry);
 Theorem min_eq=apply(scope_law(s,deps[3],map,Y,g),geometry);
 Theorem min_other=fol_eq_rewrite_bounded(min,logic_eq_symmetry(min_eq),NULL);
 Theorem fields=apply(scope_law(s,deps[4],map,Y,g),geometry);
 Theorem carrier=logic_and_left(logic_and_left(fields));
 Theorem same=fol_object_congruence(logic_eq_symmetry(carrier),set_in(ctx_lift(anchor),b));
 Theorem reflected_live=fol_eq_rewrite_bounded(live,same,NULL);
 Theorem onward=apply(scope_law(s,deps[6],reflected,anchor,g),bool_implications_conjoin(logic_and_left(reflected_map),reflected_live));
 Theorem old_orbit=apply(scope_law(s,deps[5],map,anchor,g),geometry);
 Theorem equal_orbit=presentation_fit_chain(logic_and_right(onward),old_orbit);
 Theorem count=presentation_fit_chain(fol_object_congruence(equal_orbit,unary(card,b)),size);
 Theorem same_hub=bool_implications_conjoin(logic_and_left(onward),bool_implications_conjoin(reflected_live,logic_and_right(onward)));
 Theorem charge_step=apply(scope_law(s,deps[8],pair(reflected,back),anchor,g),same_hub);
 Theorem charge_other=apply(scope_law(s,deps[7],map,anchor,g),bool_implications_conjoin(original,bool_implications_conjoin(min,live)));
 Theorem charge_eq=presentation_fit_chain(charge_step,charge_other);
 Theorem sign=fol_object_congruence(logic_eq_symmetry(charge_eq),unary(boolean.Not,term(le,b,z)));
 Theorem positive_other=fol_eq_rewrite_bounded(positive,sign,NULL);
 Theorem all=bool_implications_conjoin(min_other,bool_implications_conjoin(logic_and_left(onward),bool_implications_conjoin(count,positive_other)));
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(all,opened(valid,X,pair(reflected,back))),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
