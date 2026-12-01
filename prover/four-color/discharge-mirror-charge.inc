static Theorem discharge_plain_geometry(DefinitionState *s,Symbol m,Theorem finite,Theorem minimal){
 Symbol eligible=require_map_eligible(s);
 Theorem accepted=use(four_color_finitary_fact(s,"minimal-map-eligible",m,Y),minimal);
 accepted=fol_rewrite(accepted,opened(eligible,m,m));
 return bool_implications_conjoin(finite,logic_and_left(logic_and_right(logic_and_right(accepted))));
}

static Theorem discharge_score_mirror(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-outgoing-mirror","map-discharge-mirror-field-pairs","map-closed-carrier","minimal-map-eligible"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Symbol score=require_map_discharge_score(s),out=require_map_discharge_outgoing(s),mirror=require_map_mirror(s),
  edge=require_map_edge(s),at=require_graph_apply(s),darts=require_map_darts(s),closed=require_map_closed(s),
  under_map=require_closed_under(s),sub=require_integer_sub(s),b=context.Bvar0;
 FolOperator ops[]={{score,0,2},{out,0,2},{mirror,0,1},{edge,0,1},{at,0,2},{darts,0,1},
  {closed,0,2},{under_map,0,2},{sub,0,2},{require_map_eligible(s),0,1},{require_map_plain(s),0,1},
  {require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},{require_map_face(s),0,1},{require_inverse(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,r=unary(mirror,X),e=unary(edge,X),other=term(at,e,Y),carrier=unary(darts,X);
 Theorem given=logic_assume(g),body=logic_and_right(given),finite=logic_and_left(given),live=logic_and_right(body);
 Theorem min=logic_and_left(body),geometry=discharge_plain_geometry(s,X,finite,min);
 Theorem maps=use(four_color_finitary_fact(s,deps[1],X,Y),geometry);
 Theorem same=logic_and_left(logic_and_right(logic_and_left(maps)));
 Theorem at_mate=fol_object_congruence(same,term(out,ctx_lift(r),term(at,b,ctx_lift(Y))));
 Theorem closed_map=logic_from_truth(g,four_color_finitary_fact(s,deps[2],X,Y));
 closed_map=fol_rewrite(closed_map,opened(closed,X,carrier));
 Theorem closure=fol_rewrite(logic_and_left(closed_map),opened(under_map,carrier,e));
 Theorem mate=fol_apply_bounded(fol_all_eliminate(closure,Y),live,NULL);
 Theorem outgoing=use(four_color_finitary_fact(s,deps[0],X,other),bool_implications_conjoin(finite,bool_implications_conjoin(min,mate)));
 Theorem incoming=use(four_color_finitary_fact(s,deps[0],X,Y),given);
 Theorem pair=logic_eq_congruence(boolean.Pair,typed_cell_chain(at_mate,outgoing),incoming);
 Theorem variation=fol_object_congruence(pair,term(sub,score_p0(b),score_p1(b)));
 Theorem left=under(g,opened(score,r,Y));
 Theorem rhs=opened(score,X,Y);
 ThmBody native=view(get_thm(rhs)->f,sub),first=view(native.x,out),second=view(native.y,out);
 Theorem mate_view=proof_refl(other);
 if(other!=first.y){
  ThmBody old=view(first.y,at);
  Theorem alias=proof_equation(theory_node(old.x).definition);
  mate_view=proof_symm(proof_congruence(at,alias,proof_refl(old.y)));
 }
 Theorem first_view=proof_congruence(out,proof_refl(X),mate_view);
 first_view=chain(first_view,fol_equal(get_thm(first_view)->f,native.x));
 Theorem second_view=proof_congruence(out,proof_refl(X),proof_refl(second.y));
 second_view=chain(second_view,fol_equal(get_thm(second_view)->f,native.y));
 Theorem body_view=proof_congruence(sub,first_view,second_view);
 Theorem right=under(g,proof_symm(chain(rhs,proof_symm(body_view))));
 Theorem result=typed_cell_chain(left,variation);
 result=typed_cell_chain(result,right);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_charge_mirror(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-charge-congruent-faces","map-discharge-score-mirror","map-mirror-face-orbit",
  "map-discharge-mirror-field-pairs","orbit-subset","minimal-map-eligible"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Symbol charge=require_map_discharge_charge(s),score=require_map_discharge_score(s),mirror=require_map_mirror(s),
  orbit=require_map_face_orbit(s),face=require_map_face(s),darts=require_map_darts(s),b=context.Bvar0;
 FolOperator ops[]={{charge,0,2},{score,0,2},{mirror,0,1},{orbit,0,2},{face,0,1},{darts,0,1},{require_finite_orbit(s),0,2},
  {require_map_plain(s),0,1},{require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},
  {require_map_minimal_counterexample(s),0,1},{require_map_edge(s),0,1},{require_inverse(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,r=unary(mirror,X),actual=term(orbit,X,Y),carrier=unary(darts,X);
 Theorem given=logic_assume(g),body=logic_and_right(given),finite=logic_and_left(given),live=logic_and_right(body),min=logic_and_left(body);
 Theorem geometry=discharge_plain_geometry(s,X,finite,min);
 Theorem maps=use(four_color_finitary_fact(s,deps[3],X,Y),geometry);
 Theorem same_carrier=logic_and_left(logic_and_left(maps));
 Theorem reflected=discharge_move(live,logic_eq_symmetry(same_carrier),set_in(ctx_lift(Y),b));
 Theorem same_face=logic_eq_symmetry(use(four_color_finitary_fact(s,deps[2],X,Y),geometry));
 Symbol before=term(score,ctx_lift(X),b),after=term(score,ctx_lift(r),b);
 Symbol all=quant_all_implies(set_in(b,ctx_lift(actual)),eq_value(before,after));
 Symbol i=fol_witness(all,false),in=set_in(i,actual),h=both(g,in);
 Theorem orbit_view=opened(orbit,X,Y);
 ThmBody orbit_call=view(get_thm(orbit_view)->f,require_finite_orbit(s));
 Theorem subset=logic_from_truth(h,four_color_finitary_fact(s,deps[4],orbit_call.x,Y));
 Theorem inclusion=proof_congruence(sets.Subset,orbit_view,fol_equal(carrier,score_p0(orbit_call.x)));
 subset=fol_rewrite_reverse(subset,inclusion);
 Theorem live_dart=fol_apply_bounded(use(set_subset_eliminate(i,actual,carrier),subset),logic_extract(h,in),NULL);
 Theorem input=bool_implications_conjoin(logic_weaken(h,finite),bool_implications_conjoin(logic_weaken(h,min),live_dart));
 Theorem weight=logic_eq_symmetry(use(four_color_finitary_fact(s,deps[1],X,i),input));
 ThmBody step=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
 Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion(weight,step.y)));
 Theorem conditions=bool_implications_conjoin(live,bool_implications_conjoin(reflected,bool_implications_conjoin(same_face,every)));
 Theorem result=use(four_color_finitary_fact(s,deps[0],score_pair(X,Y),score_pair(r,Y)),conditions);
 result=fol_align_conclusion(logic_eq_symmetry(result),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return result;
}
