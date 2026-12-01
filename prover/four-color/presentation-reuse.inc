static Theorem presentation_subset_fit(DefinitionState *s,Symbol target){
 Symbol fit=four_color_presentation_scope_require(s,PS_FIT),
  raw=four_color_parts_require(s,PT_FIT),map_fit=require_part_map_fit(s),
  sub=four_color_local_bound_require(s,LB_SUB),add=four_color_structure_require(s,SC_ADD);
 (void)four_color_finitary_fact(s,"part-fit-subset",X,Y);
 (void)scalar_fact(s,"to-nat-idempotent",X,Y,true);
 FolOperator ops[]={{fit,0,2},{raw,0,2},{map_fit,0,2},{sub,0,2},{require_list_length(s),0,1},
  {require_to_nat(s),0,1},{four_color_structure_require(s,SC_ADD),0,2},{require_map_degree_observations(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem given=logic_assume(goal.x),subset=logic_and_left(given),rest=logic_and_right(given);
 Theorem old=fol_rewrite(logic_and_right(rest),presentation_split_fit_view(s,p0(X),Y));
 ThmBody input=view(get_thm(logic_and_right(old))->y,raw);
 Theorem moved=apply(scope_law(s,"part-fit-subset",X,input.y,goal.x),
  bool_implications_conjoin(subset,logic_and_right(old)));
 Theorem normal=logic_from_truth(goal.x,scalar_fact(s,"to-nat-idempotent",p0(Y),X,true));
 Theorem size=fol_object_congruence(logic_eq_symmetry(normal),presentation_five_cells(add,context.Bvar0));
 Theorem width=presentation_fit_chain(logic_and_left(rest),size);
 Theorem result=fol_rewrite_reverse(bool_implications_conjoin(width,moved),presentation_split_fit_view(s,p1(X),Y));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem presentation_kind_not_either(DefinitionState *s,Theorem kind,unsigned value,Symbol test,
 unsigned first,unsigned second){
 ThmBody options=view(test,boolean.Or);
 Theorem a=presentation_other_kind(s,kind,value,options.x,first);
 Theorem b=presentation_other_kind(s,kind,value,options.y,second);
 return fol_rewrite_reverse(bool_implications_conjoin(a,b),bool_not_or(options.x,options.y));
}

static Theorem presentation_reuse_row(DefinitionState *s,Theorem kind,unsigned value,Theorem row){
 Theorem test=logic_and_right(row);
 Symbol terminal=view(get_thm(test)->y,conditional.Ite).x;
 test=presentation_take_branch(test,presentation_kind_not_either(s,kind,value,terminal,0,2),false);
 Symbol split=view(get_thm(test)->y,conditional.Ite).x;
 test=presentation_take_branch(test,presentation_other_kind(s,kind,value,split,1),false);
 Symbol typed=view(get_thm(test)->y,conditional.Ite).x;
 return presentation_take_branch(test,presentation_other_kind(s,kind,value,typed,8),false);
}

static Symbol presentation_node_field(Symbol node,unsigned field){
 for(unsigned i=0;i<field;++i)node=p1(node);
 return p0(node);
}

static Theorem presentation_reuse_index(Symbol raw,Theorem closed,bool is_closed,Theorem identity){
 Theorem index=presentation_choice(proof_refl(raw),closed,is_closed,0);
 if(!is_closed)return index;
 Symbol chosen=view(get_thm(index)->y,equality_axioms.Eq).y;
 Theorem choice=presentation_choice(proof_refl(chosen),identity,false,0);
 return presentation_fit_chain(index,choice);
}

static Theorem presentation_label_success(DefinitionState *s,Theorem scope,Theorem offset){
 Symbol hyps=four_color_presentation_scope_require(s,PS_HYP_ALL),
  row=four_color_presentation_scope_require(s,PS_HYP_ROW),
  lt=four_color_structure_require(s,SC_LT),b=context.Bvar0,g=get_thm(scope)->x;
 ThmBody context=view(get_thm(scope)->y,hyps),index=view(get_thm(offset)->y,lt);
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",p0(context.y),Y));
 Theorem canonical=apply(logic_from_truth(g,scalar_fact(s,"to-nat-identity",context.x,Y,true)),number);
 Theorem inside=fol_rewrite(offset,opened(lt,index.x,index.y));
 inside=fol_eq_rewrite_bounded(inside,fol_object_congruence(canonical,set_in(ctx_lift(index.x),b)),NULL);
 Theorem body=opened(row,b,ctx_lift(context.y));
 Theorem round=chain(rounded_from_meaning(body),proof_symm(ite_round_definition(get_thm(body)->out)));
 Theorem rows=four_color_bounded_row_law_with_round(s,hyps,row,context.x,context.y,number,round);
 Theorem clause=apply(fol_all_eliminate(fol_eq_rewrite_bounded(scope,rows,NULL),index.x),inside);
 Theorem read=opened(row,index.x,context.y);
 clause=fol_rewrite_reverse(clause,rounded_from_meaning(read));
 return fol_rewrite(clause,read);
}

static Theorem presentation_closed_success(DefinitionState *s,Theorem steps,Theorem kind,unsigned value,
 Theorem safety,Theorem available){
 Symbol proved=four_color_presentation_scope_require(s,PS_PROVED_CLAIM),
  obligation=four_color_presentation_scope_require(s,PS_OBLIGATION),
  hyps=four_color_presentation_scope_require(s,PS_HYP_ALL),g=get_thm(steps)->x;
 Theorem children=logic_and_right(logic_and_right(logic_and_right(steps)));
 Symbol split=view(get_thm(children)->y,conditional.Ite).x;
 children=presentation_take_branch(children,presentation_kind_not_either(s,kind,value,split,1,8),false);
 Symbol closed=view(get_thm(children)->y,conditional.Ite).x;
 ThmBody types=view(closed,boolean.Or);
 Theorem cited=logic_or_intro(kind,value==6?types.y:types.x,value==7);
 cited=presentation_take_branch(children,fol_align_conclusion(cited,closed),true);
 ThmBody call=view(get_thm(cited)->y,proved);
 cited=apply(fol_rewrite(cited,opened(proved,call.x,call.y)),safety);
 Symbol data=view(get_thm(cited)->y,obligation).x,hub=p0(data),base=presentation_base(data),box=presentation_box(data);
 ThmBody labels=view(presentation_scope(data),hyps);
 Theorem empty=logic_and_left(logic_and_right(available)),same=logic_and_right(logic_and_right(available));
 Theorem zero=exact(four_color_finitary_fact(s,"presentation-hypotheses-empty",X,labels.y));
 Theorem hypothesis=fol_object_congruence(empty,term(hyps,context.Bvar0,ctx_lift(labels.y)));
 hypothesis=presentation_fit_chain(hypothesis,presentation_typed_under(g,zero));
 Theorem all=fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(hypothesis),NULL);
 Theorem claim=apply(fol_rewrite(cited,opened(obligation,data,data)),all);
 Theorem directions=apply(scope_law(s,"presentation-forced-same-box",pair(base,box),hub,g),same);
 Theorem force=logic_and_left(directions),good=apply(claim,force);
 return apply(scope_law(s,"presentation-success-pullback",pair(base,box),hub,g),bool_implications_conjoin(force,good));
}

/* The cited success can be applied at the original or a transported hub.
 * For a local label the claim's scope already supplies success of its base. */
static Theorem presentation_step_reuse(DefinitionState *s,Symbol target,unsigned value){
 bool is_closed=value>=6,reflected=value==5||value==7;
 (void)four_color_finitary_fact(s,"presentation-fit-subset",X,Y);
 if(value!=3)(void)four_color_finitary_fact(s,"presentation-checked-rotation-fit",X,Y);
 if(reflected){
  (void)four_color_finitary_fact(s,"presentation-fit-same-box",X,Y);
  (void)four_color_finitary_fact(s,"presentation-checked-mirror-fit",X,Y);
 }
 if(is_closed){
  (void)four_color_finitary_fact(s,"presentation-hypotheses-empty",X,Y);
  (void)four_color_finitary_fact(s,"presentation-forced-same-box",X,Y);
  (void)four_color_finitary_fact(s,"presentation-success-pullback",X,Y);
 }
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)scalar_fact(s,"to-nat-identity",X,Y,true);
 Symbol proved=four_color_presentation_scope_require(s,PS_PROVED_CLAIM),step=four_color_presentation_scope_require(s,PS_STEP),
  row=four_color_presentation_scope_require(s,PS_LOCAL_ROW),obligation=four_color_presentation_scope_require(s,PS_OBLIGATION),
  valid=four_color_presentation_scope_require(s,PS_VALID),fit=four_color_presentation_scope_require(s,PS_FIT),
  success=four_color_presentation_scope_require(s,PS_SUCCESS),same=four_color_local_bound_require(s,LB_BOX_EQ),
  subset=four_color_local_bound_require(s,LB_SUB),check=four_color_parts_require(s,PT_CHECK),nat=require_to_nat(s),
  decode=four_color_discharge_require(s,DR_BOX),mirror=four_color_discharge_require(s,DR_MIRROR);
 FolOperator ops[]={{proved,0,2},{step,0,2},{row,0,2},{obligation,0,1},{valid,0,2},{fit,0,2},{success,0,2},
  {same,0,2},{subset,0,2},{check,0,1},{nat,0,1},{decode,0,1},{mirror,0,1},{require_list_length(s),0,1},
  {four_color_structure_require(s,SC_ADD),0,2},{four_color_structure_require(s,SC_AT),0,2},
  {four_color_structure_require(s,SC_LT),0,2},{four_color_presentation_scope_require(s,PP_HUB_ALL),0,2},
  {four_color_presentation_scope_require(s,GB_MATCH_ALL),0,2},{four_color_presentation_scope_require(s,PP_SAFE_HUB_ALL),0,2},
  {four_color_presentation_scope_require(s,GB_SAFE_ALL),0,2},{four_color_presentation_scope_require(s,PS_HYP_ALL),0,2},
  {four_color_presentation_scope_require(s,PS_HYP_ROW),0,2},{four_color_presentation_scope_require(s,PS_FORCED),0,2},
  {four_color_presentation_scope_require(s,PP_NODE_ROW),0,2},{require_natural_successor(s),0,1},
  {four_color_discharge_require(s,DR_VALID),0,1},{require_map_degree_prefix(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem meaning=opened(proved,X,Y);
 ThmBody proof=view(get_thm(meaning)->f,boolean.Impl);
 Symbol data=view(proof.y,obligation).x,hub=p0(data),box=presentation_box(data);
 Theorem needs=opened(obligation,data,data);
 ThmBody required=view(get_thm(needs)->f,boolean.Impl),forced=view(required.y,boolean.Impl);
 Symbol given=both(goal.x,proof.x),g=both(given,required.x);
 Theorem input=logic_extract(g,goal.x),kind=logic_and_left(input);
 Theorem direct=fol_rewrite(logic_and_right(input),opened(step,X,Y));
 Theorem local=fol_rewrite(logic_and_left(direct),opened(row,X,Y));
 Theorem reuse=presentation_reuse_row(s,kind,value,local);
 Theorem available=logic_and_left(reuse),width=logic_and_left(logic_and_right(reuse)),
  mode=logic_and_right(logic_and_right(reuse));
 Symbol closed=view(get_thm(available)->y,conditional.Ite).x;
 ThmBody refs=view(closed,boolean.Or);
 Theorem reference=is_closed?logic_or_intro(kind,value==6?refs.y:refs.x,value==7):
  presentation_kind_not_either(s,kind,value,closed,6,7);
 available=presentation_take_branch(available,reference,is_closed);
 Symbol identity=view(get_thm(mode)->y,conditional.Ite).x;
 Theorem identity_test=value==3?fol_align_conclusion(kind,identity):presentation_other_kind(s,kind,value,identity,3);
 mode=presentation_take_branch(mode,identity_test,value==3);
 Theorem contained=value==3?mode:logic_and_right(logic_and_right(mode));
 ThmBody boxes=view(get_thm(contained)->y,subset);
 Symbol raw_node=view(boxes.y,boolean.P0).x;
 for(unsigned i=0;i<5;++i)raw_node=view(raw_node,boolean.P1).x;
 Symbol read=four_color_structure_require(s,SC_AT),b=context.Bvar0;
 ThmBody lookup=view(raw_node,read);
 Theorem cited_index=presentation_reuse_index(lookup.y,reference,is_closed,identity_test);
 Symbol node_from_index=term(read,ctx_lift(lookup.x),b);
 Theorem base_index=fol_object_congruence(cited_index,presentation_node_field(node_from_index,5));
 if(is_closed){
  Symbol len=require_list_length(s);
  Symbol cited_box=presentation_node_field(node_from_index,0),cited_base=presentation_node_field(node_from_index,5);
  Symbol labels=presentation_node_field(node_from_index,6);
  Symbol body=both(boolean.True,both(eq_value(unary(len,labels),boolean.False),term(same,cited_base,cited_box)));
  available=fol_eq_rewrite_bounded(available,fol_object_congruence(cited_index,body),NULL);
 }
 Theorem cited=is_closed?presentation_closed_success(s,direct,kind,value,logic_extract(g,proof.x),available):
  presentation_label_success(s,logic_extract(g,required.x),available);

 Theorem ending=opened(success,box,hub);
 Symbol all=get_thm(ending)->f,w=fol_witness(all,false);
 ThmBody point=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x),fit_arg=pair(hub,w),tested=term(fit,box,fit_arg),p=both(h,tested);
 Theorem live=fol_align_conclusion(logic_extract(p,point.x),term(valid,hub,w)),fitted=logic_extract(p,tested);
 Symbol point_at=w;
 if(value!=3){
  Theorem checks=logic_and_right(mode);
  Theorem rotation=logic_and_left(checks);
  Symbol nodes=p0(p1(p1(Y))),node=term(four_color_structure_require(s,SC_AT),nodes,X);
  Symbol orig=box,pivot=p0(p1(p1(node)));
  Symbol shift=p0(p1(p1(pivot)));
  Theorem geometry;
  if(reflected){
   Theorem options=logic_and_left(mode);
   Symbol turn_only=view(get_thm(options)->y,boolean.Or).x,mirror_type=view(get_thm(options)->y,boolean.Or).y;
   Theorem refuse=presentation_kind_not_either(s,kind,value,turn_only,4,6);
   Symbol bad_case=both(p,turn_only),mirror_case=both(p,mirror_type);
   Theorem impossible=logic_contradiction(logic_extract(bad_case,turn_only),logic_weaken(bad_case,refuse),mirror_type);
   Theorem details=logic_or_cases(logic_weaken(p,options),impossible,logic_extract(mirror_case,mirror_type));
   Theorem typed=logic_and_right(details);
   Theorem match=logic_and_right(logic_and_right(typed));
   ThmBody boxes=view(get_thm(match)->y,same);
   Symbol source=view(boxes.x,decode).x;
   Theorem fitting=apply(scope_law(s,"presentation-fit-same-box",pair(boxes.x,boxes.y),fit_arg,p),match);
   fitted=fol_eq_rewrite_bounded(fitted,logic_eq_symmetry(fitting),NULL);
   geometry=apply(scope_law(s,"presentation-checked-mirror-fit",pair(hub,source),w,p),
    bool_implications_conjoin(live,bool_implications_conjoin(logic_and_left(typed),bool_implications_conjoin(logic_and_left(logic_and_right(typed)),fitted))));
   ThmBody site=view(get_thm(logic_and_left(geometry))->y,valid);
   point_at=site.y;
   live=logic_and_left(geometry);
   fitted=logic_and_right(geometry);
   orig=unary(decode,unary(mirror,source));
  }
  Symbol cert=view(get_thm(rotation)->y,check).x,source=p0(p1(cert));
  Symbol mirror_test=view(source,conditional.Ite).x;
  ThmBody types=view(mirror_test,boolean.Or);
  Theorem selects=reflected?logic_or_intro(kind,value==5?types.y:types.x,value==7):
   presentation_kind_not_either(s,kind,value,mirror_test,5,7);
  Theorem selected=presentation_choice(proof_refl(source),selects,reflected,0);
  Symbol record=pair(ctx_lift(p0(cert)),pair(b,ctx_lift(p1(p1(cert)))));
  rotation=fol_eq_rewrite_bounded(rotation,fol_object_congruence(selected,unary(check,record)),NULL);
  Symbol args=pair(pair(orig,boxes.x),pair(hub,shift));
  geometry=apply(scope_law(s,"presentation-checked-rotation-fit",args,point_at,p),
   bool_implications_conjoin(logic_weaken(p,rotation),bool_implications_conjoin(live,fitted)));
  live=logic_and_left(geometry);
  fitted=logic_and_right(geometry);
  point_at=view(get_thm(live)->y,valid).y;
  fit_arg=pair(hub,point_at);
 }
 Theorem meets=apply(scope_law(s,"presentation-fit-subset",pair(boxes.x,boxes.y),fit_arg,p),
  bool_implications_conjoin(logic_weaken(p,contained),bool_implications_conjoin(logic_weaken(p,width),fitted)));
 Theorem target_box=fol_object_congruence(logic_weaken(p,base_index),term(fit,b,ctx_lift(fit_arg)));
 meets=fol_eq_rewrite_bounded(meets,target_box,NULL);
 Symbol base=view(get_thm(cited)->y,success).x;
 Theorem avoided=at(success,base,hub,point_at,logic_weaken(p,cited),live);
 Theorem no_fit=proof_diagonal_congruence(boolean.Not,fit_round(s,base,fit_arg));
 avoided=fol_rewrite_reverse(avoided,no_fit);
 avoided=fol_align_conclusion(avoided,unary(boolean.Not,get_thm(meets)->y));
 Theorem bad=logic_contradiction(meets,avoided,boolean.False);
 Theorem each=reject(bad,tested);
 if(!fol_match(get_thm(each)->y,point.y))
  each=fol_rewrite(each,proof_diagonal_congruence(boolean.Not,fit_round(s,box,pair(hub,w))));
 each=fol_align_conclusion(each,point.y);
 Theorem good=fol_rewrite_reverse(fol_all_intro(all,logic_curry(each)),ending);
 good=logic_curry(logic_weaken(both(g,forced.x),good));
 good=fol_rewrite_reverse(logic_curry(good),needs);
 Theorem result=fol_rewrite_reverse(logic_curry(good),meaning);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
