static Theorem presentation_index_member(DefinitionState *s,Theorem offset,Symbol word){
 Symbol g=get_thm(offset)->x,lt=four_color_structure_require(s,SC_LT),b=context.Bvar0;
 ThmBody range=view(get_thm(offset)->y,lt);
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",word,Y));
 Theorem fixed=apply(logic_from_truth(g,scalar_fact(s,"to-nat-identity",range.y,Y,true)),number);
 Theorem bound=fol_rewrite(offset,opened(lt,range.x,range.y));
 return fol_eq_rewrite_bounded(bound,fol_object_congruence(fixed,set_in(ctx_lift(range.x),b)),NULL);
}

static Theorem presentation_checked_row(DefinitionState *s,unsigned all_op,unsigned row_op,Symbol word,
 Symbol i,Theorem inside,Theorem checked){
 Symbol all=four_color_presentation_scope_require(s,all_op),row=four_color_presentation_scope_require(s,row_op),
  fold=require_natural_and_fold(s),len=unary(require_list_length(s),word),g=get_thm(checked)->x;
 Symbol body=term(row,context.Bvar0,ctx_lift(word));
 Theorem n=logic_from_truth(g,list_truth(s,"list-length-natural",word,Y));
 Theorem meaning=four_color_raw_bounded_conjunction(s,all,len,word,len,body,n);
 checked=fol_eq_rewrite_bounded(checked,meaning,NULL);
 Theorem member=apply(logic_from_truth(g,list_truth(s,"natural-and-fold-member",pair(len,i),body)),
  bool_implications_conjoin(n,inside));
 Theorem selected=apply(member,fol_align_conclusion(checked,term(fold,len,body)));
 return fol_rewrite(selected,fol_value(i,body));
}

typedef struct {
 DefinitionState *s;
 Symbol hub,box,point,row;
 Theorem valid,fit,hub_eq,inclusion,checked,safe,shape;
} PresentationTerminal;

static Theorem presentation_hubcap_terminal(const PresentationTerminal *v){
 DefinitionState *s=v->s;
 Symbol g=get_thm(v->valid)->x,b=context.Bvar0,m=p0(v->point),a=p1(v->point);
 Symbol valid=four_color_presentation_scope_require(s,PS_VALID),fit=four_color_presentation_scope_require(s,PS_FIT),
  decode=four_color_discharge_require(s,DR_BOX),len=require_list_length(s);
 (void)require_to_discharge_part(s);
 Symbol map_fit=require_discharge_map_fit(s),part_fit=require_part_map_fit(s),
  add=four_color_structure_require(s,SC_ADD),card=require_nat_cardinality(s),orbit=require_map_face_orbit(s);
 Symbol part=p0(p1(v->row)),box=unary(decode,part),n=unary(card,term(orbit,m,a)),info=pair(v->hub,v->point);
 Theorem well=logic_and_left(v->shape),width=logic_and_right(v->shape);
 Theorem box_width=scope_law(s,"discharge-box-width",part,Y,g);
 Theorem cast=fol_object_congruence(width,presentation_five_cells(add,b));
 box_width=presentation_fit_chain(box_width,cast);
 Theorem fits=apply(scope_law(s,"presentation-fit-subset",pair(v->box,box),info,g),
  bool_implications_conjoin(v->inclusion,bool_implications_conjoin(box_width,v->fit)));

 Theorem facts=fol_rewrite(v->valid,opened(valid,v->hub,v->point)),rest=logic_and_right(facts);
 Theorem minimal=logic_and_left(facts),live=logic_and_left(rest),shape=logic_and_right(rest);
 Theorem count=logic_and_left(shape),positive=logic_and_right(shape);
 Theorem number=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",term(orbit,m,a),Y));
 Theorem member=presentation_rotation_nonempty(s,m,a,n,live,number);
 Theorem inhabited=set_member_nonempty(n,boolean.False,member);
 Theorem arity=presentation_fit_chain(width,logic_eq_symmetry(count));
 Theorem size=fol_object_congruence(arity,unary(boolean.Not,eq_value(b,boolean.False)));
 Theorem nonempty=fol_eq_rewrite_bounded(inhabited,logic_eq_symmetry(size),NULL);
 Theorem list=apply(logic_from_truth(g,list_truth(s,"list-nonempty-valid",part,Y)),nonempty);
 Theorem normal=apply(scope_law(s,"discharge-part-normal",part,Y,g),bool_implications_conjoin(list,well));

 Theorem mfit=opened(map_fit,part,v->point);
 Symbol as_box=term(part_fit,unary(decode,b),pair(ctx_lift(m),pair(ctx_lift(a),unary(len,b))));
 Theorem normalized=fol_object_congruence(normal,as_box);
 Theorem to_hub=fol_object_congruence(width,term(part_fit,ctx_lift(box),pair(ctx_lift(m),pair(ctx_lift(a),b))));
 Theorem same=presentation_fit_chain(presentation_typed_under(g,mfit),normalized);
 same=presentation_fit_chain(same,to_hub);
 same=presentation_fit_chain(same,presentation_typed_under(g,proof_symm(opened(fit,box,info))));
 Theorem native=fol_eq_rewrite_bounded(fits,logic_eq_symmetry(same),NULL);
 Theorem cap_count=presentation_fit_chain(count,logic_eq_symmetry(v->hub_eq));
 Symbol hcap=four_color_presentation_scope_require(s,HA_CONCLUSION),instance=four_color_presentation_scope_require(s,HA_FINAL_INSTANCE);
 Theorem theorem=fol_rewrite(v->checked,opened(hcap,v->row,v->row));
 Theorem all=apply(theorem,v->safe);
 Theorem at_point=apply(fol_all_eliminate(all,v->point),logic_from_truth(g,proof_refl(boolean.True)));
 Theorem def=opened(instance,v->row,v->point);
 if(!fol_match(get_thm(at_point)->y,get_thm(def)->out)){
  ThmBody partial=view(get_thm(mfit)->f,part_fit);
  Theorem math=opened(part_fit,partial.x,partial.y);
  ThmBody tests=view(get_thm(math)->f,boolean.And),raw=view(tests.y,four_color_parts_require(s,PT_FIT));
  Theorem fit_rows=exact(four_color_finitary_fact(s,"part-fit-rows",raw.x,raw.y));
  math=chain(chain(mfit,math),proof_congruence(boolean.And,proof_refl(tests.x),fit_rows));
  ThmBody result=view(get_thm(def)->f,boolean.Impl),premise=view(result.x,boolean.And);
  ThmBody at_dart=view(premise.y,boolean.And),bounds=view(at_dart.y,boolean.And),le=view(result.y,require_integer_le(s));
  Theorem guard=proof_congruence(boolean.And,proof_refl(bounds.x),math);
  guard=proof_congruence(boolean.And,proof_refl(at_dart.x),guard);
  guard=proof_congruence(boolean.And,proof_refl(premise.x),guard);
  Theorem rounded=chain(def,proof_congruence(boolean.Impl,guard,opened(le.f,le.x,le.y)));
  at_point=fol_rewrite_reverse(at_point,rounded_from_meaning(rounded));
 }
 at_point=fol_rewrite(at_point,def);
 Theorem bounded=apply(at_point,bool_implications_conjoin(minimal,
  bool_implications_conjoin(live,bool_implications_conjoin(cap_count,native))));
 return logic_contradiction(bounded,fol_align_conclusion(positive,unary(boolean.Not,get_thm(bounded)->y)),boolean.False);
}

static Theorem presentation_match_terminal(const PresentationTerminal *v){
 DefinitionState *s=v->s;
 Symbol g=get_thm(v->valid)->x,b=context.Bvar0,m=p0(v->point),a=p1(v->point);
 Symbol valid=four_color_presentation_scope_require(s,PS_VALID),fit=four_color_presentation_scope_require(s,PS_FIT);
 (void)require_to_nat(s);
 Symbol part_fit=require_part_map_fit(s),exact_fit=require_part_map_exact_fit(s),
  add=four_color_structure_require(s,SC_ADD),check=four_color_quiz_match_require(s,QM_CHECK),
  box=p0(p1(p1(v->row))),mh=p0(p1(v->row)),info=pair(v->hub,v->point);
 Theorem facts=fol_rewrite(v->valid,opened(valid,v->hub,v->point));
 Theorem minimal=logic_and_left(facts),tail=logic_and_right(facts),live=logic_and_left(tail),
  arity=logic_and_left(logic_and_right(tail));
 Theorem bad_map=apply(scope_law(s,"minimal-map-noncolorable",m,Y,g),minimal);
 Theorem finite=logic_and_left(apply(scope_law(s,"map-counterexample-valid",m,Y,g),bad_map));
 Theorem eligible=bool_implications_conjoin(finite,bool_implications_conjoin(minimal,live));
 Theorem match_shape=fol_rewrite(v->checked,opened(check,v->row,v->row));
 Theorem width=logic_and_left(logic_and_right(match_shape));
 Theorem adjust=fol_object_congruence(v->hub_eq,presentation_five_cells(add,b));
 width=presentation_fit_chain(width,adjust);
 Theorem fits=apply(scope_law(s,"presentation-fit-subset",pair(v->box,box),info,g),
  bool_implications_conjoin(v->inclusion,bool_implications_conjoin(width,v->fit)));
 fits=fol_rewrite(fits,opened(fit,box,info));
 Theorem same=fol_object_congruence(logic_eq_symmetry(v->hub_eq),
  term(part_fit,ctx_lift(box),pair(ctx_lift(m),pair(ctx_lift(a),b))));
 fits=fol_eq_rewrite_bounded(fits,same,NULL);
 Theorem natural=apply(scope_law(s,"map-degree-match-hub-natural",v->row,Y,g),v->checked);
 Theorem unnorm=apply(logic_from_truth(g,scalar_fact(s,"to-nat-identity",mh,Y,true)),natural);
 arity=presentation_fit_chain(presentation_fit_chain(arity,logic_eq_symmetry(v->hub_eq)),logic_eq_symmetry(unnorm));
 Symbol args=pair(m,pair(a,mh));
 Theorem exact=fol_rewrite_reverse(bool_implications_conjoin(arity,fits),opened(exact_fit,box,args));
 Symbol premise=require_quiz_occurrence_premise(s);
 Theorem provided=bool_implications_conjoin(eligible,bool_implications_conjoin(exact,v->checked));
 provided=fol_rewrite_reverse(provided,opened(premise,v->point,v->row));
 Theorem occurs=apply(scope_law(s,"quiz-match-occurrence",v->point,v->row,g),provided);

 Symbol exclusion=four_color_presentation_scope_require(s,GB_EXCLUDED),data=p0(p0(v->row));
 Theorem definition=opened(exclusion,data,data);
 Theorem prohibited=fol_rewrite(v->safe,definition);
 Symbol graph=term(require_quiz_occurrence_map(s),v->point,v->row);
 Theorem row=apply(fol_all_eliminate(prohibited,pair(m,graph)),logic_from_truth(g,proof_refl(boolean.True)));
 ThmBody known=view(get_thm(occurs)->y,require_map_configuration_occurs(s));
 Symbol avoidance=term(boolean.Impl,get_thm(minimal)->y,unary(boolean.Not,term(known.f,known.x,known.y)));
 if(!fol_match(get_thm(row)->y,avoidance))
  row=fol_rewrite_reverse(row,logic_proposition(avoidance));
 Theorem forbidden=apply(row,minimal);
 return logic_contradiction(occurs,fol_align_conclusion(forbidden,unary(boolean.Not,get_thm(occurs)->y)),boolean.False);
}

static Theorem presentation_step_terminal(DefinitionState *s,Symbol target,bool cap){
 (void)four_color_finitary_fact(s,"presentation-fit-subset",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_truth(s,"natural-and-fold-member",X,Y);
 (void)scalar_fact(s,"to-nat-identity",X,Y,true);
 (void)safe_fold_meaning(s,cap?2:0,X);
 const char *const cap_laws[]={"discharge-box-width","discharge-part-normal","map-face-cycle-coordinate","orbit-self"};
 const char *const match_laws[]={"minimal-map-noncolorable","map-counterexample-valid","map-degree-match-hub-natural","quiz-match-occurrence"};
 for(unsigned i=0;i<4;++i)(void)four_color_finitary_fact(s,cap?cap_laws[i]:match_laws[i],X,Y);
 if(cap){
  (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
  (void)list_truth(s,"list-nonempty-valid",X,Y);
  (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  (void)scalar_fact(s,"ordinal-zero-order",X,Y,false);
 }
 Symbol proved=four_color_presentation_scope_require(s,PS_PROVED_CLAIM),step=four_color_presentation_scope_require(s,PS_STEP),
  local=four_color_presentation_scope_require(s,PS_LOCAL_ROW),old=four_color_presentation_scope_require(s,PP_NODE_ROW),
  obligation=four_color_presentation_scope_require(s,PS_OBLIGATION),valid=four_color_presentation_scope_require(s,PS_VALID),
  fit=four_color_presentation_scope_require(s,PS_FIT),success=four_color_presentation_scope_require(s,PS_SUCCESS),
  lt=four_color_structure_require(s,SC_LT),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),
  safe_op=safe_operation(s,cap?2:0),safe_read=safe_row(s,cap?2:0),
  forms=four_color_presentation_scope_require(s,cap?PP_HUB_ALL:GB_MATCH_ALL),
  row=four_color_presentation_scope_require(s,cap?PP_HUB_ROW:GB_MATCH_ROW),
  qi=four_color_quiz_match_require(s,QM_CHECK),hc=four_color_presentation_scope_require(s,HA_CONCLUSION),
  inst=four_color_presentation_scope_require(s,HA_FINAL_INSTANCE),excluded=four_color_presentation_scope_require(s,GB_EXCLUDED);
 FolOperator ops[]={{proved,0,2},{step,0,2},{local,0,2},{old,0,2},{obligation,0,1},{valid,0,2},{fit,0,2},{success,0,2},
  {lt,0,2},{at,0,2},{len,0,1},{safe_op,0,2},{safe_read,0,2},{forms,0,2},{row,0,2},{qi,0,1},{hc,0,1},{inst,0,2},
  {excluded,0,1},{require_map_configuration_occurs(s),0,2},{require_quiz_occurrence_premise(s),0,2},
  {require_quiz_occurrence_map(s),0,2},{require_to_nat(s),0,1},{require_natural(s),0,1},{require_natural_successor(s),0,1},
  {four_color_structure_require(s,SC_ADD),0,2},{require_discharge_map_fit(s),0,2},{require_part_map_fit(s),0,2},
  {require_part_map_exact_fit(s),0,2},{four_color_discharge_require(s,DR_BOX),0,1},{four_color_discharge_require(s,DR_VALID),0,1},
  {four_color_local_bound_require(s,LB_SUB),0,2},{require_to_discharge_part(s),0,1},{require_is_list(s),0,1},
  {require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},{require_map_darts(s),0,1},{require_map_face(s),0,1},
  {require_map_face_orbit(s),0,2},{require_nat_cardinality(s),0,1},{require_map_discharge_charge(s),0,2},
  {require_integer_le(s),0,2},{require_map_degree_observations(s),0,2},{require_map_face_cycle(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem meaning=opened(proved,X,Y);
 ThmBody proof=view(get_thm(meaning)->f,boolean.Impl);
 Symbol data=view(proof.y,obligation).x,g=both(goal.x,proof.x),hub=p0(data),box=presentation_box(data);
 Theorem needed=opened(obligation,data,data);
 ThmBody needs=view(get_thm(needed)->f,boolean.Impl),rule=view(needs.y,boolean.Impl);
 Theorem input=logic_extract(g,goal.x),kind=logic_and_left(input);
 Theorem direct=fol_rewrite(logic_and_right(input),opened(step,X,Y));
 Theorem native=fol_rewrite(logic_and_left(direct),opened(local,X,Y));
 Theorem options=logic_and_right(native);
 Symbol test=view(get_thm(options)->y,conditional.Ite).x;
 ThmBody kind_test=view(test,boolean.Or);
 Theorem terminal=presentation_take_branch(options,logic_or_intro(kind,cap?kind_test.y:kind_test.x,!cap),true);
 Theorem shape=0;
 if(cap){
  shape=logic_and_right(terminal);
  shape=presentation_take_branch(shape,kind,true);
 }
 Theorem evidence=fol_rewrite(logic_and_left(terminal),opened(old,X,Y));
 evidence=logic_and_right(evidence);
 Symbol cap_test=view(get_thm(evidence)->y,conditional.Ite).x;
 Theorem choose=cap?fol_align_conclusion(kind,cap_test):presentation_other_kind(s,kind,2,cap_test,0);
 evidence=presentation_take_branch(evidence,choose,cap);
 if(!cap){
  Symbol split_test=view(get_thm(evidence)->y,conditional.Ite).x;
  evidence=presentation_take_branch(evidence,presentation_other_kind(s,kind,2,split_test,1),false);
  evidence=logic_and_right(evidence);
 }
 Theorem offset=logic_and_left(evidence),hub_eq=logic_and_left(logic_and_right(evidence)),
  subset=logic_and_right(logic_and_right(evidence));
 Theorem checks=logic_and_right(direct);
 checks=cap?logic_and_left(checks):logic_and_left(logic_and_right(checks));
 ThmBody table=view(get_thm(checks)->y,forms);
 Symbol list=table.y,index=view(get_thm(offset)->y,lt).x,cited=term(at,list,index);
 Theorem member=presentation_index_member(s,offset,list);
 Theorem checked=presentation_checked_row(s,cap?PP_HUB_ALL:GB_MATCH_ALL,cap?PP_HUB_ROW:GB_MATCH_ROW,list,index,member,checks);
 checked=fol_rewrite(checked,opened(row,index,list));
 Theorem safety=logic_extract(g,proof.x);
 safety=fol_rewrite(cap?logic_and_left(safety):logic_and_right(safety),safe_fold_meaning(s,cap?2:0,list));
 Theorem safe=apply(fol_all_eliminate(safety,index),member);
 Theorem clear=opened(safe_read,index,list);
 if(cap){
  ThmBody rd=view(get_thm(clear)->f,safe_operation(s,1));
  Theorem round=rounded_from_meaning(chain(clear,safe_fold_meaning(s,1,rd.y)));
  safe=fol_rewrite_reverse(safe,round);
 }
 safe=fol_rewrite(safe,clear);
 Theorem end=opened(success,box,hub);
 Symbol all=get_thm(end)->f,w=fol_witness(all,false);
 ThmBody point=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x),expect=term(fit,box,pair(hub,w)),k=both(h,expect);
 PresentationTerminal v={.s=s,.hub=hub,.box=box,.point=w,.row=cited,
  .valid=fol_align_conclusion(logic_extract(k,point.x),term(valid,hub,w)),.fit=logic_extract(k,expect),
  .hub_eq=logic_weaken(k,hub_eq),.inclusion=logic_weaken(k,subset),.checked=logic_weaken(k,checked),
  .safe=logic_weaken(k,safe),.shape=cap?logic_weaken(k,shape):0};
 Theorem impossible=cap?presentation_hubcap_terminal(&v):presentation_match_terminal(&v);
 Theorem pointwise=reject(impossible,expect);
 if(!fol_match(get_thm(pointwise)->y,point.y))
  pointwise=fol_rewrite(pointwise,proof_diagonal_congruence(boolean.Not,fit_round(s,box,pair(hub,w))));
 pointwise=fol_align_conclusion(pointwise,point.y);
 Theorem done=fol_rewrite_reverse(fol_all_intro(all,logic_curry(pointwise)),end);
 Symbol scoped=both(g,needs.x);
 done=logic_curry(logic_weaken(both(scoped,rule.x),done));
 done=fol_rewrite_reverse(logic_curry(done),needed);
 Theorem result=fol_rewrite_reverse(logic_curry(done),meaning);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
