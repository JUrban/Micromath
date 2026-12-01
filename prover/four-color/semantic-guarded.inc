static Symbol guarded_op(const Charge *c,unsigned id){return four_color_guarded_bound_require(c->s,id);}
static Symbol match_boxes(const Charge *c,Symbol matches){
 return term(four_color_semantic_bound_require(c->s,NB_MATCH_BOX_ALL),unary(c->length,matches),matches);
}

static Theorem guarded_avoid_row_meaning(const Charge *c,Theorem definition){
 ThmBody call=view(view(get_thm(definition)->f,boolean.Not).x,c->fit);
 Theorem fit=exact(four_color_finitary_fact(c->s,"part-fit-rows",call.x,call.y));
 return chain(definition,proof_diagonal_congruence(boolean.Not,fit));
}
static Theorem guarded_avoid_build(void *data){
 const Charge *c=data;DefinitionState *s=c->s;
 Symbol row=guarded_op(c,GB_AVOID_ROW),op=guarded_op(c,GB_AVOID_ALL),n=unary(c->length,X),args=pair(Y,X);
 FolOperator ops[]={{c->length,0,1},{row,0,2},{c->fit,0,2},{four_color_structure_require(s,SC_AT),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol b=context.Bvar0;
 Theorem meaning=guarded_avoid_row_meaning(c,opened(row,b,ctx_lift(args)));
 Theorem rounded=chain(meaning,proof_symm(logic_round_result(meaning)));
 rounded=chain(rounded,proof_symm(ite_round_definition(get_thm(meaning)->out)));
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 Theorem result=exact(logic_close(four_color_bounded_row_law_with_round(s,op,row,n,args,number,rounded)));
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}
static Theorem guarded_avoid_meaning(const Charge *c,Symbol matches,Symbol obs){
 (void)fol_prove_unary(c->length);
 Symbol row=guarded_op(c,GB_AVOID_ROW),op=guarded_op(c,GB_AVOID_ALL),n=unary(c->length,X),args=pair(Y,X),b=context.Bvar0;
 Symbol all=quant_all_implies(set_in(b,ctx_lift(n)),term(row,b,ctx_lift(args)));
 ThmBody body={term(op,n,args),all,X,Y};
 Theorem law=lemma_require("four-color.guarded-avoid-quantified.v1",body,guarded_avoid_build,(void*)c);
 return proof_equation(proof_template_instantiate(law,matches,obs));
}
static Theorem guarded_round_value(Theorem meaning){
 return chain(meaning,proof_symm(logic_round_result(meaning)));
}
static Theorem guarded_named_implication_round(Theorem meaning,Theorem premise_round,Theorem consequent_round){
 ThmBody rule=view(get_thm(meaning)->f,boolean.Impl);
 Symbol bits=pair(boolean.True,boolean.False);
 Theorem logical=proof_congruence(boolean.Impl,premise_round,consequent_round);
 logical=chain(logical,proof_symm(ite_round_boolean(boolean.Impl,rule.x,rule.y)));
 logical=chain(logical,proof_congruence(conditional.Ite,proof_symm(meaning),proof_refl(bits)));
 return chain(meaning,logical);
}
static Theorem guarded_instance_at(Theorem all,Symbol obs,Theorem rounded){
 Symbol g=get_thm(all)->x;
 Theorem point=apply(fol_all_eliminate(all,obs),logic_from_truth(g,proof_refl(boolean.True)));
 if(!fol_match(get_thm(point)->y,get_thm(rounded)->out))point=fol_rewrite_reverse(point,rounded);
 return point;
}
static Theorem guarded_avoid_zero(const Charge *c,Symbol formula){
 DefinitionState *s=c->s;ThmBody rule=view(formula,boolean.Impl);Symbol g=rule.x,boxes=match_boxes(c,X),n=unary(c->length,X);
 Symbol row=guarded_op(c,GB_AVOID_ROW),nbox=unary(c->length,boxes),b=context.Bvar0;
 Theorem meaning=guarded_avoid_meaning(c,X,Y);
 Theorem rows=fol_rewrite(logic_assume(g),meaning);
 Theorem count=exact(four_color_finitary_fact(s,"local-fit-count-zero-image",boxes,Y));
 Symbol all=get_thm(count)->f,box=fol_witness(all,false);
 ThmBody item=view(get_thm(fol_evaluate(box,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,item.x),i;
 Theorem image=logic_and_right(logic_assume(h));
 Theorem found=list_range_witness(s,boxes,box,image,&i),bound=logic_and_left(found);
 Theorem natural=logic_from_truth(h,list_truth(s,"list-length-natural",boxes,Y));
 Theorem ni=use(named(c,"nat-member",nbox,i,false),bool_implications_conjoin(natural,bound));
 Theorem pref=use(four_color_finitary_fact(s,"part-fit-match-prefix",n,X),logic_from_truth(h,list_truth(s,"list-length-natural",X,Y)));
 Theorem size=logic_and_left(logic_and_right(pref));
 Theorem index=logic_eq_rewrite(bound,logic_eq_argument(sets.In,size,i,true));
 Theorem native_read=four_color_bounded_value(s,boxes,i,ni,bound);
 Theorem found_at=logic_eq_transitive(logic_and_right(found),logic_eq_symmetry(native_read));
 Theorem original=logic_and_right(use(four_color_finitary_fact(s,"part-fit-match-boxes-read",X,i),index));
 Theorem box_eq=logic_eq_transitive(found_at,original);

 Theorem missing=apply(fol_all_eliminate(logic_weaken(h,rows),i),index);
 Theorem no_fit=opened(row,i,pair(Y,X));
 if(!fol_match(get_thm(missing)->y,get_thm(no_fit)->out))
  missing=fol_rewrite_reverse(missing,guarded_round_value(guarded_avoid_row_meaning(c,no_fit)));
 missing=fol_rewrite(missing,no_fit);
 Theorem projected=fol_object_congruence(logic_eq_symmetry(box_eq),no(term(c->fit,b,ctx_lift(Y))));
 missing=fol_eq_rewrite_bounded(missing,projected,NULL);
 if(!fol_match(get_thm(missing)->y,item.y)){
  Theorem fit=exact(four_color_finitary_fact(s,"part-fit-rows",box,Y));
  missing=fol_rewrite(missing,proof_diagonal_congruence(boolean.Not,guarded_round_value(fit)));
 }
 Theorem all_missing=fol_all_intro(all,logic_curry(fol_align_conclusion(missing,item.y)));
 Theorem zero=fol_rewrite_reverse(all_missing,count);
 return fol_align_conclusion(zero,rule.y);
}

static Theorem guarded_vector_closure(const Charge *c,Symbol formula){
 DefinitionState *s=c->s;ThmBody rule=view(formula,boolean.Impl);
 Symbol instance=guarded_op(c,GB_VECTOR_INSTANCE),matches=p1(X),local=p0(X);
 Theorem definition=opened(guarded_op(c,GB_VECTOR_CONCLUSION),X,X);
 Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
 Theorem vector=opened(instance,X,obs);
 ThmBody implication=view(get_thm(vector)->f,boolean.Impl);
 Theorem charge=opened(four_color_local_bound_require(s,LB_INSTANCE),local,obs);
 ThmBody cell=view(get_thm(charge)->f,boolean.Impl);
 Symbol allowed=both(rule.x,implication.x),g=both(allowed,cell.x);
 Theorem given=logic_extract(g,rule.x),fitting=logic_and_right(logic_assume(g));
 Theorem no_exclusions=use(four_color_finitary_fact(s,"guarded-match-boxes-avoid",matches,obs),logic_extract(g,implication.x));
 Theorem result=root_closure_point(c,local,match_boxes(c,matches),obs,given,fitting,no_exclusions);
 result=fol_rewrite_reverse(logic_curry(fol_align_conclusion(result,cell.y)),charge);
 Theorem avoid_round=guarded_round_value(guarded_avoid_meaning(c,matches,obs));
 Theorem charge_round=inst_round(charge,round_fit_guard(c,cell.x));
 Theorem vector_round=guarded_named_implication_round(vector,avoid_round,charge_round);
 Theorem statement=fol_rewrite_reverse(logic_curry(fol_align_conclusion(result,implication.y)),vector);
 ThmBody required=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
 if(!fol_match(get_thm(statement)->y,required.y))statement=fol_rewrite(statement,vector_round);
 statement=fol_all_intro(all,fol_rewrite_reverse(statement,bool_implies_true(get_thm(statement)->y)));
 return fol_align_conclusion(fol_rewrite_reverse(statement,definition),rule.y);
}

static Theorem guarded_raw_row(const Charge *c,Symbol op,Symbol row,Symbol data,Symbol n,Symbol i,
                               Theorem number,Theorem bounded,Theorem all){
 DefinitionState *s=c->s;Symbol b=context.Bvar0;
 Symbol body=term(row,b,ctx_lift(data)),fold=require_natural_and_fold(s);
 Theorem meaning=four_color_raw_bounded_conjunction(s,op,n,data,n,body,number);
 all=fol_eq_rewrite_bounded(all,meaning,NULL);
 Theorem at=use(list_truth(s,"natural-and-fold-member",pair(n,i),body),bool_implications_conjoin(number,bounded));
 Theorem result=apply(at,fol_align_conclusion(all,term(fold,n,body)));
 return fol_rewrite(result,fol_value(i,body));
}

typedef struct {
 const Charge *c;
 Symbol arg,map,anchor,obs,hub,normal_hub,matches;
 Theorem eligible,checked,hubs,safe,map_guard;
} GuardedMap;

static Theorem guarded_match_exact(const GuardedMap *v,Symbol match,Theorem checked,Theorem hub,Theorem fit){
 const Charge *c=v->c;DefinitionState *s=c->s;Symbol g=get_thm(fit)->x,b=context.Bvar0;
 Symbol partfit=require_part_map_fit(s),exactfit=require_part_map_exact_fit(s),obs=require_map_degree_observations(s),
  add=c->add,box=field(match,2),mh=field(match,1),raw=unary(c->norm,mh),data=pair(v->map,pair(v->anchor,mh));
 Theorem natural=use(four_color_finitary_fact(s,"map-degree-match-hub-natural",match,Y),checked);
 Theorem same=logic_eq_transitive(hub,normalize(c,mh,natural));
 same=fol_align_conclusion(same,eq_value(v->normal_hub,mh));

 Symbol check=four_color_quiz_match_require(s,QM_CHECK);
 Theorem test=fol_rewrite(checked,opened(check,match,match));
 Theorem width=logic_and_left(logic_and_right(test));
 Symbol two=term(add,b,b),wide=term(add,b,term(add,two,two));
 Theorem normalized_width=fol_object_congruence(logic_eq_symmetry(normalize(c,mh,natural)),wide);
 width=logic_eq_transitive(width,normalized_width);
 Theorem adjust_obs=fol_object_congruence(same,term(c->fit,ctx_lift(box),
  term(obs,ctx_lift(v->map),pair(ctx_lift(v->anchor),b))));
 fit=fol_eq_rewrite_bounded(fit,adjust_obs,NULL);
 Theorem partial=fol_rewrite_reverse(bool_implications_conjoin(width,fit),opened(partfit,box,data));
 Theorem arity=logic_and_right(logic_and_right(logic_weaken(g,v->map_guard)));
 arity=logic_eq_transitive(arity,hub);
 Symbol face=term(require_map_face_orbit(s),v->map,v->anchor);
 arity=fol_align_conclusion(arity,eq_value(unary(require_nat_cardinality(s),face),raw));
 return fol_rewrite_reverse(bool_implications_conjoin(arity,partial),opened(exactfit,box,data));
}

static Theorem guarded_map_no_match(const GuardedMap *v,Symbol i,Theorem bounded,Symbol row_goal){
 const Charge *c=v->c;DefinitionState *s=c->s;
 Symbol at=four_color_structure_require(s,SC_AT),boxes=v->matches,n=unary(c->length,boxes),g=get_thm(bounded)->x;
 Symbol match=term(at,boxes,i),box=field(match,2),test=term(c->fit,box,v->obs),bad=both(g,test);
 Symbol hubop=four_color_semantic_bound_require(s,NB_MATCH_HUB_ALL),hubrow=four_color_semantic_bound_require(s,NB_MATCH_HUB_ROW);
 Theorem limit=logic_from_truth(bad,list_truth(s,"list-length-natural",boxes,Y)),index=logic_weaken(bad,bounded);
 Theorem checked=guarded_raw_row(c,guarded_op(c,GB_MATCH_ALL),guarded_op(c,GB_MATCH_ROW),boxes,n,i,limit,index,logic_weaken(bad,v->checked));
 checked=fol_rewrite(checked,opened(guarded_op(c,GB_MATCH_ROW),i,boxes));
 Symbol env=pair(v->hub,boxes);
 Theorem hub=guarded_raw_row(c,hubop,hubrow,env,n,i,limit,index,logic_weaken(bad,v->hubs));
 hub=fol_rewrite(hub,opened(hubrow,i,env));
 Theorem exactfit=guarded_match_exact(v,match,checked,hub,logic_and_right(logic_assume(bad)));
 Theorem eligible=logic_weaken(bad,v->eligible);
 Theorem evidence=bool_implications_conjoin(eligible,bool_implications_conjoin(exactfit,checked));
 Symbol premise=require_quiz_occurrence_premise(s);
 evidence=fol_rewrite_reverse(evidence,opened(premise,v->arg,match));
 Theorem occurrence=use(four_color_finitary_fact(s,"quiz-match-occurrence",v->arg,match),evidence);

 Theorem excluded=apply(fol_all_eliminate(logic_weaken(bad,v->safe),i),index);
 Symbol safe=guarded_op(c,GB_SAFE_ROW),negated=guarded_op(c,GB_EXCLUDED);
 Theorem definition=opened(safe,i,boxes);
 Symbol input=view(get_thm(definition)->f,negated).x;
 Theorem prohibition=opened(negated,input,input);
 Theorem meaning=chain(definition,prohibition);
 if(!fol_match(get_thm(excluded)->y,get_thm(meaning)->out))
  excluded=fol_rewrite_reverse(excluded,guarded_round_value(meaning));
 excluded=fol_rewrite(excluded,meaning);
 Symbol graph=term(require_quiz_occurrence_map(s),v->arg,match),counter=pair(v->map,graph);
 Symbol forbid=get_thm(prohibition)->f;
 Theorem point=fol_value(counter,view(forbid,quantifiers.AllImpl).y);
 Theorem guarded=guarded_instance_at(excluded,counter,logic_proposition(get_thm(point)->f));
 Theorem minimal=logic_and_left(logic_weaken(bad,v->map_guard));
 Theorem contradiction=apply(guarded,minimal);
 Theorem impossible=logic_contradiction(occurrence,fol_align_conclusion(contradiction,no(get_thm(occurrence)->y)),boolean.False);
 Theorem implication=logic_curry(impossible);
 Theorem none=fol_rewrite(implication,boolean_equation(term(boolean.Impl,test,boolean.False),no(test),1,&test));
 Theorem row=opened(guarded_op(c,GB_AVOID_ROW),i,pair(v->obs,boxes));
 none=fol_rewrite_reverse(none,row);
 if(!fol_match(get_thm(none)->y,row_goal)){
  Theorem round=guarded_round_value(guarded_avoid_row_meaning(c,row));
  none=fol_rewrite(none,round);
 }
 return fol_align_conclusion(none,row_goal);
}

static Theorem guarded_map_avoid(const GuardedMap *v,Symbol g){
 const Charge *c=v->c;Theorem meaning=guarded_avoid_meaning(c,v->matches,v->obs);
 Symbol all=get_thm(meaning)->f,i=fol_witness(all,false);
 ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);Symbol h=both(g,row.x);
 Theorem point=guarded_map_no_match(v,i,logic_and_right(logic_assume(h)),row.y);
 return fol_rewrite_reverse(fol_all_intro(all,logic_curry(point)),meaning);
}

static Theorem guarded_map_closure(const Charge *c,Symbol formula){
 DefinitionState *s=c->s;ThmBody rule=view(formula,boolean.Impl);
 Symbol op=guarded_op(c,GB_MAP_INSTANCE),vop=guarded_op(c,GB_VECTOR_INSTANCE),local=p0(X),hub=field(local,0),n=unary(c->norm,hub),
  matches=p1(X),arity=require_nat_cardinality(s),orbit=require_map_face_orbit(s),obs_op=require_map_degree_observations(s);
 Theorem definition=opened(guarded_op(c,GB_MAP_CONCLUSION),X,Y);
 ThmBody out=view(get_thm(definition)->f,boolean.Impl);
 Symbol all=out.y,u=fol_witness(all,false),map=p0(u),anchor=p1(u),obs=term(obs_op,map,pair(anchor,n));
 Theorem point=opened(op,X,u);
 ThmBody guard=view(get_thm(point)->f,boolean.Impl);
 Symbol known=both(rule.x,out.x),g=both(known,guard.x);
 Theorem giv=logic_extract(g,rule.x),tail=logic_and_right(giv),safe=logic_extract(g,out.x);
 Theorem valid=logic_extract(g,guard.x),minimal=logic_and_left(valid),live=logic_and_left(logic_and_right(valid));
 Theorem not_colorable=use(four_color_finitary_fact(s,"minimal-map-noncolorable",map,Y),minimal);
 Theorem raw=logic_and_left(use(four_color_finitary_fact(s,"map-counterexample-valid",map,Y),not_colorable));
 Symbol actual=unary(arity,term(orbit,map,anchor));
 valid=fol_align_conclusion(valid,both(get_thm(minimal)->y,both(get_thm(live)->y,eq_value(actual,n))));
 Theorem eligible=bool_implications_conjoin(raw,bool_implications_conjoin(minimal,live));
 safe=fol_rewrite(safe,four_color_guarded_safe_meaning(s,matches));
 GuardedMap env={.c=c,.arg=pair(map,anchor),.map=map,.anchor=anchor,.obs=obs,.hub=hub,.normal_hub=n,
  .matches=matches,.eligible=eligible,.checked=logic_and_left(tail),.hubs=logic_and_left(logic_and_right(tail)),
  .safe=safe,.map_guard=valid};
 Theorem avoid=guarded_map_avoid(&env,g);
 Theorem vector=fol_rewrite(logic_and_right(logic_and_right(tail)),opened(guarded_op(c,GB_VECTOR_CONCLUSION),X,Y));
 Theorem local_bound=opened(four_color_local_bound_require(s,LB_INSTANCE),local,obs);
 ThmBody bound=view(get_thm(local_bound)->f,boolean.Impl);
 Theorem bound_round=inst_round(local_bound,round_fit_guard(c,bound.x));
 Theorem vector_at=opened(vop,X,obs);
 Theorem vr=guarded_named_implication_round(vector_at,guarded_round_value(guarded_avoid_meaning(c,matches,obs)),bound_round);
 Theorem yields=fol_rewrite(guarded_instance_at(vector,obs,vr),vector_at);
 Theorem result=apply(yields,avoid);
 result=fol_align_conclusion(result,guard.y);
 Theorem map_round=guarded_named_implication_round(point,logic_proposition(guard.x),bound_round);
 Theorem claim=fol_rewrite_reverse(logic_curry(result),point);
 ThmBody required=view(get_thm(fol_evaluate(u,fol_body(all,false)))->f,boolean.Impl);
 if(!fol_match(get_thm(claim)->y,required.y))claim=fol_rewrite(claim,map_round);
 claim=fol_all_intro(all,fol_rewrite_reverse(claim,bool_implies_true(get_thm(claim)->y)));
 return fol_align_conclusion(fol_rewrite_reverse(logic_curry(claim),definition),rule.y);
}

static Theorem guarded_semantics(const Charge *c,const char *name,Symbol target){
 DefinitionState *s=c->s;bool map=!strcmp(name,"semantic-map-root"),vector=!strcmp(name,"semantic-guarded-root");
 (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 if(map){
  const char *laws[]={"quiz-match-occurrence","map-degree-match-hub-natural","minimal-map-noncolorable","map-counterexample-valid"};
  for(unsigned i=0;i<sizeof laws/sizeof *laws;++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)list_truth(s,"natural-and-fold-member",X,Y);
  (void)four_color_guarded_safe_meaning(s,X);
 }else if(vector){
  (void)four_color_finitary_fact(s,"part-fit-same-box",X,Y);
  (void)four_color_finitary_fact(s,"guarded-match-boxes-avoid",X,Y);
 }else{
  (void)four_color_finitary_fact(s,"part-fit-match-prefix",X,Y);
  (void)four_color_finitary_fact(s,"part-fit-match-boxes-read",X,Y);
  (void)four_color_finitary_fact(s,"local-fit-count-zero-image",X,Y);
  (void)named(c,"nat-member",X,Y,false);
 }
 (void)named(c,"to-nat-identity",X,Y,true);
 (void)named(c,"to-nat-idempotent",X,Y,true);
 (void)guarded_avoid_meaning(c,X,Y);
 FolOperator ops[]={{c->length,0,1},{c->norm,0,1},{c->nat,0,1},{c->lt,0,2},{c->add,0,2},{c->fit,0,2},{c->count,0,2},
  {c->data_bound,0,2},{c->charge,0,2},{c->instance,0,2},{c->allows,0,2},{c->targets,0,1},{c->sources,0,1},
  {four_color_local_bound_require(s,LB_INSTANCE),0,2},{four_color_local_bound_require(s,LB_BOX_EQ),0,2},
  {four_color_discharge_require(s,DR_BOX),0,1},{four_color_structure_require(s,SC_AT),0,2},
  {guarded_op(c,GB_VECTOR_INSTANCE),0,2},{guarded_op(c,GB_VECTOR_CONCLUSION),0,1},
  {guarded_op(c,GB_MAP_INSTANCE),0,2},{guarded_op(c,GB_MAP_CONCLUSION),0,1},
  {guarded_op(c,GB_AVOID_ROW),0,2},{guarded_op(c,GB_AVOID_ALL),0,2},{guarded_op(c,GB_MATCH_ROW),0,2},{guarded_op(c,GB_MATCH_ALL),0,2},
  {guarded_op(c,GB_SAFE_ROW),0,2},{guarded_op(c,GB_SAFE_ALL),0,2},{guarded_op(c,GB_EXCLUDED),0,1},
  {four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL),0,2},{four_color_semantic_bound_require(s,NB_MATCH_HUB_ALL),0,2},
  {four_color_semantic_bound_require(s,NB_MATCH_HUB_ROW),0,2},{four_color_quiz_match_require(s,QM_CHECK),0,1},
  {require_map_degree_observations(s),0,2},{require_part_map_fit(s),0,2},{require_part_map_exact_fit(s),0,2},
  {require_quiz_occurrence_premise(s),0,2},{require_quiz_occurrence_map(s),0,2},
  {require_map_minimal_counterexample(s),0,1},{require_map_configuration_occurs(s),0,2},{require_is_finite_map(s),0,1},
  {require_map_darts(s),0,1},{require_map_face_orbit(s),0,2},{require_nat_cardinality(s),0,1},
  {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol formula=get_thm(opened(target,X,Y))->f;
 Theorem result=map?guarded_map_closure(c,formula):vector?guarded_vector_closure(c,formula):guarded_avoid_zero(c,formula);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}
