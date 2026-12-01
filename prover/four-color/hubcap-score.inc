/* Applying an abstract hubcap to the actual score word uses exactly the
 * scoped premises in HA_SCORE_STAGE and the native charge expression. */
typedef struct {
 DefinitionState *s;
 Symbol premise,row,charge,total,check,hc_conclusion;
 Symbol score_inst,score_conclusion,score_stage,final_inst,conclusion;
 Symbol len,normal,fit,part_fit,discharge_fit,map_charge,orbit,card,scores,read;
 Symbol add,sub,mul,le,integer,rec;
} HubcapScore;

static Theorem hubcap_round_from_meaning(Theorem meaning){
 return chain(meaning,proof_symm(logic_round_result(meaning)));
}
static Theorem hubcap_implication_round(Theorem definition,Theorem premise,Theorem conclusion){
 ThmBody body=view(get_thm(definition)->f,boolean.Impl);
 Theorem inside=proof_congruence(boolean.Impl,premise,conclusion);
 inside=chain(inside,proof_symm(ite_round_boolean(boolean.Impl,body.x,body.y)));
 return chain(chain(definition,inside),
  ite_rewrite(proof_symm(definition),proof_refl(boolean.True),proof_refl(boolean.False)));
}

static Symbol hubcap_premise_quantifier(const HubcapScore *v,Symbol h,Symbol scores){
 Symbol n=unary(v->len,score_p1(h)),b=context.Bvar0;
 Symbol body=term(v->row,b,score_pair(ctx_lift(h),ctx_lift(scores)));
 return quant_all_implies(set_in(b,ctx_lift(n)),body);
}
static Theorem hubcap_premise_meaning_build(void *data){
 const HubcapScore *v=data;DefinitionState *s=v->s;
 Symbol b=context.Bvar0,rows=score_p1(X),n=unary(v->len,rows);
 Symbol raw=term(v->row,b,score_pair(ctx_lift(X),ctx_lift(Y)));
 FolOperator ops[]={{v->len,0,1},{v->row,0,2},{v->le,0,2},{v->read,0,2}};
 FolFold scopes[4];fol_operators_begin(scopes,4,ops);
 Theorem meaning=opened(v->row,b,score_pair(ctx_lift(X),ctx_lift(Y)));
 ThmBody comparison=view(get_thm(meaning)->f,v->le);
 meaning=chain(meaning,opened(v->le,comparison.x,comparison.y));
 Theorem round=chain(round_discharge_definition(meaning),proof_symm(ite_round_definition(get_thm(meaning)->out)));
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",rows,Y));
 Theorem result=four_color_bounded_conjunction_law(s,v->premise,X,Y,n,raw,number,round);
 result=fol_align_conclusion(result,eq_value(term(v->premise,X,Y),hubcap_premise_quantifier(v,X,Y)));
 fol_operators_end(scopes,4);return exact_value(logic_close(result));
}
static Theorem hubcap_premise_meaning(const HubcapScore *v,Symbol h,Symbol scores){
 (void)fol_prove_unary(v->len);
 Symbol native=term(v->premise,X,Y),semantic=hubcap_premise_quantifier(v,X,Y);
 Theorem law=lemma_require("four-color.hubcap-score-premises-quantified.v1",
  (ThmBody){native,semantic,X,Y},hubcap_premise_meaning_build,(void *)v);
 return proof_equation(proof_template_instantiate(law,h,scores));
}

static Theorem hubcap_fit_meaning(const HubcapScore *v,Symbol part,Symbol where){
 DefinitionState *s=v->s;
 Theorem normalized=opened(v->discharge_fit,part,where);
 ThmBody call=view(get_thm(normalized)->f,v->part_fit);
 Theorem fit=opened(v->part_fit,call.x,call.y);
 ThmBody parts=view(get_thm(fit)->f,boolean.And),rows=view(parts.y,v->fit);
 Theorem quantified=exact_value(four_color_finitary_fact(s,"part-fit-rows",rows.x,rows.y));
 return chain(chain(normalized,fit),proof_congruence(boolean.And,proof_refl(parts.x),quantified));
}
static Theorem hubcap_scope_guard_round(const HubcapScore *v,Symbol guard){
 ThmBody min=view(guard,boolean.And),dart=view(min.y,boolean.And),body=view(dart.y,boolean.And),
  fit=view(body.y,v->discharge_fit);
 Theorem meaning=hubcap_fit_meaning(v,fit.x,fit.y);
 Theorem round=hubcap_round_from_meaning(meaning);
 unsigned count=3;Symbol left[]={body.x,dart.x,min.x};Symbol right=body.y;
 for(unsigned i=0;i<count;++i){
  round=chain(proof_congruence(boolean.And,logic_proposition(left[i]),round),proof_symm(ite_round_and(left[i],right)));
  right=both(left[i],right);
 }
 return round;
}

static Theorem hubcap_scope_instance(Theorem all,Symbol witness,Theorem round){
 Symbol g=get_thm(all)->x;
 Theorem result=fol_apply_bounded(fol_all_eliminate(all,witness),logic_from_truth(g,proof_refl(boolean.True)),NULL);
 if(!fol_match(get_thm(result)->y,get_thm(round)->out))result=fol_rewrite_reverse(result,round);
 return result;
}
static Theorem hubcap_scope_all(Symbol all,Symbol witness,Theorem result,Theorem definition,Theorem round){
 Theorem claim=fol_rewrite_reverse(logic_curry(result),definition);
 ThmBody body=view(get_thm(fol_evaluate(witness,fol_body(all,false)))->f,boolean.Impl);
 if(!fol_match(get_thm(claim)->y,body.y))claim=fol_rewrite(claim,round);
 return fol_all_intro(all,fol_rewrite_reverse(claim,bool_implies_true(get_thm(claim)->y)));
}
static Theorem hubcap_expand_charge(const HubcapScore *v,Symbol h,Symbol scores){
 Theorem outer=opened(v->charge,h,scores);
 ThmBody sides=view(get_thm(outer)->f,v->add),total=view(sides.y,v->total);
 return chain(outer,proof_congruence(v->add,proof_refl(sides.x),opened(v->total,total.x,total.y)));
}
static Theorem hubcap_charge_transport(const HubcapScore *v,Symbol h,Symbol map,Symbol anchor,Symbol score_word,Theorem arity){
 DefinitionState *s=v->s;Symbol g=get_thm(arity)->x,b=context.Bvar0;
 ThmBody sizes=view(get_thm(arity)->y,equality_axioms.Eq);
 Symbol actual=sizes.x,n=sizes.y,actual_word=term(v->scores,map,score_pair(anchor,actual));
 Theorem change_word=fol_object_congruence(logic_eq_symmetry(arity),term(v->scores,ctx_lift(map),score_pair(ctx_lift(anchor),b)));
 change_word=fol_align_conclusion(change_word,eq_value(score_word,actual_word));
 Theorem change=fol_object_congruence(change_word,term(v->charge,ctx_lift(h),b));

 Theorem same=hubcap_expand_charge(v,h,actual_word),definition=opened(v->map_charge,map,anchor);
 ThmBody native=view(get_thm(definition)->f,v->charge);
 Theorem target=chain(definition,hubcap_expand_charge(v,native.x,native.y));
 ThmBody value=view(get_thm(same)->f,v->add),base=view(value.x,v->sub),scale=view(base.y,v->mul);
 ThmBody sum=view(value.y,v->rec),params=view(sum.x,boolean.Pair);
 Symbol number=term(v->mul,ctx_lift(scale.x),b),base_expression=term(v->sub,ctx_lift(base.x),number);
 Symbol total=term(v->rec,score_pair(ctx_lift(params.x),b),ctx_comp(sum.y,ctx_keep(context.Tail)));
 Symbol formula=term(v->add,base_expression,total);
 Symbol face=term(v->orbit,map,anchor);
 Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 Theorem fixed=use(discharge_template_at(arithmetic_template(s,"to-nat-identity"),actual,Y),natural);
 Theorem both_natural=logic_eq_transitive(logic_eq_symmetry(arity),logic_eq_symmetry(fixed));
 both_natural=fol_align_conclusion(both_natural,eq_value(n,unary(v->normal,actual)));
 Theorem same_value=fol_object_congruence(both_natural,formula);
 same_value=fol_align_conclusion(same_value,eq_value(get_thm(same)->f,get_thm(target)->f));
 Theorem result=logic_eq_transitive(change,under(g,same));
 result=logic_eq_transitive(result,same_value);
 return logic_eq_transitive(result,under(g,proof_symm(target)));
}

static Theorem hubcap_score_to_charge(const HubcapScore *v,ThmBody goal){
 Symbol hcap=score_p0(X),z=boolean.False,b=context.Bvar0;
 Theorem conclusion=opened(v->conclusion,X,X);
 ThmBody safe=view(get_thm(conclusion)->f,boolean.Impl);
 Symbol u=fol_witness(safe.y,false);
 Theorem final_instance=opened(v->final_inst,X,u);
 ThmBody output=view(get_thm(final_instance)->f,boolean.Impl);
 Symbol g=both(goal.x,safe.x),home=both(g,output.x);
 Theorem stage=fol_rewrite(logic_extract(home,goal.x),opened(v->score_stage,X,X));
 Theorem score=fol_rewrite(logic_and_right(stage),opened(v->score_conclusion,X,X));
 score=fol_apply_bounded(score,logic_extract(home,safe.x),NULL);
 Theorem instance=opened(v->score_inst,X,u);
 ThmBody actual=view(get_thm(instance)->f,boolean.Impl),prem=view(actual.y,v->premise);
 Symbol scores=prem.y,where=u,map=score_p0(where),dart=score_p1(where);
 Theorem round_guard=hubcap_scope_guard_round(v,output.x);
 Theorem premises=hubcap_premise_meaning(v,hcap,scores);
 Theorem round_inst=hubcap_implication_round(instance,round_guard,hubcap_round_from_meaning(premises));
 score=hubcap_scope_instance(score,u,round_inst);
 score=fol_rewrite(score,instance);
 score=fol_apply_bounded(score,logic_extract(home,output.x),NULL);

 Theorem weight=fol_rewrite(logic_and_left(stage),opened(v->hc_conclusion,hcap,hcap));
 Theorem bound=fol_all_eliminate(weight,scores);
 ThmBody at=view(get_thm(bound)->y,boolean.Impl);
 score=fol_align_conclusion(score,get_thm(premises)->out);
 if(!fol_match(get_thm(score)->y,at.x))score=fol_rewrite(score,hubcap_round_from_meaning(premises));
 Theorem value=fol_apply_bounded(bound,score,NULL);
 Theorem condition=logic_extract(home,output.x);
 Theorem arity=logic_and_left(logic_and_right(logic_and_right(condition)));
 Theorem native=hubcap_charge_transport(v,hcap,map,dart,scores,arity);
 value=discharge_move(value,native,term(v->le,b,z));
 value=fol_align_conclusion(value,output.y);
 ThmBody signed_limit=view(output.y,v->le);
 Theorem round_value=round_discharge_definition(opened(v->le,signed_limit.x,signed_limit.y));
 Theorem final_round=hubcap_implication_round(final_instance,round_guard,round_value);
 Theorem instances=hubcap_scope_all(safe.y,u,value,final_instance,final_round);
 Theorem result=fol_rewrite_reverse(logic_curry(instances),conclusion);
 return fol_align_conclusion(result,goal.y);
}

static Theorem hubcap_scores_from_counts(const HubcapScore *,ThmBody);
static Theorem hubcap_score_theorem(DefinitionState *s,Symbol target,bool counts){
 if(counts){
  const char *deps[]={"map-discharge-local-score","discharge-part-box-same","part-fit-same-box",
    "embedding-dart-valid","map-spoke-face-arity"};
  for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  (void)list_truth(s,"list-nonempty-valid",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
  (void)four_color_guarded_safe_meaning(s,X);
 }
 (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)arithmetic_template(s,"to-nat-identity");
 HubcapScore v={.s=s,
  .premise=four_color_hubcap_require(s,HC_PREMISES),.row=four_color_hubcap_require(s,HC_PREMISE_ROW),
  .charge=four_color_hubcap_require(s,HC_CHARGE),.total=four_color_hubcap_require(s,HC_TOTAL),
  .check=four_color_hubcap_require(s,HC_CHECK),.hc_conclusion=four_color_hubcap_require(s,HC_CONCLUSION),
  .score_inst=four_color_hubcap_assembly_require(s,HA_SCORE_INSTANCE),.score_conclusion=four_color_hubcap_assembly_require(s,HA_SCORE_CONCLUSION),
  .score_stage=four_color_hubcap_assembly_require(s,HA_SCORE_STAGE),.final_inst=four_color_hubcap_assembly_require(s,HA_FINAL_INSTANCE),
  .conclusion=four_color_hubcap_assembly_require(s,HA_CONCLUSION),.len=require_list_length(s),.normal=require_to_nat(s),
  .fit=four_color_parts_require(s,PT_FIT),.part_fit=require_part_map_fit(s),.discharge_fit=require_discharge_map_fit(s),
  .map_charge=require_map_discharge_charge(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),
  .scores=require_map_discharge_scores(s),.read=four_color_structure_require(s,SC_AT),
  .add=require_integer_add(s),.sub=require_integer_sub(s),.mul=require_integer_mul(s),
  .le=require_integer_le(s),.integer=require_to_int(s),.rec=require_natural_recursion(s)};
 (void)hubcap_premise_meaning(&v,X,Y);
 FolOperator ops[]={{v.premise,0,2},{v.row,0,2},{v.charge,0,2},{v.total,0,2},{v.hc_conclusion,0,1},
  {v.score_inst,0,2},{v.score_conclusion,0,1},{v.score_stage,0,1},{v.final_inst,0,2},{v.conclusion,0,1},
  {v.len,0,1},{v.normal,0,1},{v.fit,0,2},{v.part_fit,0,2},{v.discharge_fit,0,2},{v.map_charge,0,2},
  {v.orbit,0,2},{v.card,0,1},{v.scores,0,2},{v.read,0,2},{v.add,0,2},{v.sub,0,2},{v.mul,0,2},{v.le,0,2},
  {v.integer,0,1},{require_map_darts(s),0,1},{require_map_minimal_counterexample(s),0,1},
  {require_map_degree_observations(s),0,2},{require_to_discharge_part(s),0,1},{four_color_discharge_require(s,DR_BOX),0,1},
  {four_color_hubcap_assembly_require(s,HA_SAFE_ALL),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops+1];fol_operators_begin(scopes,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(scopes+sizeof ops/sizeof *ops,v.rec);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=counts?hubcap_scores_from_counts(&v,goal):hubcap_score_to_charge(&v,goal);
 fol_operators_end(scopes,sizeof ops/sizeof *ops+1);return result;
}
