/* The count-to-score stage applies each guarded local row, retaining the
 * scoped exclusions in HA_SAFE_ALL and using the checked HC_ENTRY_ALL rows. */
typedef struct {
 const HubcapScore *score;
 DefinitionState *s;
 DischargeOrdinals ordinals;
 Symbol assembly,align,align_row,align_all,local_row,local_all,safe_all,entry_all,entry_row;
 Symbol gb_conclusion,gb_instance,gb_safe,eq_sites,part_same,valid_part,normal_part,decode;
 Symbol obs,valid,darts,minimal,primitive_lt,instance;
 Symbol hcap,part,bounds,rows,map,anchor,where,n,actual,score_word,observations;
 Theorem live,geometry,part_fit,number,map_number,arity;
} HubcapLocal;

static Theorem hubcap_row_round(Theorem meaning){
 return chain(hubcap_round_from_meaning(meaning),proof_symm(ite_round_definition(get_thm(meaning)->out)));
}

static Theorem hubcap_quantified_fold(DefinitionState *s,Symbol op,Symbol row,Symbol n,Symbol input,Theorem number,
                                     Theorem row_meaning){
 Theorem rounding=hubcap_row_round(row_meaning);
 return four_color_bounded_row_law_with_round(s,op,row,n,input,number,rounding);
}
static Theorem hubcap_closed_fold(DefinitionState *s,Symbol op,Symbol row,Symbol n,Symbol input,Theorem natural,
                                  Theorem row_meaning){
 return exact_value(logic_close(hubcap_quantified_fold(s,op,row,n,input,natural,row_meaning)));
}
static Theorem hubcap_length_natural(const HubcapScore *v,Symbol word,Symbol g){
 return logic_from_truth(g,list_truth(v->s,"list-length-natural",word,Y));
}

static Theorem hubcap_part_leaf_meaning(const HubcapLocal *v,Symbol part,Symbol other,bool equality){
 DefinitionState *s=v->s;Symbol b=context.Bvar0,g=boolean.True;
 Symbol leaf=four_color_discharge_require(s,equality?DR_SECTOR_SAME:DR_SECTOR_VALID);
 Symbol scan=four_color_discharge_require(s,equality?DR_FIELD_EQ_ALL:DR_FIELDS_ALL);
 Symbol row=four_color_discharge_require(s,equality?DR_FIELD_EQ_ROW:DR_FIELDS_ROW);
 Symbol five=v->ordinals.raw[5],data=equality?score_pair(score_p1(part),score_p1(other)):part;
 Theorem check=opened(leaf,part,equality?other:part);
 Theorem row_meaning=equality?discharge_box_eq_row_meaning(s,row,b,ctx_lift(data)):opened(row,b,ctx_lift(data));
 if(equality){
  Symbol same=four_color_parts_require(s,PT_SAME);
  ThmBody call=view(get_thm(row_meaning)->f,same);
  row_meaning=chain(row_meaning,opened(same,call.x,call.y));
 }
 Theorem number=logic_from_truth(g,v->ordinals.typed[5]);
 Theorem fold=hubcap_closed_fold(s,scan,row,five,data,number,row_meaning);
 return chain(check,four_color_replace_structural_term(get_thm(check)->f,fold));
}

static Theorem hubcap_part_check_meaning(const HubcapLocal *v,Symbol part,Symbol other,bool equality){
 const HubcapScore *c=v->score;DefinitionState *s=v->s;
 Symbol op=four_color_discharge_require(s,equality?DR_SAME:DR_VALID),len=c->len;
 Symbol fold=four_color_discharge_require(s,equality?DR_EQ_ALL:DR_VALID_ALL),
  row=four_color_discharge_require(s,equality?DR_EQ_ROW:DR_VALID_ROW);
 Symbol n=unary(len,part),b=context.Bvar0,input=equality?score_pair(part,other):part;
 Symbol leaf=four_color_discharge_require(s,equality?DR_SECTOR_SAME:DR_SECTOR_VALID);
 Theorem outer=opened(op,part,equality?other:part);
 Theorem inner=opened(row,b,ctx_lift(input));
 ThmBody call=view(get_thm(inner)->f,leaf);
 inner=chain(inner,hubcap_part_leaf_meaning(v,call.x,call.y,equality));
 Theorem number=hubcap_length_natural(c,part,boolean.True);
 Theorem meaning=hubcap_closed_fold(s,fold,row,n,input,number,inner);
 return chain(outer,four_color_replace_structural_term(get_thm(outer)->f,meaning));
}
static Theorem hubcap_site_equality_meaning(const HubcapLocal *v,Symbol first,Symbol second){
 const HubcapScore *c=v->score;DefinitionState *s=v->s;
 Symbol n=unary(c->len,first),b=context.Bvar0,data=score_pair(first,second);
 Symbol rows=four_color_local_bound_require(s,LB_EX_EQ_ALL),row=four_color_local_bound_require(s,LB_EX_EQ_ROW);
 Theorem length=hubcap_length_natural(c,first,boolean.True);
 Theorem definition=opened(v->eq_sites,first,second);
 Theorem fold=hubcap_closed_fold(s,rows,row,n,data,length,opened(row,b,ctx_lift(data)));
 return chain(definition,four_color_replace_structural_term(get_thm(definition)->f,fold));
}

static Theorem hubcap_align_row_meaning(const HubcapLocal *v,Symbol i,Symbol data){
 Theorem definition=opened(v->align_row,i,data);
 ThmBody hub=view(get_thm(definition)->f,boolean.And),part=view(hub.y,boolean.And),fields=view(part.y,boolean.And);
 ThmBody same=view(part.x,v->part_same),sites=view(fields.x,v->eq_sites);
 Theorem shape=hubcap_part_check_meaning(v,same.x,same.y,true);
 Theorem entries=hubcap_site_equality_meaning(v,sites.x,sites.y);
 Theorem result=chain(definition,four_color_replace_structural_term(get_thm(definition)->f,shape));
 result=chain(result,four_color_replace_structural_term(get_thm(result)->f,entries));
 return result;
}
static Theorem hubcap_guarded_conclusion_meaning(const HubcapLocal *v,Symbol bound){
 Theorem definition=opened(v->gb_conclusion,bound,bound);
 ThmBody value=view(get_thm(definition)->f,boolean.Impl),safe=view(value.x,v->gb_safe);
 /* Keep the score-producing map instance folded under the quantifier. */
 Theorem quantified=four_color_guarded_safe_meaning(v->s,safe.y);
 return chain(definition,proof_congruence(boolean.Impl,quantified,proof_refl(value.y)));
}

static Theorem hubcap_raw_word_identity(const HubcapLocal *v,Theorem valid,Theorem nonempty){
 DefinitionState *s=v->s;
 Symbol word=v->part;
 Theorem typed=use(list_truth(s,"list-nonempty-valid",word,Y),nonempty);
 Theorem normalization=use(list_truth(s,"to-list-identity",word,Y),typed);
 Theorem unfold=opened(v->normal_part,word,word);
 ThmBody branch=view(get_thm(unfold)->f,conditional.Ite),choices=view(branch.y,boolean.Pair);
 unfold=chain(unfold,proof_symm(ite_round_condition(branch.x,choices.x,choices.y)));
 Theorem test=hubcap_round_from_meaning(hubcap_part_check_meaning(v,word,word,false));
 Theorem rounded=fol_rewrite(valid,test);
 Theorem fixed=discharge_ite_case(unfold,rounded,true);
 return logic_eq_transitive(fixed,normalization);
}
static Theorem hubcap_local_fit(const HubcapLocal *v,Symbol local,Theorem same,Theorem actual){
 DefinitionState *s=v->s;
 Symbol wanted=local_score_field(local,1),root=v->part;
 Symbol first=unary(v->decode,wanted),second=unary(v->decode,root),pair=score_pair(wanted,root);
 Theorem equality=use(four_color_finitary_fact(s,"discharge-part-box-same",pair,Y),same);
 Theorem fit=use(four_color_finitary_fact(s,"part-fit-same-box",score_pair(first,second),v->observations),equality);
 return fol_eq_rewrite_bounded(actual,logic_eq_symmetry(fit),NULL);
}

typedef struct {
 const HubcapLocal *v;
 Symbol local_word,hubcap_word,local_count,hubcap_count,zero,one,two;
 Theorem length,checked,entries;
} HubcapSites;

static Theorem hubcap_at_row(Theorem all,Symbol i,Theorem member,Theorem meaning){
 Symbol g=get_thm(member)->x;
 Theorem row=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,all),i),member,NULL);
 if(!fol_match(get_thm(row)->y,get_thm(meaning)->out))row=fol_rewrite_reverse(row,hubcap_round_from_meaning(meaning));
 return row;
}
static Theorem hubcap_read_site(const HubcapSites *p,Theorem bound,unsigned offset,Theorem inside){
 const HubcapLocal *v=p->v;const HubcapScore *c=v->score;DefinitionState *s=v->s;
 Symbol g=get_thm(bound)->x,b=context.Bvar0,i=v->ordinals.raw[offset],raw=term(c->read,p->hubcap_word,i);
 Symbol data=score_pair(p->local_word,p->hubcap_word),row=four_color_local_bound_require(s,LB_EX_EQ_ROW);
 Theorem leading=fol_rewrite(bound,opened(v->primitive_lt,raw,v->n));
 Theorem normalized=use(discharge_template_at(arithmetic_template(s,"to-nat-identity"),v->n,Y),logic_weaken(g,v->number));
 leading=discharge_move(leading,normalized,set_in(ctx_lift(raw),b));
 leading=fol_align_conclusion(leading,set_in(raw,v->n));
 Theorem index=fol_rewrite(hubcap_at_row(p->entries,i,inside,opened(row,i,data)),opened(row,i,data));
 Theorem natural=use(discharge_template_at(discharge_set_template(s,"nat-member"),v->n,raw),
  bool_implications_conjoin(logic_weaken(g,v->number),leading));
 Theorem cast=use(discharge_template_at(arithmetic_template(s,"to-nat-identity"),raw,Y),natural);
 index=logic_eq_transitive(index,cast);
 Symbol local_index=unary(c->normal,term(c->read,p->local_word,i));
 index=fol_align_conclusion(index,eq_value(local_index,raw));
 leading=discharge_move(leading,logic_eq_symmetry(logic_weaken(g,v->arity)),set_in(ctx_lift(raw),b));
 leading=discharge_move(leading,logic_eq_symmetry(index),set_in(b,ctx_lift(v->actual)));
 return bool_implications_conjoin(index,leading);
}

static Theorem hubcap_literal_position(const HubcapSites *p,Theorem length,unsigned index,unsigned size){
 const DischargeOrdinals *n=&p->v->ordinals;Symbol g=get_thm(length)->x,b=context.Bvar0;
 Theorem member=logic_from_truth(g,four_color_ordinal_literal_member(p->v->s,index,size));
 member=fol_rewrite_reverse(member,proof_congruence(sets.In,n->literal[index],n->literal[size]));
 member=discharge_move(member,logic_eq_symmetry(length),set_in(ctx_lift(n->raw[index]),b));
 return fol_align_conclusion(member,set_in(n->raw[index],p->local_count));
}
static Theorem hubcap_first_site(const HubcapSites *p,Theorem local_shape){
 Symbol g=get_thm(local_shape)->x;
 ThmBody alt=view(get_thm(local_shape)->y,boolean.Or);
 Symbol yes=both(g,alt.x),no=both(g,alt.y);
 Theorem a=hubcap_literal_position(p,logic_and_right(logic_assume(yes)),0,1);
 Theorem b=hubcap_literal_position(p,logic_and_right(logic_assume(no)),0,2);
 Theorem member=logic_or_cases(local_shape,a,b);
 Theorem operands=logic_and_right(logic_and_right(p->checked));
 Theorem left=logic_and_left(operands);
 return hubcap_read_site(p,left,0,member);
}
static Theorem hubcap_second_site(const HubcapSites *p,Theorem size){
 Symbol g=get_thm(size)->x;
 Theorem length=logic_eq_transitive(logic_eq_symmetry(logic_weaken(g,p->length)),size);
 length=fol_align_conclusion(length,eq_value(p->hubcap_count,p->two));
 Theorem check=logic_and_right(logic_and_right(logic_and_right(logic_weaken(g,p->checked))));
 Symbol guard=get_thm(check)->y;
 Theorem selected=discharge_ite_case(proof_refl(guard),length,true);
 check=fol_eq_rewrite_bounded(check,selected,NULL);
 return hubcap_read_site(p,check,1,hubcap_literal_position(p,size,1,2));
}

static Theorem hubcap_slot_shape(const HubcapSites *p,Theorem *first,Theorem *second){
 Symbol g=get_thm(p->checked)->x,b=context.Bvar0;
 Theorem count=logic_and_left(p->checked);
 Symbol lengths=term(boolean.Or,eq_value(b,ctx_lift(p->one)),eq_value(b,ctx_lift(p->two)));
 count=discharge_move(count,logic_eq_symmetry(p->length),lengths);
 *first=hubcap_first_site(p,count);
 Symbol two=eq_value(p->local_count,p->two),home=both(g,two);
 *second=hubcap_second_site(p,logic_and_right(logic_assume(home)));
 return bool_implications_conjoin(count,bool_implications_conjoin(logic_and_right(*first),logic_curry(logic_and_right(*second))));
}

static Theorem hubcap_local_bound_instance(const HubcapLocal *v,Symbol bound,Theorem local,Theorem safe,Theorem hub){
 const HubcapScore *c=v->score;DefinitionState *s=v->s;
 Symbol g=get_thm(local)->x,b=context.Bvar0;
 Theorem predicate=opened(v->gb_conclusion,bound,bound);
 local=fol_rewrite(local,predicate);
 local=fol_apply_bounded(local,safe,NULL);
 Theorem definition=opened(v->gb_instance,bound,v->where);
 ThmBody formula=view(get_thm(definition)->f,boolean.Impl),instance=view(formula.y,v->instance);
 Theorem instance_definition=opened(v->instance,instance.x,instance.y);
 ThmBody premise=view(get_thm(instance_definition)->f,boolean.Impl),fit=view(premise.x,boolean.And);
 ThmBody check=view(fit.y,c->fit);
 Theorem semantic=exact_value(four_color_finitary_fact(s,"part-fit-rows",check.x,check.y));
 Theorem proper=chain(instance_definition,four_color_replace_structural_term(get_thm(instance_definition)->f,semantic));
 Theorem round=hubcap_implication_round(definition,logic_proposition(formula.x),hubcap_round_from_meaning(proper));
 local=hubcap_scope_instance(local,v->where,round);
 local=fol_rewrite(local,definition);
 Theorem base=logic_and_right(logic_weaken(g,v->geometry));
 Theorem size=logic_eq_transitive(logic_weaken(g,v->arity),logic_eq_symmetry(hub));
 Theorem eligibility=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_right(base),size));
 local=fol_apply_bounded(local,eligibility,NULL);
 Symbol call=term(v->instance,ctx_lift(instance.x),term(v->obs,ctx_lift(v->map),score_pair(ctx_lift(v->anchor),b)));
 Theorem actual_size=logic_eq_transitive(hub,logic_eq_symmetry(logic_weaken(g,v->arity)));
 Theorem transport=fol_object_congruence(actual_size,call);
 transport=fol_align_conclusion(transport,eq_value(get_thm(local)->y,term(v->instance,instance.x,v->observations)));
 return fol_eq_rewrite_bounded(local,transport,NULL);
}

static Theorem hubcap_change_score_word(const HubcapLocal *v,Symbol old,Symbol next,Theorem size){
 const HubcapScore *c=v->score;Symbol b=context.Bvar0;
 Theorem value=fol_object_congruence(size,term(c->scores,ctx_lift(v->map),score_pair(ctx_lift(v->anchor),b)));
 return fol_align_conclusion(value,eq_value(old,next));
}
static Theorem hubcap_change_score_read(const HubcapLocal *v,Symbol observations,Theorem score_word,Theorem index){
 const HubcapScore *c=v->score;Symbol b=context.Bvar0,g=get_thm(index)->x;
 ThmBody p=view(get_thm(index)->y,equality_axioms.Eq);
 Theorem local=fol_object_congruence(index,unary(c->integer,term(c->read,ctx_lift(observations),b)));
 Theorem word=fol_object_congruence(logic_weaken(g,score_word),unary(c->integer,term(c->read,b,ctx_lift(p.y))));
 return logic_eq_transitive(local,word);
}
static Theorem hubcap_score_branch(const HubcapSites *p,Theorem bound,Theorem first,Theorem second,Theorem plus,Theorem minus,Symbol output,bool two){
 const HubcapLocal *v=p->v;const HubcapScore *c=v->score;Symbol b=context.Bvar0;
 Symbol g=get_thm(bound)->x,gate=eq_value(p->local_count,p->two),decision=two?gate:unary(boolean.Not,gate),local=both(g,decision);
 ThmBody premise=view(get_thm(bound)->y,c->le),target=view(output,c->le),
  sign=view(premise.y,c->sub),limits=view(target.y,c->sub);
 Theorem size=logic_and_right(logic_assume(local));
 Symbol length_eq=eq_value(p->hubcap_count,p->two);
 Symbol clause=eq_value(b,ctx_lift(p->two));
 if(!two)clause=unary(boolean.Not,clause);
 Theorem other=discharge_move(size,logic_weaken(local,p->length),clause);
 other=fol_align_conclusion(other,two?length_eq:unary(boolean.Not,length_eq));
 Theorem select=discharge_ite_case(proof_refl(premise.x),size,two);
 Theorem aligned_select=discharge_ite_case(proof_refl(target.x),other,two);
 Theorem transport=fol_align_conclusion(logic_weaken(local,first),eq_value(
   view(view(premise.x,conditional.Ite).y,boolean.Pair).y,
   view(view(target.x,conditional.Ite).y,boolean.Pair).y));
 if(two){
  ThmBody left=view(view(view(premise.x,conditional.Ite).y,boolean.Pair).x,c->add);
  ThmBody right=view(view(view(target.x,conditional.Ite).y,boolean.Pair).x,c->add);
  Theorem term2=fol_align_conclusion(logic_weaken(local,second),eq_value(left.y,right.y));
  Theorem left_transport=fol_object_congruence(transport,term(c->add,b,ctx_lift(left.y)));
  Theorem right_transport=fol_object_congruence(term2,term(c->add,ctx_lift(right.x),b));
  transport=logic_eq_transitive(left_transport,right_transport);
 }
 transport=logic_eq_transitive(logic_eq_transitive(select,transport),logic_eq_symmetry(aligned_select));
 Theorem positive=fol_align_conclusion(logic_weaken(local,plus),eq_value(sign.x,limits.x));
 Theorem negative=fol_align_conclusion(logic_weaken(local,minus),eq_value(sign.y,limits.y));
 Theorem pos=fol_object_congruence(positive,term(c->sub,b,ctx_lift(sign.y)));
 Theorem neg=fol_object_congruence(negative,term(c->sub,ctx_lift(limits.x),b));
 Theorem allowance=logic_eq_transitive(pos,neg);
 Theorem result=discharge_move(logic_weaken(local,bound),transport,term(c->le,b,ctx_lift(premise.y)));
 result=discharge_move(result,allowance,term(c->le,ctx_lift(target.x),b));
 return fol_align_conclusion(result,output);
}
static Theorem hubcap_derive_local_score(const HubcapLocal *v,Symbol index,Theorem valid_entry,Theorem alignment,Theorem local,Theorem safe){
 const HubcapScore *c=v->score;DefinitionState *s=v->s;Symbol g=get_thm(valid_entry)->x;
 Symbol bound=term(c->read,v->bounds,index),data=score_p0(bound);
 alignment=fol_rewrite(alignment,opened(v->align_row,index,X));
 Theorem hub=logic_and_left(alignment),part=logic_and_left(logic_and_right(alignment));
 Theorem rest=logic_and_right(logic_and_right(alignment)),site_check=logic_and_left(rest),signs=logic_and_right(rest);
 ThmBody pair=view(get_thm(part)->y,v->part_same);
 Theorem same=hubcap_part_check_meaning(v,pair.x,pair.y,true);
 part=fol_rewrite(part,hubcap_round_from_meaning(same));
 part=fol_rewrite_reverse(part,ite_round_definition(get_thm(same)->out));
 ThmBody words=view(get_thm(site_check)->y,v->eq_sites);
 Theorem site_meaning=hubcap_site_equality_meaning(v,words.x,words.y);
 Theorem entries=fol_rewrite(site_check,site_meaning);

 HubcapSites p={.v=v,.local_word=words.x,.hubcap_word=words.y,
  .local_count=unary(c->len,words.x),.hubcap_count=unary(c->len,words.y),
  .zero=v->ordinals.raw[0],.one=v->ordinals.raw[1],.two=v->ordinals.raw[2],
  .length=logic_and_left(entries),.checked=valid_entry,.entries=logic_and_right(entries)};
 p.length=fol_align_conclusion(p.length,eq_value(p.local_count,p.hubcap_count));
 Theorem first,second;
 Theorem slots=hubcap_slot_shape(&p,&first,&second);
 Theorem fit=hubcap_local_fit(v,data,part,logic_weaken(g,v->part_fit));
 Theorem instance=hubcap_local_bound_instance(v,bound,local,safe,hub);
 Theorem geometry=logic_weaken(g,v->geometry);
 Theorem size=logic_eq_transitive(hub,logic_eq_symmetry(logic_weaken(g,v->arity)));
 Theorem evidence=bool_implications_conjoin(logic_and_left(geometry),bool_implications_conjoin(
  logic_and_left(logic_and_right(geometry)),bool_implications_conjoin(logic_and_right(logic_and_right(geometry)),size)));
 Theorem local_score=use(four_color_finitary_fact(s,"map-discharge-local-score",data,v->where),
  bool_implications_conjoin(evidence,bool_implications_conjoin(slots,bool_implications_conjoin(fit,instance))));

 Symbol actual=term(c->scores,v->map,score_pair(v->anchor,v->actual));
 Theorem score_word=hubcap_change_score_word(v,actual,v->score_word,logic_weaken(g,v->arity));
 first=hubcap_change_score_read(v,actual,score_word,logic_and_left(first));
 second=hubcap_change_score_read(v,actual,score_word,logic_and_left(second));
 Symbol gate=eq_value(p.local_count,p.two);
 Theorem theorem=opened(c->row,index,score_pair(v->hcap,v->score_word));
 Symbol evidence_bound=get_thm(theorem)->f;
 Theorem plus=logic_and_left(signs),minus=logic_and_right(signs);
 Theorem a_branch=hubcap_score_branch(&p,local_score,first,second,plus,minus,evidence_bound,true);
 Theorem b_branch=hubcap_score_branch(&p,local_score,first,second,plus,minus,evidence_bound,false);
 Theorem result=c4_case_split(g,gate,a_branch,b_branch);
 return fol_rewrite_reverse(result,theorem);
}

static Theorem hubcap_raw_part_fit(const HubcapLocal *v,Theorem top,Theorem part_valid,Theorem width){
 const HubcapScore *c=v->score;DefinitionState *s=v->s;
 Symbol b=context.Bvar0,zero=boolean.False;
 Theorem has=use(four_color_finitary_fact(s,"map-spoke-face-arity",v->map,v->anchor),v->geometry);
 Symbol four=view(get_thm(has)->y,sets.In).x;
 Theorem positive=set_member_nonempty(v->actual,four,has);
 Theorem same_length=logic_eq_transitive(width,logic_eq_symmetry(v->arity));
 Theorem nonempty=discharge_move(positive,logic_eq_symmetry(same_length),unary(boolean.Not,eq_value(b,zero)));
 Theorem normalize=hubcap_raw_word_identity(v,part_valid,nonempty);
 Theorem definition=opened(c->discharge_fit,v->part,v->where);
 ThmBody call=view(get_thm(definition)->f,c->part_fit);
 Theorem formula=opened(c->part_fit,call.x,call.y);
 Theorem checked=logic_and_right(fol_rewrite(fol_rewrite(top,definition),formula));
 Symbol guard=term(c->fit,unary(v->decode,b),
  term(v->obs,ctx_lift(v->map),score_pair(ctx_lift(v->anchor),unary(c->len,b))));
 checked=discharge_move(checked,normalize,guard);
 Symbol width_guard=term(c->fit,ctx_lift(unary(v->decode,v->part)),
  term(v->obs,ctx_lift(v->map),score_pair(ctx_lift(v->anchor),b)));
 checked=discharge_move(checked,same_length,width_guard);
 return fol_align_conclusion(checked,term(c->fit,unary(v->decode,v->part),v->observations));
}

static Theorem hubcap_score_checks(const HubcapLocal *v,Symbol h,Symbol word,Theorem aligned,
                                   Theorem checked,Theorem local,Theorem safe,Theorem sizes){
 const HubcapScore *c=v->score;DefinitionState *s=v->s;Symbol g=get_thm(aligned)->x,b=context.Bvar0;
 Symbol n=unary(c->len,v->rows),m=unary(c->len,v->bounds);
 Symbol safe_row=four_color_hubcap_assembly_require(s,HA_SAFE_ROW);
 Theorem nn=hubcap_length_natural(c,v->rows,boolean.True),mn=hubcap_length_natural(c,v->bounds,boolean.True);
 Theorem check_meaning=opened(v->entry_row,b,ctx_lift(h));
 Theorem align_meaning=hubcap_align_row_meaning(v,b,ctx_lift(X));
 Theorem bound_meaning=opened(v->local_row,b,ctx_lift(v->bounds));
 ThmBody bound=view(get_thm(bound_meaning)->f,v->gb_conclusion);
 bound_meaning=chain(bound_meaning,hubcap_guarded_conclusion_meaning(v,bound.x));
 Theorem safe_meaning=opened(safe_row,b,ctx_lift(v->bounds));ThmBody scope=view(get_thm(safe_meaning)->f,v->gb_safe);
 safe_meaning=chain(safe_meaning,four_color_guarded_safe_meaning(s,scope.y));
 Theorem an=hubcap_closed_fold(s,v->align_all,v->align_row,m,X,mn,align_meaning);
 Theorem en=hubcap_closed_fold(s,v->entry_all,v->entry_row,n,h,nn,check_meaning);
 Theorem ln=hubcap_closed_fold(s,v->local_all,v->local_row,m,v->bounds,mn,bound_meaning);
 Theorem sn=hubcap_closed_fold(s,v->safe_all,safe_row,m,v->bounds,mn,safe_meaning);
 aligned=fol_rewrite(aligned,an);checked=fol_rewrite(checked,en);
 local=fol_rewrite(local,ln);safe=fol_rewrite(safe,sn);

 Theorem law=hubcap_premise_meaning(c,h,word);
 Symbol all=get_thm(law)->f,i=fol_witness(all,false),home=both(g,set_in(i,n));
 Theorem member=logic_and_right(logic_assume(home));
 Theorem row_index=discharge_move(member,logic_eq_symmetry(logic_weaken(home,sizes)),set_in(ctx_lift(i),b));
 row_index=fol_align_conclusion(row_index,set_in(i,m));
 Theorem check=hubcap_at_row(checked,i,member,opened(v->entry_row,i,h));
 check=fol_rewrite(check,opened(v->entry_row,i,h));
 Theorem align=hubcap_at_row(aligned,i,row_index,hubcap_align_row_meaning(v,i,X));
 Theorem local_row=opened(v->local_row,i,v->bounds);
 ThmBody guarded=view(get_thm(local_row)->f,v->gb_conclusion);
 Theorem bound_row=chain(local_row,hubcap_guarded_conclusion_meaning(v,guarded.x));
 Theorem proved=fol_rewrite(hubcap_at_row(local,i,row_index,bound_row),local_row);
 Theorem safe_def=opened(safe_row,i,v->bounds);
 ThmBody value=view(get_thm(safe_def)->f,v->gb_safe);
 Theorem safe_row_meaning=chain(safe_def,four_color_guarded_safe_meaning(s,value.y));
 Theorem exclusions=fol_rewrite(hubcap_at_row(safe,i,row_index,safe_row_meaning),safe_def);
 Theorem result=hubcap_derive_local_score(v,i,check,align,proved,exclusions);
 Theorem entries=fol_all_intro(all,logic_curry(result));
 return fol_rewrite_reverse(entries,law);
}

static Theorem hubcap_scores_from_counts(const HubcapScore *c,ThmBody goal){
 DefinitionState *s=c->s;Symbol b=context.Bvar0;
 HubcapLocal v={.score=c,.s=s,
  .assembly=four_color_hubcap_assembly_require(s,HA_PREMISE),.align=four_color_hubcap_assembly_require(s,HA_ALIGN),
  .align_row=four_color_hubcap_assembly_require(s,HA_ALIGN_ROW),.align_all=four_color_hubcap_assembly_require(s,HA_ALIGN_ALL),
  .local_row=four_color_hubcap_assembly_require(s,HA_LOCAL_ROW),.local_all=four_color_hubcap_assembly_require(s,HA_LOCAL_ALL),
  .safe_all=four_color_hubcap_assembly_require(s,HA_SAFE_ALL),
  .entry_all=four_color_hubcap_require(s,HC_ENTRY_ALL),.entry_row=four_color_hubcap_require(s,HC_ENTRY_ROW),
  .gb_conclusion=four_color_guarded_bound_require(s,GB_MAP_CONCLUSION),.gb_instance=four_color_guarded_bound_require(s,GB_MAP_INSTANCE),
  .gb_safe=four_color_guarded_bound_require(s,GB_SAFE_ALL),.eq_sites=four_color_local_bound_require(s,LB_EX_EQ),
  .part_same=four_color_discharge_require(s,DR_SAME),.valid_part=four_color_discharge_require(s,DR_VALID),
  .normal_part=require_to_discharge_part(s),.decode=four_color_discharge_require(s,DR_BOX),
  .obs=require_map_degree_observations(s),.valid=require_is_finite_map(s),.darts=require_map_darts(s),
  .minimal=require_map_minimal_counterexample(s),.primitive_lt=four_color_structure_require(s,SC_LT),
  .instance=four_color_local_bound_require(s,LB_INSTANCE)};
 DischargeOrdinals *n=&v.ordinals;
 *n=(DischargeOrdinals){.s=s,.normal=c->normal,.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 FolOperator ops[]={{v.assembly,0,1},{v.align,0,1},{v.align_row,0,2},{v.align_all,0,2},{v.local_row,0,2},{v.local_all,0,2},
  {v.safe_all,0,2},{four_color_hubcap_assembly_require(s,HA_SAFE_ROW),0,2},{v.entry_all,0,2},{v.entry_row,0,2},
  {v.gb_conclusion,0,1},{v.gb_instance,0,2},{v.gb_safe,0,2},{v.eq_sites,0,2},{v.part_same,0,2},{v.valid_part,0,1},
  {v.obs,0,2},{v.valid,0,1},{v.darts,0,1},{v.minimal,0,1},{v.primitive_lt,0,2},{v.instance,0,2},
  {n->natural,0,1},{n->next,0,1},{four_color_local_bound_require(s,LB_EX_EQ_ALL),0,2},{four_color_local_bound_require(s,LB_EX_EQ_ROW),0,2},
  {four_color_discharge_require(s,DR_FIELDS_ALL),0,2},{four_color_discharge_require(s,DR_FIELDS_ROW),0,2},
  {four_color_discharge_require(s,DR_SECTOR_VALID),0,1},{four_color_discharge_require(s,DR_VALID_ALL),0,2},
  {four_color_discharge_require(s,DR_VALID_ROW),0,2},{four_color_discharge_require(s,DR_SECTOR_SAME),0,2},
  {four_color_discharge_require(s,DR_FIELD_EQ_ALL),0,2},{four_color_discharge_require(s,DR_FIELD_EQ_ROW),0,2},
  {four_color_discharge_require(s,DR_EQ_ALL),0,2},{four_color_discharge_require(s,DR_EQ_ROW),0,2},
  {four_color_parts_require(s,PT_SAME),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 discharge_ordinals(n,5);
 v.hcap=score_p0(X);v.part=score_p0(score_p1(X));v.bounds=score_p1(score_p1(X));v.rows=score_p1(v.hcap);
 Theorem stage=opened(c->score_stage,X,X),conclusion=opened(c->score_conclusion,X,X);
 ThmBody scoped=view(get_thm(conclusion)->f,boolean.Impl);
 v.where=fol_witness(scoped.y,false);v.map=score_p0(v.where);v.anchor=score_p1(v.where);
 Theorem score_def=opened(c->score_inst,X,v.where);
 ThmBody score=view(get_thm(score_def)->f,boolean.Impl),premises=view(score.y,c->premise);
 Symbol g=both(goal.x,scoped.x),home=both(g,score.x);
 v.score_word=premises.y;
 Theorem initial=opened(v.assembly,X,X);
 Theorem checked=fol_rewrite(logic_extract(home,goal.x),initial);
 Theorem alignment=fol_rewrite(logic_and_left(checked),opened(v.align,X,X));
 Theorem tail=logic_and_right(checked),entry=logic_and_left(tail),local=logic_and_right(logic_and_right(tail));
 Theorem layout=logic_extract(home,score.x),minimal=logic_and_left(layout);
 Theorem members=logic_and_right(layout);v.live=logic_and_left(members);
 Theorem geometry=logic_and_right(members);v.arity=logic_and_left(geometry);
 ThmBody size=view(get_thm(v.arity)->y,equality_axioms.Eq);
 v.actual=size.x;v.n=size.y;
 v.observations=term(v.obs,v.map,score_pair(v.anchor,v.actual));
 Theorem valid=use(four_color_finitary_fact(s,"embedding-dart-valid",v.map,v.anchor),v.live);
 v.geometry=bool_implications_conjoin(valid,bool_implications_conjoin(minimal,v.live));
 Symbol orbit=term(c->orbit,v.map,v.anchor);
 v.map_number=logic_from_truth(home,cardinal_truth(s,"nat-cardinality-natural",orbit,Y));
 v.number=discharge_move(v.map_number,v.arity,unary(n->natural,b));
 Theorem part_valid=logic_and_left(alignment),fields=logic_and_right(alignment),width=logic_and_left(fields);
 Theorem tables=logic_and_right(fields),sizes=logic_and_left(tables);
 v.part_fit=hubcap_raw_part_fit(&v,logic_and_right(geometry),part_valid,width);
 Theorem rows=hubcap_score_checks(&v,v.hcap,v.score_word,logic_and_right(tables),entry,local,logic_extract(home,scoped.x),sizes);
 rows=fol_align_conclusion(rows,score.y);
 Theorem guard=hubcap_scope_guard_round(c,score.x);
 Theorem semantic=hubcap_premise_meaning(c,v.hcap,v.score_word);
 Theorem round=hubcap_implication_round(score_def,guard,hubcap_round_from_meaning(semantic));
 Theorem available=hubcap_scope_all(scoped.y,v.where,rows,score_def,round);
 available=fol_rewrite_reverse(logic_curry(available),conclusion);
 Theorem aggregate=fol_rewrite(logic_assume(goal.x),initial);
 aggregate=logic_and_left(logic_and_right(logic_and_right(aggregate)));
 Theorem result=fol_rewrite_reverse(bool_implications_conjoin(aggregate,available),stage);
 fol_operators_end(folds,sizeof ops/sizeof *ops);
 return fol_align_conclusion(result,goal.y);
}
