typedef struct {
 DischargeOrdinals ordinals;
 ConverseC5 placement;
 Symbol c4,c4_hat,ok,same,lt,cons,constraints,source[2],point,tail_fit;
 Theorem eligible,valid_sector,source_field[2][5],target_field[5],degree_eq[5],head_read,tail_read,
   free_hat,free_fan,irreflexive,asymmetric;
} ConverseC4;

typedef struct {
 const DischargeOrdinals *ordinals;
 Theorem head_read,tail_read,irreflexive,asymmetric;
} DischargeSectorProof;

static Theorem negate_value(Theorem truth){
 truth=proof_equation(truth);
 Symbol p=view(get_thm(truth)->f,boolean.Not).x;
 Theorem negative=proof_diagonal_congruence(boolean.Not,proof_symm(truth));
 Theorem involution=proof_equation(proof_instantiate(boolean.involution,p,Y));
 return chain(chain(involution,negative),bool_evaluate(unary(boolean.Not,boolean.True)));
}
static Theorem discharge_literal_lt(const DischargeOrdinals *n,unsigned a,unsigned b,Theorem irreflexive,Theorem asymmetric){
 DefinitionState *s=n->s;Symbol g=boolean.True,lo=n->ordinal[a],hi=n->ordinal[b],lt=four_color_structure_require(s,SC_LT);
 Theorem known;
 if(a<b)known=proof_symm(proof_equation(four_color_ordinal_literal_member(s,a,b)));
 else if(a==b)known=negate_value(proof_template_instantiate(irreflexive,lo,Y));
 else{
  Symbol lower=set_in(hi,lo),upper=set_in(lo,hi),apart=unary(boolean.Not,both(lower,upper));
  Symbol atoms[]={lower,upper};
  Theorem rule=boolean_tautology(term(boolean.Impl,both(apart,lower),unary(boolean.Not,upper)),2,atoms);
  Theorem first=logic_from_truth(g,proof_template_instantiate(asymmetric,hi,lo));
  Theorem second=logic_from_truth(g,four_color_ordinal_literal_member(s,b,a));
  known=negate_value(logic_close(use(rule,bool_implications_conjoin(first,second))));
 }
 Theorem native=opened(lt,n->raw[a],n->raw[b]);
 Theorem ordinal=proof_congruence(sets.In,n->literal[a],chain(n->fixed[b],n->literal[b]));
 return chain(chain(native,ordinal),known);
}
static Theorem discharge_condition_round(DefinitionState *s,Symbol claim,Symbol named_choice){
 Symbol lt=four_color_structure_require(s,SC_LT),same=four_color_parts_require(s,PT_SAME);
 if(claim==boolean.True||claim==boolean.False)return logic_proposition(claim);
 ThmBody d=*get_thm(theory_node(claim).definition);
 if(d.f==boolean.Not||d.f==boolean.And||d.f==boolean.Or){
  Theorem a=discharge_condition_round(s,d.x,named_choice),b=d.x==d.y?a:discharge_condition_round(s,d.y,named_choice);
  return chain(proof_congruence(d.f,a,b),proof_symm(ite_round_boolean(d.f,d.x,d.y)));
 }
 if(d.f==lt||d.f==same)return round_discharge_definition(opened(d.f,d.x,d.y));
 if(d.f==named_choice){
  Theorem meaning=opened(d.f,d.x,d.y);
  return chain(chain(meaning,discharge_condition_round(s,get_thm(meaning)->f,named_choice)),
   ite_rewrite(proof_symm(meaning),proof_refl(boolean.True),proof_refl(boolean.False)));
 }
 return logic_proposition(claim);
}
static Theorem c4_round(const ConverseC4 *v,Symbol claim){
 return discharge_condition_round(v->ordinals.s,claim,v->ok);
}

static Theorem c4_selected(const ConverseC4 *v,Theorem equation,Theorem decision,bool yes,bool word){
 Symbol g=get_thm(decision)->x,b=context.Bvar0;
 ThmBody out=view(get_thm(equation)->y,equality_axioms.Eq);
 Symbol selected=out.y;
 if(word)selected=view(selected,v->cons).x;
 Theorem value=discharge_ite_case_with_round(proof_refl(selected),decision,yes,c4_round(v,get_thm(decision)->y));
 if(word)value=fol_object_congruence(value,term(v->cons,b,ctx_lift(Y)));
 return logic_eq_transitive(logic_weaken(g,equation),value);
}
static Theorem c4_native_case(const ConverseC4 *v,Symbol operation,Theorem decision,bool yes){
 Symbol r=v->placement.rule;
 Theorem equation=opened(operation,r,operation==v->c4?Y:r);
 return discharge_ite_case_with_round(equation,decision,yes,c4_round(v,get_thm(decision)->y));
}
static Theorem c4_case_split(Symbol g,Symbol test,Theorem yes,Theorem no){
 Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
 return logic_or_cases(cases,yes,fol_align_conclusion(no,get_thm(yes)->y));
}
static Symbol c4_head_condition(const ConverseC4 *v,Theorem selected){
 Symbol x=view(get_thm(selected)->y,equality_axioms.Eq).y;
 return view(view(x,v->cons).x,conditional.Ite).x;
}
static Symbol c4_hat_condition(Theorem selected){
 return view(view(get_thm(selected)->y,equality_axioms.Eq).y,conditional.Ite).x;
}

static Theorem discharge_activate_field(const DischargeSectorProof *v,Theorem field,Theorem tag_eq,unsigned tag,unsigned cell){
 const DischargeOrdinals *n=v->ordinals;Symbol g=get_thm(tag_eq)->x,b=context.Bvar0,lt=four_color_structure_require(n->s,SC_LT);
 field=logic_weaken(g,field);
 Symbol condition=view(get_thm(field)->y,boolean.Impl).x,threshold=n->raw[cell-1];
 Theorem native=discharge_literal_lt(n,tag,cell-1,v->irreflexive,v->asymmetric);
 Theorem positive=proof_diagonal_congruence(boolean.Not,native);
 positive=chain(positive,bool_evaluate(get_thm(positive)->f));
 Theorem known=logic_eq_transitive(fol_object_congruence(tag_eq,unary(boolean.Not,term(lt,b,ctx_lift(threshold)))),under(g,positive));
 known=fol_align_conclusion(known,eq_value(condition,boolean.True));
 Theorem active=fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(known),NULL);
 return fol_apply_bounded(field,active,NULL);
}
static Theorem c4_activate_source(const ConverseC4 *v,Theorem tag_eq,unsigned tag,unsigned cell){
 DischargeSectorProof p={.ordinals=&v->ordinals,.irreflexive=v->irreflexive,.asymmetric=v->asymmetric};
 return discharge_activate_field(&p,v->source_field[1][cell],tag_eq,tag,cell);
}

static Theorem discharge_degree_from_interval(const DischargeSectorProof *v,Theorem fit,unsigned size){
 const DischargeOrdinals *n=v->ordinals;DefinitionState *s=n->s;
 Symbol g=get_thm(fit)->x,b=context.Bvar0,arity=four_color_quiz_match_require(s,QM_ARITY);
 Symbol has=four_color_parts_require(s,PT_CONTAINS),card=require_nat_cardinality(s),lt=four_color_structure_require(s,SC_LT);
 ThmBody h=view(get_thm(fit)->y,has);
 Symbol range=term(boolean.Pair,n->raw[size],n->raw[size+1]),value=h.y;
 fit=fol_align_conclusion(fit,term(has,range,value));
 Symbol face=view(value,card).x;
 Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 Theorem definition=opened(arity,range,range);
 Symbol cond=view(get_thm(definition)->f,conditional.Ite).x;
 Theorem point=fol_align_conclusion(under(g,proof_refl(n->raw[size+1])),cond);
 Theorem selected=discharge_ite_case(definition,point,true);
 Theorem positive_lt=discharge_literal_lt(n,0,size,v->irreflexive,v->asymmetric);
 Theorem body=fol_object_congruence(selected,term(lt,boolean.False,b));
 Theorem positive=fol_rewrite_reverse(logic_from_truth(g,proof_refl(boolean.True)),positive_lt);
 positive=fol_eq_rewrite_bounded(positive,logic_eq_symmetry(body),NULL);
 Theorem degree=use(four_color_finitary_fact(s,"map-degree-quiz-exact-arity",range,value),
   bool_implications_conjoin(natural,bool_implications_conjoin(positive,fit)));
 degree=logic_eq_transitive(degree,selected);
 return logic_eq_transitive(degree,under(g,n->literal[size]));
}
static Theorem c4_degree_from_interval(const ConverseC4 *v,Theorem fit,unsigned size){
 DischargeSectorProof p={.ordinals=&v->ordinals,.irreflexive=v->irreflexive,.asymmetric=v->asymmetric};
 return discharge_degree_from_interval(&p,fit,size);
}
static Theorem discharge_refit_spoke(const DischargeOrdinals *n,Theorem fits,Theorem same,unsigned size){
 DefinitionState *s=n->s;Symbol g=get_thm(same)->x;
 Theorem fit=logic_weaken(g,fits);
 ThmBody old=view(get_thm(fit)->y,four_color_parts_require(s,PT_CONTAINS));
 Symbol exact=term(boolean.Pair,n->raw[size],n->raw[size+1]),data=term(boolean.Pair,old.x,exact);
 Theorem equal=use(four_color_finitary_fact(s,"part-fit-same-range",data,old.y),same);
 return fol_eq_rewrite_bounded(fit,equal,NULL);
}
static Theorem c4_exact_spoke(const ConverseC4 *v,Theorem same,unsigned size){
 return discharge_refit_spoke(&v->ordinals,v->source_field[1][0],same,size);
}
static Theorem c4_wrap_hat(const ConverseC4 *v,Theorem source,Theorem degree,unsigned size){
 const ConverseC5 *m=&v->placement;DefinitionState *s=v->ordinals.s;Symbol g=get_thm(source)->x,b=context.Bvar0;
 const char *laws[]={"map-discharge-c4-wrap-5","map-discharge-c4-wrap-6","map-discharge-c4-wrap-7"};
 Theorem wrap=use(four_color_finitary_fact(s,laws[size-5],m->map,m->start),
   bool_implications_conjoin(logic_weaken(g,v->eligible),degree));
 Theorem arity=fol_object_congruence(logic_eq_symmetry(wrap),unary(m->card,b));
 Symbol range=view(get_thm(source)->y,m->has).x;
 return discharge_transport(source,arity,term(m->has,ctx_lift(range),b));
}

static Theorem c4_target_degree(const ConverseC4 *v,Theorem source,unsigned column){
 const ConverseC5 *m=&v->placement;Symbol g=get_thm(source)->x,b=context.Bvar0;
 Symbol range=view(get_thm(source)->y,m->has).x;
 return discharge_transport(source,logic_eq_symmetry(logic_weaken(g,v->degree_eq[column])),term(m->has,ctx_lift(range),b));
}

static Theorem discharge_fit_head(const DischargeSectorProof *v,Symbol point,Symbol sector,unsigned tag,Symbol g,const Theorem values[5]){
 const DischargeOrdinals *n=v->ordinals;DefinitionState *s=n->s;
 Symbol read=four_color_structure_require(s,SC_AT),has=four_color_parts_require(s,PT_CONTAINS),
  lt=four_color_structure_require(s,SC_LT),constraints=require_discharge_sector_constraints(s);
 ThmBody pair=view(sector,boolean.Pair);
 Theorem fields=fol_equal(unary(boolean.P1,sector),pair.y);
 Theorem head_tag=fol_equal(unary(boolean.P0,sector),n->raw[tag]);
 Theorem tag_value=chain(proof_diagonal_congruence(n->normal,head_tag),n->fixed[tag]);
 Theorem named=opened(constraints,point,sector);
 Symbol pending=get_thm(named)->f;
 Theorem evidence[5];
 for(unsigned i=0;i<5;++i){
  Symbol here=pending;
  if(i<4){ThmBody row=view(pending,boolean.And);here=row.x;pending=row.y;}
  Symbol condition=0,wants=here,h=g;
  if(i>=2){
   ThmBody guard=view(here,boolean.Impl);condition=guard.x;wants=guard.y;h=both(g,condition);
  }
  Theorem fit;
  if(i<tag+2){
   Theorem selected=proof_congruence(read,fields,proof_refl(n->raw[i]));
   selected=chain(selected,discharge_cons_coordinate(n,pair.y,i,v->head_read,v->tail_read));
   Symbol degree=view(wants,has).y;
   Theorem name=proof_congruence(has,selected,proof_refl(degree));
   fit=fol_rewrite_reverse(fol_align_conclusion(logic_weaken(h,values[i]),get_thm(name)->f),name);
  }else{
   ThmBody lesser=view(view(condition,boolean.Not).x,lt);
   Theorem no=proof_congruence(lt,tag_value,proof_refl(lesser.y));
   no=chain(no,discharge_literal_lt(n,tag,i-1,v->irreflexive,v->asymmetric));
   no=chain(proof_diagonal_congruence(boolean.Not,no),bool_evaluate(unary(boolean.Not,boolean.True)));
   Theorem impossible=fol_rewrite(logic_and_right(logic_assume(h)),no);
   Symbol explode=term(boolean.Impl,boolean.False,wants);
   fit=use(boolean_tautology(explode,1,&wants),impossible);
  }
  fit=fol_align_conclusion(fit,wants);
  evidence[i]=i<2?fit:logic_curry(fit);
 }
 Theorem all=evidence[4];
 for(unsigned i=4;i-->0;)all=bool_implications_conjoin(evidence[i],all);
 all=fol_rewrite_reverse(all,named);
 return use(four_color_finitary_fact(s,"discharge-sector-fit-active",point,sector),all);
}
static Theorem c4_finish_case(const ConverseC4 *v,Theorem word,Theorem hat,Theorem hat_fits,
                              unsigned tag,const Theorem rows[5]){
 const ConverseC5 *m=&v->placement;DefinitionState *s=v->ordinals.s;
 Symbol g=get_thm(word)->x,b=context.Bvar0,raw=view(get_thm(word)->y,equality_axioms.Eq).y;
 Symbol h=both(g,v->tail_fit),next_grade=c5_degree(m,m->hat[0]);
 Theorem actual_hat=discharge_transport(hat_fits,logic_eq_symmetry(hat),term(m->has,b,ctx_lift(next_grade)));
 Theorem fits;
 if(raw==boolean.False)fits=logic_from_truth(h,four_color_finitary_fact(s,"discharge-box-fit-empty",v->point,Y));
 else{
  ThmBody c=view(raw,v->cons);
  DischargeSectorProof reader={&v->ordinals,v->head_read,v->tail_read,v->irreflexive,v->asymmetric};
  Theorem sector=discharge_fit_head(&reader,v->point,c.x,tag,g,rows);
  Theorem suffix=logic_and_right(logic_assume(h));
  Theorem part=bool_implications_conjoin(logic_weaken(h,sector),suffix);
  fits=use(four_color_finitary_fact(s,"discharge-box-fit-cons",term(boolean.Pair,c.x,c.y),v->point),part);
 }
 Theorem actual=discharge_transport(fits,logic_eq_symmetry(logic_weaken(h,word)),term(m->raw_fit,b,ctx_lift(v->point)));
 return bool_implications_conjoin(actual_hat,logic_curry(actual));
}

static Theorem discharge_tag_different(const DischargeOrdinals *n,Theorem tag,unsigned a,unsigned b){
 Symbol g=get_thm(tag)->x,i=context.Bvar0;
 Theorem numeric=proof_congruence(equality_axioms.Eq,n->literal[a],n->literal[b]);
 numeric=chain(numeric,four_color_ordinal_literal_equal(n->s,a,b));
 Theorem test=fol_object_congruence(tag,eq_value(i,ctx_lift(n->raw[b])));
 test=logic_eq_transitive(test,under(g,numeric));
 Theorem complement=fol_object_congruence(test,unary(boolean.Not,i));
 return fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(complement),NULL);
}
static Theorem discharge_spoke_seven(const DischargeOrdinals *n,Theorem tags,Theorem zero,Theorem no_free,Theorem not5,Theorem not6){
 Symbol g=get_thm(not6)->x;tags=logic_weaken(g,tags);
 ThmBody opts=view(get_thm(tags)->y,boolean.Or),first=view(opts.x,boolean.And),last=view(opts.y,boolean.Or);
 Theorem t0=logic_weaken(g,zero),none1=discharge_tag_different(n,t0,0,1),none2=discharge_tag_different(n,t0,0,2);
 none1=fol_align_conclusion(none1,unary(boolean.Not,last.x));none2=fol_align_conclusion(none2,unary(boolean.Not,last.y));
 Symbol other=both(get_thm(none1)->y,get_thm(none2)->y);
 Symbol args[]={first.x,first.y,last.x,last.y};
 Theorem select=boolean_tautology(term(boolean.Impl,both(opts.out,other),first.y),4,args);
 Theorem plain=use(select,bool_implications_conjoin(tags,bool_implications_conjoin(none1,none2)));
 ThmBody choose=view(first.y,boolean.Or),numbers=view(choose.y,boolean.Or),high=view(numbers.y,boolean.Or);
 Theorem deny_free=fol_align_conclusion(logic_weaken(g,no_free),unary(boolean.Not,choose.x));
 Theorem deny5=fol_align_conclusion(logic_weaken(g,not5),unary(boolean.Not,numbers.x));
 Theorem deny6=fol_align_conclusion(not6,unary(boolean.Not,high.x));
 Theorem denies=bool_implications_conjoin(deny_free,bool_implications_conjoin(deny5,deny6));
 Symbol atoms[]={choose.x,numbers.x,high.x,high.y};
 Theorem rule=boolean_tautology(term(boolean.Impl,both(choose.out,get_thm(denies)->y),high.y),4,atoms);
 return use(rule,bool_implications_conjoin(plain,denies));
}
static Theorem c4_typed_case(const ConverseC4 *v,Theorem word,Theorem hat,Theorem tagged,unsigned tag){
 const DischargeOrdinals *n=&v->ordinals;Symbol g=get_thm(tagged)->x;
 Theorem valid=logic_weaken(g,v->valid_sector);
 Theorem same=discharge_tag_spoke(n,v->source[1],valid,tagged,tag);
 Theorem exact=c4_exact_spoke(v,same,5+tag);
 Theorem size=c4_degree_from_interval(v,exact,5+tag);
 Theorem source=c4_activate_source(v,tagged,tag,tag+1);
 Theorem hat_fit=c4_wrap_hat(v,source,size,5+tag);
 Theorem fitted[5]={c4_target_degree(v,exact,0),v->target_field[1],v->target_field[2],0,0};
 if(tag==2)fitted[3]=c4_target_degree(v,c4_activate_source(v,tagged,2,2),3);
 return c4_finish_case(v,word,hat,hat_fit,tag,fitted);
}
static Theorem c4_free_hat_case(const ConverseC4 *v,Theorem word,Theorem hat,Theorem same){
 const ConverseC5 *m=&v->placement;DefinitionState *s=v->ordinals.s;
 Symbol g=get_thm(same)->x,degree=c5_degree(m,m->hat[0]);
 Symbol predicate=c4_hat_condition(hat),negative=unary(boolean.Not,predicate);
 Symbol a=both(g,predicate),z=both(g,negative);
 Theorem do_hat=logic_and_right(logic_assume(a)),skip_hat=logic_and_right(logic_assume(z));
 Theorem selected=c4_selected(v,hat,do_hat,true,false),plain=c4_selected(v,hat,skip_hat,false,false);
 Symbol original=view(get_thm(selected)->y,equality_axioms.Eq).y;
 Symbol data=term(boolean.Pair,original,m->free_range);
 Theorem fit=use(four_color_finitary_fact(s,"part-fit-same-range",data,degree),logic_weaken(a,same));
 fit=fol_eq_rewrite_bounded(logic_weaken(a,v->free_hat),logic_eq_symmetry(fit),NULL);
 fit=fol_align_conclusion(fit,term(m->has,original,degree));
 Theorem fields[5]={v->target_field[0],v->target_field[1],0,0,0};
 Theorem yes=c4_finish_case(v,logic_weaken(a,word),selected,fit,0,fields);
 Theorem no=c4_finish_case(v,logic_weaken(z,word),plain,logic_weaken(z,v->free_hat),0,fields);
 return c4_case_split(g,predicate,yes,no);
}
static Theorem c4_plain_case(const ConverseC4 *v,Theorem word,Theorem hat,Theorem tags,Theorem zero){
 Symbol g=get_thm(word)->x,free=c4_head_condition(v,word),yes_free=both(g,free),no_free=both(g,unary(boolean.Not,free));
 Theorem unbounded=logic_and_right(logic_assume(yes_free)),finite=logic_and_right(logic_assume(no_free));
 Theorem simple=c4_selected(v,word,unbounded,true,true);
 Theorem plain=c4_free_hat_case(v,simple,logic_weaken(yes_free,hat),unbounded);
 Theorem tests=c4_selected(v,word,finite,false,true);
 Symbol p5=c4_head_condition(v,tests),h5=both(no_free,p5),rest=both(no_free,unary(boolean.Not,p5));
 Theorem same5=logic_and_right(logic_assume(h5)),not5=logic_and_right(logic_assume(rest));
 Theorem head5=c4_selected(v,tests,same5,true,true),hat5=c4_selected(v,hat,same5,true,false);
 Theorem exact5=c4_exact_spoke(v,same5,5);
 Theorem value5=c4_target_degree(v,exact5,0),degree5=c4_degree_from_interval(v,exact5,5);
 Theorem near5=c4_wrap_hat(v,logic_weaken(h5,v->source_field[1][1]),degree5,5);
 Theorem fields5[5]={value5,v->target_field[1],0,0,0};
 Theorem leaf5=c4_finish_case(v,head5,hat5,near5,0,fields5);

 Theorem tail=c4_selected(v,tests,not5,false,true),use_free=c4_selected(v,hat,not5,false,false);
 Symbol p6=c4_head_condition(v,tail),h6=both(rest,p6),h7=both(rest,unary(boolean.Not,p6));
 Theorem same6=logic_and_right(logic_assume(h6)),not6=logic_and_right(logic_assume(h7));
 Theorem head6=c4_selected(v,tail,same6,true,true),head7=c4_selected(v,tail,not6,false,true);
 Theorem exact6=c4_target_degree(v,c4_exact_spoke(v,same6,6),0);
 Theorem same7=discharge_spoke_seven(&v->ordinals,tags,zero,finite,not5,not6);
 Theorem exact7=c4_target_degree(v,c4_exact_spoke(v,same7,7),0);
 Theorem fields6[5]={exact6,v->target_field[1],v->target_field[2],0,0};
 Theorem fields7[5]={exact7,v->target_field[1],v->target_field[2],v->free_fan,0};
 Theorem leaf6=c4_finish_case(v,head6,logic_weaken(h6,use_free),logic_weaken(h6,v->free_hat),1,fields6);
 Theorem leaf7=c4_finish_case(v,head7,logic_weaken(h7,use_free),logic_weaken(h7,v->free_hat),2,fields7);
 Theorem not_five=c4_case_split(rest,p6,leaf6,leaf7);
 Theorem bounded=c4_case_split(no_free,p5,leaf5,not_five);
 return c4_case_split(g,free,plain,bounded);
}
static Theorem c4_present_case(const ConverseC4 *v,Theorem word,Theorem hat,Theorem tags){
 Symbol g=get_thm(word)->x,tag0=c4_head_condition(v,word),good=both(g,tag0),other=both(g,unary(boolean.Not,tag0));
 Theorem yes=logic_and_right(logic_assume(good)),no=logic_and_right(logic_assume(other));
 Theorem plain=c4_plain_case(v,c4_selected(v,word,yes,true,true),c4_selected(v,hat,yes,true,false),tags,yes);
 Theorem more=c4_selected(v,word,no,false,true),hats=c4_selected(v,hat,no,false,false);
 Symbol tag1=c4_head_condition(v,more),one=both(other,tag1),two=both(other,unary(boolean.Not,tag1));
 Theorem is1=logic_and_right(logic_assume(one)),not1=logic_and_right(logic_assume(two));
 Theorem first=c4_typed_case(v,c4_selected(v,more,is1,true,true),c4_selected(v,hats,is1,true,false),is1,1);
 ThmBody all=view(get_thm(tags)->y,boolean.Or),plain_test=view(all.x,boolean.And),tail=view(all.y,boolean.Or);
 Symbol reject=both(unary(boolean.Not,plain_test.x),unary(boolean.Not,tail.x));
 Theorem no0=fol_align_conclusion(logic_weaken(two,no),unary(boolean.Not,plain_test.x));
 not1=fol_align_conclusion(not1,unary(boolean.Not,tail.x));
 Symbol atoms[]={plain_test.x,plain_test.y,tail.x,tail.y};
 Theorem rule=boolean_tautology(term(boolean.Impl,both(all.out,reject),tail.y),4,atoms);
 Theorem is2=use(rule,bool_implications_conjoin(logic_weaken(two,tags),bool_implications_conjoin(no0,not1)));
 Theorem last=c4_typed_case(v,c4_selected(v,more,not1,false,true),c4_selected(v,hats,not1,false,false),is2,2);
 return c4_case_split(g,tag0,plain,c4_case_split(other,tag1,first,last));
}

static void c4_free_fields(ConverseC4 *v,Theorem valid,Theorem minimal,Theorem live,Theorem segment){
 ConverseC5 *m=&v->placement;const DischargeOrdinals *n=&v->ordinals;DefinitionState *s=n->s;
 Symbol g=get_thm(live)->x,D=unary(require_map_darts(s),m->map),closed=require_map_closed(s),cl=require_closed_under(s);
 Theorem closure=logic_from_truth(g,four_color_finitary_fact(s,"map-closed-carrier",m->map,Y));
 closure=fol_rewrite(closure,opened(closed,m->map,D));
 Theorem e=fol_rewrite(logic_and_left(closure),opened(cl,D,m->E));
 Theorem f=fol_rewrite(logic_and_right(logic_and_right(closure)),opened(cl,D,m->F));
 Symbol a=c5_apply(m->F,m,m->start),a2=c5_apply(m->F,m,a),x4=unary(boolean.P1,v->point);
 Theorem h=c5_live_step(f,live,m->start);
 h=c5_live_step(f,h,a);
 h=c5_live_step(e,h,a2);
 h=c5_live_step(f,h,m->eff);
 Theorem step=c5_live_step(f,h,x4);
 step=c5_live_step(e,step,m->anchor[0]);
 step=c5_live_step(f,step,m->spoke[0]);
 step=c5_live_step(f,step,c5_apply(m->F,m,m->spoke[0]));
 step=c5_live_step(e,step,c5_apply(m->F,m,c5_apply(m->F,m,m->spoke[0])));
 Theorem enough=use(four_color_finitary_fact(s,"map-spoke-face-arity",m->map,m->hat[0]),
   bool_implications_conjoin(valid,bool_implications_conjoin(minimal,step)));
 Symbol face=term(m->orbit,m->map,m->hat[0]);
 Theorem typed=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 v->free_hat=discharge_free_fit(n,m->has,c5_degree(m,m->hat[0]),typed,enough,segment,v->irreflexive);

 Symbol coast=c5_apply(m->E,m,x4);
 step=c5_live_step(e,h,x4);
 for(unsigned j=0;j<4;++j){step=c5_live_step(f,step,coast);coast=c5_apply(m->F,m,coast);}
 step=c5_live_step(e,step,coast);coast=c5_apply(m->E,m,coast);
 enough=use(four_color_finitary_fact(s,"map-spoke-face-arity",m->map,coast),
   bool_implications_conjoin(valid,bool_implications_conjoin(minimal,step)));
 face=term(m->orbit,m->map,coast);
 typed=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y));
 v->free_fan=discharge_free_fit(n,m->has,c5_degree(m,coast),typed,enough,segment,v->irreflexive);
}

typedef struct {
 const ConverseC5 *map;
 Symbol data;
 Theorem live,fit,normal,length,first_five;
} DischargeSource;

static void discharge_source_fields(const DischargeSource *v,unsigned index,Symbol row,Theorem fields[5]){
 const ConverseC5 *m=v->map;const DischargeOrdinals *n=m->n;DefinitionState *s=n->s;
 Symbol g=get_thm(v->live)->x,b=context.Bvar0,j=n->raw[index];
 Symbol source_arity=view(get_thm(v->length)->y,equality_axioms.Eq).y;
 Theorem inside=ordinal_segment_member(n,index,5,source_arity,v->first_five);
 Theorem bound=discharge_transport(inside,logic_eq_symmetry(v->length),set_in(ctx_lift(j),b));
 Theorem input=bool_implications_conjoin(v->live,bool_implications_conjoin(v->fit,bool_implications_conjoin(v->normal,bound)));
 Theorem checks=use(four_color_finitary_fact(s,"discharge-map-sector-constraints",X,j),input);
 Theorem cycle_read=use(four_color_finitary_fact(s,"map-degree-prefix-anchor",j,v->data),bool_implications_conjoin(v->live,inside));
 Theorem power=finite_face_power(n,v->data,index,g);
 Theorem origin=logic_eq_transitive(logic_eq_symmetry(cycle_read),power);
 Symbol here=view(get_thm(power)->y,equality_axioms.Eq).y,cycle=require_map_face_cycle(s),list=require_to_list(s);
 Symbol term_origin=term(m->at,unary(list,term(cycle,m->map,m->start)),j);
 origin=fol_align_conclusion(origin,eq_value(term_origin,here));
 Symbol constraints=require_discharge_sector_constraints(s);
 Symbol body=term(constraints,term(boolean.Pair,ctx_lift(m->map),b),ctx_lift(row));
 checks=discharge_transport(checks,origin,body);
 checks=fol_rewrite(checks,opened(constraints,term(boolean.Pair,m->map,here),row));
 for(unsigned k=0;k<5;++k){
  fields[k]=k<4?logic_and_left(checks):checks;
  if(k<4)checks=logic_and_right(checks);
 }
}

static Theorem discharge_source_sector_valid(DefinitionState *s,Symbol rule,Symbol index,Theorem validity,Theorem bounded){
 Symbol checked=four_color_discharge_require(s,DR_SECTOR_VALID),read=four_color_structure_require(s,SC_AT),
  selector=four_color_discharge_require(s,DR_SECTOR_AT),b=context.Bvar0;
 Theorem local=use(four_color_finitary_fact(s,"discharge-valid-sector",rule,index),bool_implications_conjoin(validity,bounded));
 Theorem move=use(four_color_finitary_fact(s,"discharge-sector-in-range",rule,index),bounded);
 Symbol sector=term(read,rule,index);
 local=fol_rewrite(local,ite_round_definition(unary(checked,sector)));
 local=discharge_transport(local,logic_eq_symmetry(move),ite_round(unary(checked,b)));
 return fol_rewrite_reverse(local,ite_round_definition(unary(checked,term(selector,rule,index))));
}

static Theorem discharge_c4_fit(DefinitionState *s,Symbol target){
 const char *deps[]={"discharge-sector-fit-active","discharge-map-sector-constraints","discharge-fit-source-rule",
  "discharge-sector-in-range","discharge-valid-sector","map-spoke-face-arity","map-closed-carrier",
  "map-discharge-c4-faces","map-discharge-c4-wrap-5","map-discharge-c4-wrap-6","map-discharge-c4-wrap-7",
  "map-degree-prefix-anchor","map-degree-prefix-zero","map-degree-prefix-step","map-degree-quiz-exact-arity",
  "part-fit-same-range","discharge-box-fit-empty","discharge-box-fit-cons"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem segments=discharge_set_template(s,"transitive-successor-subset");
 ConverseC4 v={.ordinals={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),.succ=require_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")},
  .placement={.at=require_graph_apply(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),
   .has=four_color_parts_require(s,PT_CONTAINS),.read=four_color_structure_require(s,SC_AT),.raw_fit=require_map_discharge_raw_fit(s)},
  .c4=four_color_discharge_require(s,DR_C4),.c4_hat=four_color_discharge_require(s,DR_C4_H),
  .ok=four_color_discharge_require(s,DR_C4_OK),.same=four_color_parts_require(s,PT_SAME),
  .lt=four_color_structure_require(s,SC_LT),.cons=require_list_cons(s),.constraints=require_discharge_sector_constraints(s),
  .irreflexive=discharge_set_template(s,"membership-irreflexive"),.asymmetric=discharge_set_template(s,"membership-asymmetric")};
 DischargeOrdinals *n=&v.ordinals;ConverseC5 *m=&v.placement;m->n=n;
 Symbol face=require_map_face(s),edge=require_map_edge(s),get=four_color_discharge_require(s,DR_SECTOR_AT),
  len=require_list_length(s),norm=require_to_discharge_part(s),valid=require_is_finite_map(s),min=require_map_minimal_counterexample(s),
  checked=four_color_discharge_require(s,DR_SECTOR_VALID),arity=four_color_quiz_match_require(s,QM_ARITY);
 v.head_read=four_color_structural_law(s,"at-head",term(m->read,term(v.cons,X,Y),boolean.False),X);
 v.tail_read=four_color_structural_law(s,"at-tail",term(m->read,term(v.cons,boolean.P0,boolean.P1),unary(n->next,Y)),
  term(m->read,boolean.P1,unary(n->normal,Y)));
 FolOperator ops[]={{m->at,0,2},{m->orbit,0,2},{m->card,0,1},{m->has,0,2},{m->read,0,2},{m->raw_fit,0,2},
  {v.c4,0,2},{v.c4_hat,0,1},{v.ok,0,1},{v.same,0,2},{v.lt,0,2},{v.cons,0,2},{v.constraints,0,2},
  {face,0,1},{edge,0,1},{get,0,2},{len,0,1},{norm,0,1},{valid,0,1},{min,0,1},{checked,0,1},{arity,0,1},
  {n->native,0,2},{n->integer,0,2},{n->normal,0,1},{n->next,0,1},{n->natural,0,1},{n->succ,0,1},
  {require_map_darts(s),0,1},{require_ordinal(s),0,1},{require_map_degree_prefix(s),0,2},{require_map_face_cycle(s),0,2},
  {require_to_list(s),0,1},{require_discharge_map_exact_fit(s),0,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 discharge_ordinals(n,8);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,data=unary(boolean.P1,X);
 m->rule=unary(boolean.P0,X);m->map=unary(boolean.P0,data);m->start=unary(boolean.P1,data);
 m->F=unary(face,m->map);m->E=unary(edge,m->map);c5_anchors(m);
 m->free_range=term(boolean.Pair,n->raw[5],boolean.False);
 Symbol q4=c5_apply(m->F,m,m->eff);
 v.point=term(boolean.Pair,m->map,q4);
 v.tail_fit=term(m->raw_fit,Y,term(boolean.Pair,m->map,m->anchor[0]));
 for(unsigned i=0;i<2;++i)v.source[i]=term(get,m->rule,n->raw[i]);
 Theorem input=logic_assume(g),rest=logic_and_right(input),point=logic_and_right(rest);
 Theorem finite=logic_and_left(input),minimal=logic_and_left(rest),live=logic_and_left(point),fit=logic_and_right(point);
 v.eligible=bool_implications_conjoin(finite,bool_implications_conjoin(minimal,live));
 Theorem five=use(four_color_finitary_fact(s,deps[5],m->map,m->start),v.eligible);
 Theorem source=use(four_color_finitary_fact(s,deps[2],m->rule,data),bool_implications_conjoin(fit,five));
 Theorem length=logic_and_left(source),rules=logic_and_right(source),normality=logic_and_left(rules),validity=logic_and_right(rules);
 Symbol source_face=term(m->orbit,m->map,m->start),source_degree=unary(m->card,source_face);
 Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",source_face,Y));
 Theorem from=ordinal_segment(n,4,source_degree,natural,five,segments);
 DischargeSource rule_source={m,data,live,fit,normality,length,from};
 for(unsigned i=0;i<2;++i)discharge_source_fields(&rule_source,i,v.source[i],v.source_field[i]);
 Theorem one=ordinal_segment_member(n,1,5,source_degree,from);
 Theorem bounded=discharge_transport(one,logic_eq_symmetry(length),set_in(ctx_lift(n->raw[1]),b));
 v.valid_sector=discharge_source_sector_valid(s,m->rule,n->raw[1],validity,bounded);
 Theorem geometry=use(four_color_finitary_fact(s,deps[7],m->map,m->start),v.eligible);
 for(unsigned i=0;i<5;++i){
  Theorem statement=i<4?logic_and_left(geometry):geometry;
  v.degree_eq[i]=fol_object_congruence(statement,unary(m->card,b));
  if(i<4)geometry=logic_and_right(geometry);
 }
 v.target_field[0]=c4_target_degree(&v,v.source_field[1][0],0);
 v.target_field[1]=c4_target_degree(&v,v.source_field[0][0],1);
 v.target_field[2]=c4_target_degree(&v,v.source_field[1][1],2);
 c4_free_fields(&v,finite,minimal,live,segments);

 Symbol test=unary(v.ok,m->rule),yes=both(g,test),no=both(g,unary(boolean.Not,test));
 Theorem good=logic_and_right(logic_assume(yes)),bad=logic_and_right(logic_assume(no));
 Theorem tag_test=fol_rewrite(good,opened(v.ok,m->rule,m->rule));
 tag_test=logic_and_right(logic_and_right(tag_test));
 Theorem word_yes=c4_native_case(&v,v.c4,good,true),hat_yes=c4_native_case(&v,v.c4_hat,good,true);
 Theorem word_no=c4_native_case(&v,v.c4,bad,false),hat_no=c4_native_case(&v,v.c4_hat,bad,false);
 Theorem missing=c4_finish_case(&v,word_no,hat_no,logic_weaken(no,v.free_hat),0,NULL);
 Theorem actual=c4_present_case(&v,word_yes,hat_yes,tag_test);
 Theorem result=fol_align_conclusion(c4_case_split(g,test,actual,missing),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
