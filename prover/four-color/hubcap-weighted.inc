/* Each entry contributes its weight at its one or two sites. Interchanging
 * the row and site sums turns exact double coverage into twice the total. */
typedef struct {
 const HubcapScore *c;
 DefinitionState *s;
 ScoreArithmetic a;
 DischargeOrdinals d;
 Symbol h,rows,count,n,scores,sum,weight,magnitude[2],weight_sum,budget[2];
 Symbol entry_row,entry_all,cover_row,cover_all;
 Theorem entries,cover,premises,natural,natural_count;
 Theorem mul_closed,mul_comm,mul_add,mul_zero,int_normal,int_nat,normal_closed;
} WeightedHubcap;
typedef struct {Symbol sites,size,weight,site[2],limit[2];} WeightedEntry;

static WeightedEntry weighted_entry(const WeightedHubcap *v,Symbol i){
 const HubcapScore *c=v->c;const DischargeOrdinals *d=&v->d;
 Symbol row=term(c->read,v->rows,i),sites=score_p0(row),tail=score_p1(row),signs=score_p1(tail);
 WeightedEntry entry={.sites=sites,.size=unary(c->len,sites),.weight=unary(c->normal,score_p0(tail)),
  .site={term(c->read,sites,d->raw[0]),term(c->read,sites,d->raw[1])},
  .limit={unary(c->normal,score_p0(signs)),unary(c->normal,score_p1(signs))}};
 return entry;
}
static Symbol weighted_count(const WeightedHubcap *v,Symbol row,Symbol site){
 return unary(v->c->normal,term(v->weight,row,score_pair(site,v->rows)));
}
static Symbol weighted_score(const WeightedHubcap *v,Symbol site){
 return unary(v->c->integer,term(v->c->read,v->scores,site));
}
static Symbol weighted_matrix(const WeightedHubcap *v){
 const HubcapScore *c=v->c;Symbol b=context.Bvar0,lrow=ctx_lift(v->rows),lscore=ctx_lift(v->scores);
 Symbol row=score_p0(b),site=score_p1(b);
 Symbol amount=unary(c->normal,term(v->weight,row,score_pair(site,lrow)));
 Symbol score=unary(c->integer,term(c->read,lscore,site));
 return term(c->mul,amount,score);
}
static Symbol weighted_function_lift(Symbol value){return ctx_comp(value,ctx_keep(context.Tail));}
static Symbol weighted_sum(const WeightedHubcap *v,Symbol n,Symbol body){return term(v->sum,n,body);}
static Symbol weighted_line(Symbol matrix,Symbol point,bool transpose){
 Symbol b=context.Bvar0,i=ctx_lift(point);
 return ctx_let(score_pair(transpose?b:i,transpose?i:b),weighted_function_lift(matrix));
}
static Symbol weighted_family(const WeightedHubcap *v,Symbol n,Symbol matrix,bool transpose){
 Symbol b=context.Bvar0,i=ctx_bvar(1);
 return weighted_sum(v,ctx_lift(n),
  ctx_let(score_pair(transpose?b:i,transpose?i:b),weighted_function_lift(weighted_function_lift(matrix))));
}
static Theorem weighted_eq_chain(Theorem a,Theorem b){
 ThmBody old=view(get_thm(a)->y,equality_axioms.Eq),next=view(get_thm(b)->y,equality_axioms.Eq);
 if(old.y!=next.x)b=fol_align_conclusion(b,eq_value(old.y,next.y));
 return logic_eq_transitive(a,b);
}
static Theorem weighted_exact_item(Symbol i,Symbol body,Symbol expression,Symbol g){
 Theorem value=fol_value(i,body);
 return under(g,chain(value,fol_equal(get_thm(value)->f,expression)));
}
typedef Theorem (*DischargeSumRow)(Symbol index,Theorem member,void *data);
static Theorem discharge_sum_from_rows(const ScoreArithmetic *a,Symbol n,Symbol f,Symbol other,
                                      Theorem natural,bool monotone,DischargeSumRow proof,void *data){
 DefinitionState *s=a->s;Symbol g=get_thm(natural)->x,b=context.Bvar0;
 const char *lemma=monotone?"integer-finite-sum-monotone":"integer-finite-sum-congruence";
 Theorem law=discharge_template_at(arithmetic_template(s,lemma),n,score_pair(f,other));
 ThmBody goal=view(get_thm(law)->f,boolean.Impl);
 Symbol all=monotone?view(goal.x,boolean.And).y:goal.x;
 Symbol i=fol_witness(all,false);
 ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,row.x);
 Theorem member=logic_and_right(logic_assume(h));
 Theorem normal=use(discharge_template_at(a->identity,n,Y),logic_weaken(h,natural));
 member=discharge_move(member,normal,set_in(ctx_lift(i),b));
 Theorem item=proof(i,member,data);
 item=fol_align_conclusion(item,row.y);
 Theorem all_rows=fol_all_intro(all,logic_curry(item));
 return use(law,monotone?bool_implications_conjoin(natural,all_rows):all_rows);
}

static Theorem weighted_entry_check(const WeightedHubcap *v,Symbol i,Theorem member){
 Theorem meaning=opened(v->entry_row,i,v->h);
 return fol_rewrite(hubcap_at_row(v->entries,i,member,meaning),meaning);
}
static Theorem weighted_site_bound(const WeightedHubcap *v,const WeightedEntry *row,Theorem checked,unsigned j,Theorem length){
 Symbol g=get_thm(checked)->x,b=context.Bvar0;
 Theorem tests=logic_and_right(logic_and_right(checked)),site;
 if(!j)site=logic_and_left(tests);
 else{
  site=logic_and_right(tests);
  Theorem select=discharge_ite_case(proof_refl(get_thm(site)->y),length,true);
  site=fol_eq_rewrite_bounded(site,select,NULL);
 }
 site=fol_rewrite(site,opened(v->a.lt,row->site[j],v->n));
 Theorem normal=use(discharge_template_at(v->a.identity,v->n,Y),logic_weaken(g,v->natural));
 return fol_align_conclusion(discharge_move(site,normal,set_in(ctx_lift(row->site[j]),b)),set_in(row->site[j],v->n));
}

static Theorem weighted_mul_one(const WeightedHubcap *v,Symbol g,Symbol value,bool first){
 DefinitionState *s=v->s;Symbol mul=v->c->mul;
 Theorem one=proof_symm(arithmetic_successor_zero(s)),hold=proof_refl(value);
 Theorem convert=first?proof_congruence(mul,one,hold):proof_congruence(mul,hold,one);
 Theorem law=discharge_template_at(arithmetic_template(s,first?"int-mul-one-left":"int-mul-one"),value,Y);
 return weighted_eq_chain(under(g,convert),logic_from_truth(g,law));
}

static Theorem weighted_magnitude_value(const WeightedHubcap *v,Symbol i,const WeightedEntry *row,bool negative,Theorem checked){
 const HubcapScore *c=v->c;DefinitionState *s=v->s;Symbol g=get_thm(checked)->x,b=context.Bvar0,limit=row->limit[negative];
 Symbol one=v->d.raw[1],two=v->d.raw[2],w=row->weight,magnitude=v->magnitude[negative];
 Theorem choose=opened(magnitude,i,v->h);ThmBody select=view(get_thm(choose)->f,conditional.Ite);
 Symbol gate=select.x,product=term(c->mul,limit,w);
 Theorem typed=logic_and_left(logic_and_right(checked));
 Theorem number=logic_from_truth(g,discharge_template_at(v->normal_closed,view(limit,c->normal).x,Y));
 Theorem integer=use(discharge_template_at(v->int_nat,limit,Y),number);
 Theorem fixed=use(discharge_template_at(v->int_normal,limit,Y),integer);
 Theorem cases[2];
 for(unsigned branch=0;branch<2;++branch){
  bool first=branch==0;
  Symbol width=first?one:two,condition=eq_value(w,width),h=both(g,condition);
  Theorem proof=logic_and_right(logic_assume(h)),answer=proof;
  if(!first){
   Theorem different=proof_congruence(equality_axioms.Eq,v->d.literal[2],v->d.literal[1]);
   different=chain(different,four_color_ordinal_literal_equal(s,2,1));
   Theorem into=fol_object_congruence(proof,eq_value(b,ctx_lift(one)));
   into=weighted_eq_chain(into,under(h,different));
   Theorem no=logic_from_truth(h,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
   answer=discharge_move(no,logic_eq_symmetry(into),unary(boolean.Not,b));
  }
  answer=fol_align_conclusion(answer,first?gate:unary(boolean.Not,gate));
  Theorem open=discharge_ite_case(choose,answer,first);
  Theorem typed_value=logic_weaken(h,number);
  if(!first){
   Theorem sum=score_arithmetic_sum(&v->a,limit,limit,typed_value,typed_value);
   open=weighted_eq_chain(open,sum);
   typed_value=score_sum_natural(&v->a,limit,limit,typed_value,typed_value);
  }
  Symbol output=view(get_thm(open)->y,equality_axioms.Eq).y;
  Theorem cast=use(discharge_template_at(v->a.identity,output,Y),typed_value);
  Theorem normalized=weighted_eq_chain(fol_object_congruence(open,unary(c->normal,b)),cast);
  Theorem quantity=fol_object_congruence(proof,term(c->mul,ctx_lift(limit),b));
  if(first){
   Theorem base=under(h,proof_congruence(c->mul,proof_refl(limit),v->d.literal[1]));
   quantity=weighted_eq_chain(quantity,base);
   quantity=weighted_eq_chain(quantity,weighted_mul_one(v,h,limit,false));
   quantity=weighted_eq_chain(quantity,logic_weaken(h,fixed));
  }else{
   Theorem two_value=chain(proof_symm(arithmetic_successor_one(s)),exact_value(logic_close(
    arithmetic_natural_successor_add(s,logic_from_truth(boolean.True,four_color_ordinal_literal_natural(s,1))))));
   Theorem canonical=chain(v->d.literal[2],two_value);
   Theorem commuted=logic_from_truth(h,discharge_template_at(v->mul_comm,limit,two));
   quantity=weighted_eq_chain(quantity,commuted);
   quantity=weighted_eq_chain(quantity,under(h,proof_congruence(c->mul,canonical,proof_refl(limit))));
   Theorem twice=logic_from_truth(h,discharge_template_at(v->mul_add,score_pair(boolean.True,boolean.True),limit));
   quantity=weighted_eq_chain(quantity,twice);
   Theorem one_left=weighted_mul_one(v,h,limit,true);
   Theorem addend=weighted_eq_chain(one_left,logic_weaken(h,fixed));
   Theorem x=fol_object_congruence(addend,term(c->add,b,ctx_lift(term(c->mul,boolean.True,limit))));
   Theorem y=fol_object_congruence(addend,term(c->add,ctx_lift(limit),b));
   quantity=weighted_eq_chain(quantity,weighted_eq_chain(x,y));
  }
  cases[branch]=fol_align_conclusion(weighted_eq_chain(normalized,logic_eq_symmetry(quantity)),
   eq_value(unary(c->normal,term(magnitude,i,v->h)),product));
 }
 return logic_or_cases(typed,cases[0],cases[1]);
}

static Symbol weighted_indicator_test(const WeightedHubcap *v,const WeightedEntry *row,Symbol j,bool second){
 Symbol identity=eq_value(row->site[second],j);
 return second?both(eq_value(row->size,v->d.raw[2]),identity):identity;
}
static Symbol weighted_coefficient(const WeightedHubcap *v,const WeightedEntry *row,Symbol j,bool second){
 return ite(weighted_indicator_test(v,row,j,second),row->weight,boolean.False);
}
static Symbol weighted_indicator_body(const WeightedHubcap *v,const WeightedEntry *row,bool second){
 const HubcapScore *c=v->c;Symbol b=context.Bvar0;
 Symbol test=eq_value(ctx_lift(row->site[second]),b);
 if(second)test=both(ctx_lift(eq_value(row->size,v->d.raw[2])),test);
 Symbol coefficient=ite(test,ctx_lift(row->weight),boolean.False);
 return term(c->mul,coefficient,unary(c->integer,term(c->read,ctx_lift(v->scores),b)));
}
static Theorem weighted_normal_coefficient(const WeightedHubcap *v,Symbol test,Symbol weight,Theorem number){
 Symbol g=get_thm(number)->x,b=context.Bvar0,zero=boolean.False,raw=ite(test,weight,zero);
 Symbol positive=both(g,test),negative=both(g,unary(boolean.Not,test));
 Theorem branches[2];
 for(unsigned i=0;i<2;++i){
  bool yes=i==0;Symbol h=yes?positive:negative;
  Theorem assumed=logic_and_right(logic_assume(h));
  Theorem round=logic_proposition(get_thm(assumed)->y);
  Theorem value=discharge_ite_case_with_round(proof_refl(raw),assumed,yes,round);
  Theorem known=yes?logic_weaken(h,number):logic_from_truth(h,v->d.typed[0]);
  branches[i]=discharge_move(known,logic_eq_symmetry(value),unary(v->a.natural,b));
 }
 return c4_case_split(g,test,branches[0],branches[1]);
}
static Theorem weighted_count_addition(const WeightedHubcap *v,const WeightedEntry *row,Symbol i,Symbol j,Symbol g){
 const HubcapScore *c=v->c;Symbol b=context.Bvar0;
 Symbol left=weighted_coefficient(v,row,j,false),right=weighted_coefficient(v,row,j,true),weight=row->weight;
 Symbol add=term(c->add,left,right),count=term(v->weight,i,score_pair(j,v->rows));
 Theorem number=logic_from_truth(g,discharge_template_at(v->normal_closed,view(weight,c->normal).x,Y));
 Theorem x=weighted_normal_coefficient(v,weighted_indicator_test(v,row,j,false),weight,number);
 Theorem y=weighted_normal_coefficient(v,weighted_indicator_test(v,row,j,true),weight,number);
 Theorem expand=under(g,opened(v->weight,i,score_pair(j,v->rows)));
 Theorem law=score_arithmetic_sum(&v->a,left,right,x,y);
 expand=weighted_eq_chain(expand,law);
 expand=fol_align_conclusion(expand,eq_value(count,add));
 Theorem type=score_sum_natural(&v->a,left,right,x,y);
 Theorem fixed=use(discharge_template_at(v->a.identity,add,Y),type);
 return weighted_eq_chain(fol_object_congruence(expand,unary(c->normal,b)),fixed);
}
typedef struct {
 const WeightedHubcap *v;
 WeightedEntry entry;
 Symbol row,matrix;
} WeightedRow;
static Theorem weighted_row_terms(Symbol j,Theorem member,void *data){
 WeightedRow *r=data;const WeightedHubcap *v=r->v;const HubcapScore *c=v->c;
 Symbol i=r->row,g=get_thm(member)->x,b=context.Bvar0,body=weighted_line(r->matrix,i,false),score=weighted_score(v,j),
  a=weighted_coefficient(v,&r->entry,j,false),d=weighted_coefficient(v,&r->entry,j,true);
 Symbol expr=term(c->mul,weighted_count(v,i,j),score);
 Theorem from=weighted_exact_item(j,body,expr,g);
 Theorem count=weighted_count_addition(v,&r->entry,i,j,g);
 from=weighted_eq_chain(from,fol_object_congruence(count,term(c->mul,b,ctx_lift(score))));
 Theorem split=logic_from_truth(g,discharge_template_at(v->mul_add,score_pair(a,d),score));
 from=weighted_eq_chain(from,split);
 Symbol selected=term(c->add,weighted_indicator_body(v,&r->entry,false),weighted_indicator_body(v,&r->entry,true));
 Symbol expanded=term(c->add,term(c->mul,a,score),term(c->mul,d,score));
 Theorem output=weighted_exact_item(j,selected,expanded,g);
 return weighted_eq_chain(from,logic_eq_symmetry(output));
}

typedef struct {
 const WeightedHubcap *v;
 const WeightedEntry *entry;
 Symbol body,delta,result;
 unsigned second;
 bool active;
 Theorem size_fact;
} WeightedIndicator;

static Theorem weighted_indicator_eq(const WeightedIndicator *d,Symbol j,Theorem agreement,Symbol g,bool yes){
 const WeightedHubcap *v=d->v;const HubcapScore *c=v->c;Symbol b=context.Bvar0,zero=boolean.False;
 const WeightedEntry *row=d->entry;
 Symbol score=weighted_score(v,j),coefficient=weighted_coefficient(v,row,j,d->second),
  product=term(c->mul,coefficient,score),w=row->weight,site=row->site[d->second];
 Theorem proof=agreement;
 if(d->second){
  Symbol test=eq_value(row->size,v->d.raw[2]),equal=eq_value(site,j);
  if(yes)proof=bool_implications_conjoin(logic_weaken(g,d->size_fact),agreement);
  else if(d->active){
   Theorem either=logic_or_intro(agreement,unary(boolean.Not,test),true);
   proof=fol_rewrite_reverse(either,bool_not_and(test,equal));
  }else{
   Theorem either=logic_or_intro(logic_weaken(g,d->size_fact),unary(boolean.Not,equal),false);
   proof=fol_rewrite_reverse(either,bool_not_and(test,equal));
  }
 }
 Theorem chosen=discharge_ite_case_with_round(proof_refl(coefficient),proof,yes,logic_proposition(get_thm(proof)->y));
 Theorem into=weighted_exact_item(j,d->body,product,g);
 into=weighted_eq_chain(into,fol_object_congruence(chosen,term(c->mul,b,ctx_lift(score))));
 if(yes){
  Symbol raw=unary(c->integer,term(c->read,ctx_lift(v->scores),b));
  Theorem moved=fol_object_congruence(logic_eq_symmetry(agreement),raw);
  into=weighted_eq_chain(into,fol_object_congruence(moved,term(c->mul,ctx_lift(w),b)));
 }else into=weighted_eq_chain(into,logic_from_truth(g,discharge_template_at(v->mul_zero,score,Y)));
 if(!d->active)return weighted_eq_chain(into,under(g,proof_symm(fol_value(j,zero))));
 Symbol core=ite(eq_value(site,j),d->result,zero);
 Theorem delta=weighted_exact_item(j,d->delta,core,g);
 Theorem rhs=discharge_ite_case(proof_refl(core),agreement,yes);
 delta=weighted_eq_chain(delta,rhs);
 return weighted_eq_chain(into,logic_eq_symmetry(delta));
}
static Theorem weighted_indicator_point(Symbol j,Theorem member,void *data){
 WeightedIndicator *q=data;Symbol g=get_thm(member)->x;
 if(!q->active)return weighted_indicator_eq(q,j,logic_weaken(g,q->size_fact),g,false);
 Symbol test=eq_value(q->entry->site[q->second],j),yes=both(g,test),no=both(g,unary(boolean.Not,test));
 Theorem first=weighted_indicator_eq(q,j,logic_and_right(logic_assume(yes)),yes,true);
 Theorem second=weighted_indicator_eq(q,j,logic_and_right(logic_assume(no)),no,false);
 return c4_case_split(g,test,first,second);
}
static Theorem weighted_indicator_total(const WeightedHubcap *v,const WeightedEntry *row,unsigned j,bool active,
                                        Theorem typed,Theorem guard){
 const HubcapScore *c=v->c;DefinitionState *s=v->s;Symbol g=get_thm(typed)->x,b=context.Bvar0,z=boolean.False;
 Symbol value=active?term(c->mul,row->weight,weighted_score(v,row->site[j])):z;
 Symbol function=active?ite(eq_value(ctx_lift(row->site[j]),b),ctx_lift(value),z):z;
 WeightedIndicator q={.v=v,.entry=row,.body=weighted_indicator_body(v,row,j),.delta=function,.result=value,
  .second=j,.active=active,.size_fact=guard};
 Theorem change=discharge_sum_from_rows(&v->a,v->n,q.body,function,logic_weaken(g,v->natural),false,weighted_indicator_point,&q);
 if(!active){
  Theorem zero=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-constant-zero"),v->n,Y),logic_weaken(g,v->natural));
  return weighted_eq_chain(change,zero);
 }
 Theorem inside=weighted_site_bound(v,row,typed,j,guard);
 Theorem delta=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-delta"),v->n,score_pair(row->site[j],value)),
  bool_implications_conjoin(logic_weaken(g,v->natural),inside));
 Theorem product=logic_from_truth(g,discharge_template_at(v->mul_closed,row->weight,weighted_score(v,row->site[j])));
 Theorem fixed=use(discharge_template_at(v->int_normal,value,Y),product);
 return weighted_eq_chain(weighted_eq_chain(change,delta),fixed);
}

static Symbol weighted_entry_score(const WeightedHubcap *v,const WeightedEntry *row){
 Symbol a=weighted_score(v,row->site[0]),b=weighted_score(v,row->site[1]);
 return ite(eq_value(row->size,v->d.raw[2]),term(v->c->add,a,b),a);
}
static Theorem weighted_row_score(const WeightedHubcap *v,Symbol i,Symbol matrix,Theorem checked){
 const HubcapScore *c=v->c;DefinitionState *s=v->s;Symbol g=get_thm(checked)->x,b=context.Bvar0;
 WeightedEntry entry=weighted_entry(v,i);
 WeightedRow row={.v=v,.entry=entry,.row=i,.matrix=matrix};
 Symbol cols=v->n,source=weighted_line(matrix,i,false),a=weighted_indicator_body(v,&entry,false),d=weighted_indicator_body(v,&entry,true);
 Symbol chosen=term(c->add,a,d),w=entry.weight,score=weighted_entry_score(v,&entry);
 Theorem meaning=discharge_sum_from_rows(&v->a,cols,source,chosen,logic_weaken(g,v->natural),false,weighted_row_terms,&row);
 Theorem divide=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-add"),cols,score_pair(a,d)),logic_weaken(g,v->natural));
 meaning=weighted_eq_chain(meaning,divide);
 Theorem first=weighted_indicator_total(v,&entry,0,true,checked,0);
 Symbol p=weighted_score(v,entry.site[0]),q=weighted_score(v,entry.site[1]),left=term(c->mul,w,p);
 first=fol_object_congruence(first,term(c->add,b,ctx_lift(weighted_sum(v,cols,d))));
 meaning=weighted_eq_chain(meaning,first);
 Symbol test=eq_value(entry.size,v->d.raw[2]);
 Theorem cases[2];
 for(unsigned k=0;k<2;++k){
  bool two=k==0;
  Symbol decide=two?test:unary(boolean.Not,test),h=both(g,decide);
  Theorem shape=logic_and_right(logic_assume(h)),check=logic_weaken(h,checked);
  Theorem second=weighted_indicator_total(v,&entry,1,two,check,shape);
  Theorem selected=discharge_ite_case(proof_refl(score),shape,two);
  Theorem add=fol_object_congruence(second,term(c->add,ctx_lift(left),b));
  Theorem value=weighted_eq_chain(logic_weaken(h,meaning),add);
  if(two){
   Theorem p_comm=logic_from_truth(h,discharge_template_at(v->mul_comm,w,p));
   Theorem q_comm=logic_from_truth(h,discharge_template_at(v->mul_comm,w,q));
   Theorem a=fol_object_congruence(p_comm,term(c->add,b,ctx_lift(term(c->mul,w,q))));
   Theorem bview=fol_object_congruence(q_comm,term(c->add,ctx_lift(term(c->mul,p,w)),b));
   value=weighted_eq_chain(value,weighted_eq_chain(a,bview));
   Theorem combine=logic_from_truth(h,discharge_template_at(v->mul_add,score_pair(p,q),w));
   value=weighted_eq_chain(value,logic_eq_symmetry(combine));
  }else{
   Theorem zero=logic_from_truth(h,discharge_template_at(arithmetic_template(s,"int-add-zero-right"),left,Y));
   Theorem type=logic_from_truth(h,discharge_template_at(v->mul_closed,w,p));
   Theorem fixed=use(discharge_template_at(v->int_normal,left,Y),type);
   value=weighted_eq_chain(value,weighted_eq_chain(zero,fixed));
   value=weighted_eq_chain(value,logic_from_truth(h,discharge_template_at(v->mul_comm,w,p)));
  }
  Theorem fold=fol_object_congruence(logic_eq_symmetry(selected),term(c->mul,b,ctx_lift(w)));
  cases[k]=fol_align_conclusion(weighted_eq_chain(value,fold),eq_value(weighted_sum(v,cols,source),term(c->mul,score,w)));
 }
 return c4_case_split(g,test,cases[0],cases[1]);
}

typedef struct {
 const WeightedHubcap *v;
 Symbol matrix,row_body,positive,negative;
} WeightedRows;

static Theorem weighted_row_bound(Symbol i,Theorem member,void *data){
 WeightedRows *p=data;const WeightedHubcap *v=p->v;const HubcapScore *c=v->c;DefinitionState *s=v->s;
 Symbol g=get_thm(member)->x,b=context.Bvar0;
 WeightedEntry info=weighted_entry(v,i);
 Theorem entry=weighted_entry_check(v,i,member);
 Theorem raw=opened(c->row,i,score_pair(v->h,v->scores));
 Theorem ordinary=fol_rewrite(hubcap_at_row(v->premises,i,member,raw),raw);
 Symbol w=info.weight,a=info.limit[0],d=info.limit[1];
 Symbol target_score=weighted_entry_score(v,&info);
 ordinary=fol_align_conclusion(ordinary,term(c->le,target_score,term(c->sub,a,d)));
 Theorem weight=logic_from_truth(g,discharge_template_at(v->normal_closed,view(w,c->normal).x,Y));
 Theorem law=integer_le_scale(s,target_score,term(c->sub,a,d),w);
 Theorem scaled=use(law,bool_implications_conjoin(ordinary,weight));
 Theorem row_value=weighted_row_score(v,i,p->matrix,entry);

 Symbol negative=term(c->mul,d,w),positive=term(c->mul,a,w),
  m=term(c->mul,target_score,w),scaled_limit=term(c->mul,term(c->sub,a,d),w);
 Theorem extended=fol_rewrite_reverse(scaled,integer_le_translate(s,m,scaled_limit,negative));
 Theorem expose=under(g,opened(c->sub,a,d));
 Symbol neg=unary(v->a.neg,d),pos_diff=term(c->add,a,neg);
 Theorem fixed[2];
 for(unsigned j=0;j<2;++j){
  Symbol limit=info.limit[j],raw=view(limit,c->normal).x;
  Theorem number=logic_from_truth(g,discharge_template_at(v->normal_closed,raw,Y));
  Theorem integer=use(discharge_template_at(v->int_nat,limit,Y),number);
  fixed[j]=use(discharge_template_at(v->int_normal,limit,Y),integer);
 }
 Theorem left=fol_object_congruence(fixed[0],term(c->add,b,ctx_lift(unary(v->a.neg,unary(c->integer,d)))));
 Theorem right=fol_object_congruence(fixed[1],term(c->add,ctx_lift(a),unary(v->a.neg,b)));
 expose=weighted_eq_chain(expose,weighted_eq_chain(left,right));
 expose=fol_align_conclusion(expose,eq_value(term(c->sub,a,d),pos_diff));
 Theorem weighted=fol_object_congruence(expose,term(c->mul,b,ctx_lift(w)));
 Theorem distribute=logic_from_truth(g,discharge_template_at(v->mul_add,score_pair(a,neg),w));
 weighted=weighted_eq_chain(weighted,distribute);
 Theorem negate=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"int-mul-neg-left"),d,w));
 weighted=weighted_eq_chain(weighted,fol_object_congruence(negate,term(c->add,ctx_lift(positive),b)));
 Symbol lower=term(c->add,m,negative);
 Theorem balanced=fol_object_congruence(weighted,term(c->add,b,ctx_lift(negative)));
 Symbol lhs=view(get_thm(balanced)->y,equality_axioms.Eq).y;
 balanced=weighted_eq_chain(balanced,under(g,integer_additive_equation(s,lhs,positive)));
 extended=discharge_move(extended,balanced,term(c->le,ctx_lift(lower),b));

 Theorem first=weighted_magnitude_value(v,i,&info,false,entry),second=weighted_magnitude_value(v,i,&info,true,entry);
 Symbol pos=unary(c->normal,term(v->magnitude[0],i,v->h)),negated=unary(c->normal,term(v->magnitude[1],i,v->h));
 Theorem named_pos=weighted_eq_chain(weighted_exact_item(i,p->positive,pos,g),first);
 Theorem named_neg=weighted_eq_chain(weighted_exact_item(i,p->negative,negated,g),second);
 Symbol row_sum=weighted_sum(v,v->n,weighted_line(p->matrix,i,false));
 Theorem row_def=weighted_exact_item(i,p->row_body,row_sum,g);
 Theorem lower_named=weighted_eq_chain(row_def,row_value);
 Symbol function=term(c->add,p->row_body,p->negative),shown=term(c->add,ctx_let(i,p->row_body),ctx_let(i,p->negative));
 Theorem eval=weighted_exact_item(i,function,shown,g);
 Theorem first_change=fol_object_congruence(lower_named,term(c->add,b,ctx_lift(ctx_let(i,p->negative))));
 Theorem second_change=fol_object_congruence(named_neg,term(c->add,ctx_lift(m),b));
 Theorem lhs_eq=weighted_eq_chain(eval,weighted_eq_chain(first_change,second_change));
 extended=discharge_move(extended,logic_eq_symmetry(lhs_eq),term(c->le,b,ctx_lift(positive)));
 return discharge_move(extended,logic_eq_symmetry(named_pos),term(c->le,ctx_lift(ctx_let(i,function)),b));
}

typedef struct {const WeightedHubcap *v;Symbol matrix,body;} WeightedColumn;
static Theorem weighted_column_point(Symbol row,Theorem member,void *data){
 WeightedColumn *v=data;
 Symbol g=get_thm(member)->x;
 Theorem a=fol_value(row,v->matrix),b=fol_value(row,v->body);
 return under(g,chain(a,proof_symm(b)));
}
static Theorem weighted_column_value(Symbol i,Theorem member,void *data){
 WeightedColumn *p=data;const WeightedHubcap *v=p->v;const HubcapScore *c=v->c;DefinitionState *s=v->s;
 Symbol g=get_thm(member)->x,score=weighted_score(v,i),b=context.Bvar0,wdata=score_pair(i,v->rows);
 Symbol count=term(v->weight_sum,v->count,wdata);
 Symbol col=weighted_line(p->matrix,i,true),weight=unary(c->normal,term(v->weight,b,ctx_lift(wdata)));
 Symbol scale=term(c->mul,weight,ctx_lift(score)),two=v->d.raw[2];
 WeightedColumn views={.v=v,.matrix=col,.body=scale};
 Theorem agreement=discharge_sum_from_rows(&v->a,v->count,col,scale,logic_weaken(g,v->natural_count),false,weighted_column_point,&views);
 Theorem law=discharge_template_at(arithmetic_template(s,"integer-finite-sum-scale"),score_pair(score,v->count),weight);
 Theorem sum=use(law,logic_weaken(g,v->natural_count));
 agreement=weighted_eq_chain(agreement,sum);
 Theorem meaning=use(four_color_finitary_fact(s,"hubcap-weight-sum-meaning",v->count,wdata),logic_weaken(g,v->natural_count));
 Theorem cover=opened(v->cover_row,i,v->h);
 Theorem value=fol_rewrite(hubcap_at_row(v->cover,i,member,cover),cover);
 value=fol_align_conclusion(value,eq_value(count,two));
 Theorem normalized=weighted_eq_chain(logic_eq_symmetry(logic_and_right(meaning)),value);
 agreement=weighted_eq_chain(agreement,fol_object_congruence(normalized,term(c->mul,b,ctx_lift(score))));
 Theorem commuted=logic_from_truth(g,discharge_template_at(v->mul_comm,two,score));
 agreement=weighted_eq_chain(agreement,commuted);
 Theorem left=weighted_exact_item(i,weighted_family(v,v->count,p->matrix,true),weighted_sum(v,v->count,col),g);
 Theorem right=weighted_exact_item(i,p->body,term(c->mul,score,two),g);
 return weighted_eq_chain(weighted_eq_chain(left,agreement),logic_eq_symmetry(right));
}

static Theorem weighted_multiply_two(const WeightedHubcap *v,Symbol value,Theorem integer){
 const HubcapScore *c=v->c;DefinitionState *s=v->s;Symbol g=get_thm(integer)->x,b=context.Bvar0,two=v->d.raw[2],one=boolean.True;
 Theorem nat_one=logic_from_truth(g,four_color_ordinal_literal_natural(s,1));
 Theorem pair=arithmetic_natural_successor_add(s,nat_one);
 pair=weighted_eq_chain(under(g,proof_symm(arithmetic_successor_one(s))),pair);
 pair=weighted_eq_chain(under(g,v->d.literal[2]),pair);
 Theorem commute=logic_from_truth(g,discharge_template_at(v->mul_comm,value,two));
 Theorem split=fol_object_congruence(pair,term(c->mul,b,ctx_lift(value)));
 Theorem result=weighted_eq_chain(commute,split);
 Theorem expand=logic_from_truth(g,discharge_template_at(v->mul_add,score_pair(one,one),value));
 result=weighted_eq_chain(result,expand);
 Theorem single=weighted_mul_one(v,g,value,true);
 single=weighted_eq_chain(single,use(discharge_template_at(v->int_normal,value,Y),integer));
 Symbol end=term(c->mul,one,value);
 Theorem left=fol_object_congruence(single,term(c->add,b,ctx_lift(end)));
 Theorem right=fol_object_congruence(single,term(c->add,ctx_lift(value),b));
 return weighted_eq_chain(result,weighted_eq_chain(left,right));
}

static Theorem weighted_total_double(const WeightedHubcap *v,Symbol matrix,Symbol row_family,Theorem natural){
 const HubcapScore *c=v->c;DefinitionState *s=v->s;Symbol g=get_thm(natural)->x,b=context.Bvar0;
 Symbol count=v->count,n=v->n,reverse=weighted_family(v,count,matrix,true),two=v->d.raw[2];
 Symbol read=unary(c->integer,term(c->read,ctx_lift(v->scores),b)),body=term(c->mul,read,ctx_lift(two));
 WeightedColumn column={.v=v,.matrix=matrix,.body=body};
 Theorem transpose=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-interchange"),score_pair(count,n),matrix),
  bool_implications_conjoin(v->natural_count,v->natural));
 transpose=fol_align_conclusion(transpose,eq_value(weighted_sum(v,count,row_family),weighted_sum(v,n,reverse)));
 Theorem same=discharge_sum_from_rows(&v->a,n,reverse,body,natural,false,weighted_column_value,&column);
 Theorem total=weighted_eq_chain(transpose,same);
 Theorem scale=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-scale"),score_pair(two,n),read),natural);
 total=weighted_eq_chain(total,scale);
 Theorem whole=logic_from_truth(g,four_color_finitary_fact(s,"hubcap-total-sum-meaning",v->h,v->scores));
 Symbol value=term(c->total,v->h,v->scores),sum=weighted_sum(v,n,read);
 whole=fol_align_conclusion(whole,eq_value(value,sum));
 total=weighted_eq_chain(total,fol_object_congruence(logic_eq_symmetry(whole),term(c->mul,b,ctx_lift(two))));
 Theorem integer=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-closed"),n,read),natural);
 Symbol integers=require_integer(s),expanded=view(get_thm(integer)->y,integers).x;
 if(expanded!=sum){
  Symbol rec=require_natural_recursion(s);
  Theorem definition=opened(v->sum,n,read);
  Theorem expose=under(g,definition);
  FolFold rec_scope;fol_fold_function_data_begin(&rec_scope,rec);
  if(!fol_match(get_thm(definition)->f,expanded)){
   ThmBody fold=view(get_thm(definition)->f,rec);
   ThmBody seed=view(fold.x,boolean.Pair),actual=view(view(expanded,rec).x,boolean.Pair);
   if(!fol_match(seed.y,actual.y)){
    Theorem normal=use(discharge_template_at(v->a.identity,n,Y),natural);
    Symbol body=term(rec,term(boolean.Pair,ctx_lift(seed.x),b),weighted_function_lift(fold.y));
    expose=weighted_eq_chain(expose,fol_object_congruence(normal,body));
   }
  }
  expose=fol_align_conclusion(expose,eq_value(sum,expanded));
  integer=discharge_move(integer,logic_eq_symmetry(expose),unary(integers,b));
  fol_fold_end(&rec_scope);
 }
 integer=discharge_move(integer,logic_eq_symmetry(whole),unary(integers,b));
 return weighted_eq_chain(total,weighted_multiply_two(v,value,integer));
}

typedef struct {Symbol raw;Theorem number;} NaturalAtom;
typedef struct {Symbol value;Theorem natural,equality;} WeightedNaturalSum;
static WeightedNaturalSum weighted_additions(const WeightedHubcap *v,Symbol expr,const NaturalAtom *atoms,unsigned count,Symbol guard){
 const HubcapScore *c=v->c;
 for(unsigned i=0;i<count;++i)
  if(expr==atoms[i].raw)return (WeightedNaturalSum){expr,logic_weaken(guard,atoms[i].number),under(guard,proof_refl(expr))};
 ThmBody value=view(expr,v->a.native);
 WeightedNaturalSum left=weighted_additions(v,value.x,atoms,count,guard),right=weighted_additions(v,value.y,atoms,count,guard);
 Theorem ce=score_arithmetic_sum(&v->a,value.x,value.y,left.natural,right.natural);
 Theorem n=score_sum_natural(&v->a,value.x,value.y,left.natural,right.natural);
 n=discharge_move(n,logic_eq_symmetry(ce),unary(v->a.natural,context.Bvar0));
 Theorem a=fol_object_congruence(left.equality,term(c->add,context.Bvar0,ctx_lift(value.y)));
 Theorem b=fol_object_congruence(right.equality,term(c->add,ctx_lift(left.value),context.Bvar0));
 return (WeightedNaturalSum){term(c->add,left.value,right.value),n,weighted_eq_chain(ce,weighted_eq_chain(a,b))};
}

typedef struct {Symbol raw;Theorem canonical,natural;} DischargeLiteral;
static void discharge_integer_literals(DefinitionState *s,NumeralProver *numerals,
                                       const unsigned *wanted,unsigned count,DischargeLiteral *result){
 Symbol z=boolean.False,one=boolean.True,next=require_natural_successor(s),add=require_integer_add(s),g=boolean.True;
 Symbol natural=require_natural(s),succ=require_successor(s),raw=z,ordinal=z;
 Theorem same=proof_refl(z),binary=proof_refl(z);
 Theorem zero=discharge_set_template(s,"nat-zero"),step=discharge_set_template(s,"nat-successor");
 Theorem fixed=arithmetic_template(s,"to-nat-identity");
 unsigned at=0;
 (void)arithmetic_natural_successor_add(s,logic_assume(unary(natural,X)));
 (void)fol_prove_unary(next);(void)fol_prove_unary(succ);
 FolFold scope;fol_fold_begin(&scope,natural);
 Theorem number=logic_from_truth(g,zero);
 for(unsigned i=0;i<wanted[count-1];++i){
  ScratchMark mark=theory_scratch_mark();
  Theorem append=exact_value(logic_close(arithmetic_natural_successor_add(s,number)));
  Theorem identity=exact_value(logic_close(use(discharge_template_at(fixed,ordinal,Y),number)));
  Symbol successor=unary(succ,ordinal);
  Theorem canonical=i==0?arithmetic_successor_zero(s):i==1?arithmetic_successor_one(s):proof_refl(successor);
  Theorem name=chain(opened(next,ordinal,ordinal),proof_diagonal_congruence(succ,identity));
  Theorem ordinal_next=chain(name,canonical);
  Theorem next_ord=chain(proof_symm(canonical),append);
  Theorem next_binary=proof_congruence(add,binary,proof_refl(one));
  next_binary=chain(next_binary,numeral_prove_add(numerals,get_thm(binary)->f,one));
  Theorem next_representation=chain(next_ord,next_binary);
  Theorem same_next=chain(proof_diagonal_congruence(next,same),ordinal_next);
  Theorem typed=use(discharge_template_at(step,ordinal,Y),number);
  typed=fol_rewrite(typed,proof_diagonal_congruence(natural,canonical));
  Theorem saved[]={typed,same_next,next_representation};
  theory_scratch_return_many(mark,sizeof saved/sizeof *saved,saved);
  number=saved[0];same=saved[1];binary=saved[2];
  raw=unary(next,raw);ordinal=get_thm(same)->f;
  if(i+1==wanted[at]){
   Theorem typed_raw=proof_diagonal_congruence(natural,proof_symm(same));
   typed_raw=chain(proof_equation(logic_close(number)),typed_raw);
   result[at++]=(DischargeLiteral){.raw=raw,.canonical=chain(same,binary),.natural=typed_raw};
  }
 }
 fol_fold_end(&scope);
}

typedef struct {Symbol number[3];Theorem twice_sixty,twice_five,natural_120;} HubcapNumbers;
static HubcapNumbers weighted_literal_budget(DefinitionState *s){
 NumeralProver *numerals=numeral_prover_begin(s);
 const unsigned wanted[]={5,10,60,120};
 DischargeLiteral value[4];
 discharge_integer_literals(s,numerals,wanted,4,value);
 Symbol add=require_integer_add(s);
 FolFold level;fol_fold_begin(&level,add);
 Theorem ten=proof_diagonal_congruence(add,value[0].canonical);
 Symbol a=get_thm(value[0].canonical)->f;
 ten=chain(ten,numeral_prove_add(numerals,a,a));
 ten=chain(ten,proof_symm(value[1].canonical));
 Theorem double_sixty=proof_diagonal_congruence(add,value[2].canonical);
 Symbol b=get_thm(value[2].canonical)->f;
 double_sixty=chain(double_sixty,numeral_prove_add(numerals,b,b));
 double_sixty=chain(double_sixty,proof_symm(value[3].canonical));
 fol_fold_end(&level);numeral_prover_end(numerals);
 return (HubcapNumbers){.number={value[1].raw,value[2].raw,value[3].raw},.twice_sixty=double_sixty,
  .twice_five=ten,.natural_120=value[3].natural};
}

static Theorem weighted_one_plus_one(const WeightedHubcap *v){
 DefinitionState *s=v->s;Symbol g=boolean.True;
 Theorem one=logic_from_truth(g,four_color_ordinal_literal_natural(s,1));
 Theorem step=proof_symm(exact_value(logic_close(arithmetic_natural_successor_add(s,one))));
 return chain(chain(step,arithmetic_successor_one(s)),proof_symm(v->d.literal[2]));
}
static Theorem weighted_charge_discrete(const WeightedHubcap *v,Symbol charge,Theorem twice){
 const HubcapScore *c=v->c;DefinitionState *s=v->s;
 Symbol g=get_thm(twice)->x,z=boolean.False,one=boolean.True,le=term(c->le,charge,z);
 Symbol reject=unary(boolean.Not,le),h=both(g,reject),less=require_integer_less(s);
 Theorem below=logic_and_right(logic_assume(h));
 Theorem open=proof_diagonal_congruence(boolean.Not,opened(c->le,charge,z));
 open=chain(open,proof_equation_symm(proof_instantiate(boolean.involution,term(less,z,charge),Y)));
 below=fol_rewrite(below,open);
 Theorem positive=use(integer_less_discrete(s,z,charge),below);
 Theorem plus=exact_value(discharge_template_at(arithmetic_template(s,"int-add-zero-left"),one,Y));
 Theorem natural_one=logic_from_truth(h,four_color_ordinal_literal_natural(s,1));
 Theorem int_one=use(discharge_template_at(v->int_nat,one,Y),natural_one);
 Theorem fixed=use(discharge_template_at(v->int_normal,one,Y),int_one);
 Theorem alias=weighted_eq_chain(under(h,plus),fixed);
 positive=discharge_move(positive,alias,term(c->le,context.Bvar0,ctx_lift(charge)));
 Theorem twice_lower=use(integer_le_add(s,one,charge,one,charge),bool_implications_conjoin(positive,positive));
 Symbol terms[]={term(c->add,one,one),term(c->add,charge,charge),one};
 Theorem chain_laws[]={twice_lower,logic_weaken(h,twice)};
 Theorem impossible=integer_le_chain_many(s,2,terms,chain_laws);
 Symbol two=v->d.raw[2];
 impossible=fol_rewrite(impossible,proof_congruence(c->le,weighted_one_plus_one(v),proof_refl(one)));
 impossible=fol_rewrite(impossible,opened(c->le,two,one));

 Theorem natural_two=logic_from_truth(h,v->d.typed[2]);
 Theorem order=use(discharge_template_at(v->a.int_less,one,two),bool_implications_conjoin(natural_one,natural_two));
 Theorem member=logic_from_truth(h,four_color_ordinal_literal_member(s,1,2));
 member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(one),v->d.literal[2]));
 Theorem strict=fol_eq_rewrite_bounded(member,logic_eq_symmetry(order),NULL);
 Theorem no=logic_contradiction(strict,impossible,z);
 Theorem claim=discharge_reject(no,reject);
 return fol_rewrite(claim,proof_equation_symm(proof_instantiate(boolean.involution,le,Y)));
}

static Theorem weighted_budget_finish(const WeightedHubcap *v,Theorem check,Theorem bound,Symbol p,Symbol q,
                                     Theorem positive,Theorem negative,const HubcapNumbers *numbers){
 const HubcapScore *c=v->c;DefinitionState *s=v->s;
 Symbol g=get_thm(check)->x,b=context.Bvar0,ten=numbers->number[0],hundred=numbers->number[2],
  one=v->d.raw[1],n=v->n;
 Symbol score=term(c->total,v->h,v->scores),twice=term(c->add,score,score),raw_add=v->a.native;
 ThmBody native=view(view(get_thm(check)->y,boolean.Not).x,v->a.lt);
 ThmBody right=view(native.x,raw_add),rhs_plus_q=view(right.x,raw_add),twenty=view(rhs_plus_q.x,raw_add),
  ten_raw=view(twenty.x,raw_add);
 Symbol five=ten_raw.x,T=twenty.x,product=term(c->mul,ten,n),twenty_product=term(c->add,product,product);
 Theorem five_info=use(four_color_finitary_fact(s,"map-degree-native-width",n,Y),v->natural);
 Theorem five_number=fol_align_conclusion(logic_and_left(five_info),unary(v->a.natural,five));
 Theorem ten_integer=score_arithmetic_sum(&v->a,five,five,five_number,five_number);
 Theorem ten_number=score_sum_natural(&v->a,five,five,five_number,five_number);
 ten_number=discharge_move(ten_number,logic_eq_symmetry(ten_integer),unary(v->a.natural,b));
 Theorem width=logic_and_right(five_info);
 ThmBody five_value=view(get_thm(width)->y,equality_axioms.Eq);
 Symbol repeat=require_integer_nat_mul(s),raw_five=view(five_value.y,repeat).x;
 Theorem forward=fol_object_congruence(width,term(c->add,b,ctx_lift(five)));
 Theorem backward=fol_object_congruence(width,term(c->add,ctx_lift(five_value.y),b));
 Theorem tens=weighted_eq_chain(ten_integer,weighted_eq_chain(forward,backward));
 Theorem expand=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"int-nat-mul-add-left"),score_pair(raw_five,raw_five),n));
 tens=weighted_eq_chain(tens,logic_eq_symmetry(expand));
 Theorem ten_value=proof_congruence(repeat,numbers->twice_five,proof_refl(n));
 tens=weighted_eq_chain(tens,under(g,ten_value));
 Theorem factor=use(discharge_template_at(arithmetic_template(s,"int-mul-natural"),ten,n),v->natural);
 tens=fol_align_conclusion(weighted_eq_chain(tens,logic_eq_symmetry(factor)),eq_value(T,product));

 NaturalAtom atoms[]={{p,positive},{q,negative},{hundred,logic_from_truth(g,numbers->natural_120)},
  {one,logic_from_truth(g,v->d.typed[1])},{T,ten_number}};
 WeightedNaturalSum raw_left=weighted_additions(v,native.y,atoms,5,g);
 WeightedNaturalSum raw_right=weighted_additions(v,native.x,atoms,5,g);
 check=discharge_move(check,raw_left.equality,unary(boolean.Not,term(v->a.lt,ctx_lift(native.x),b)));
 check=discharge_move(check,raw_right.equality,unary(boolean.Not,term(v->a.lt,b,ctx_lift(raw_left.value))));
 Theorem left_nat=discharge_move(raw_left.natural,raw_left.equality,unary(v->a.natural,b));
 Theorem right_nat=discharge_move(raw_right.natural,raw_right.equality,unary(v->a.natural,b));
 Theorem budget=score_natural_comparison(&v->a,raw_left.value,raw_right.value,left_nat,right_nat,check);
 Symbol first=term(c->add,term(c->add,twice,q),hundred);
 Theorem local=fol_rewrite_reverse(bound,integer_le_translate(s,term(c->add,twice,q),p,hundred));
 Symbol sides[]={first,raw_left.value,raw_right.value};Theorem laws[]={local,budget};
 local=integer_le_chain_many(s,2,sides,laws);

 Symbol bound_expr=term(c->add,term(c->add,term(c->add,b,b),ctx_lift(q)),ctx_lift(one));
 Theorem right_eq=fol_object_congruence(tens,bound_expr);
 right_eq=weighted_eq_chain(right_eq,under(g,proof_congruence(c->add,proof_refl(term(c->add,twenty_product,q)),v->d.literal[1])));
 Symbol rhs=term(c->add,term(c->add,twenty_product,q),boolean.True);
 local=discharge_move(local,right_eq,term(c->le,ctx_lift(first),b));
 Symbol shift=unary(v->a.neg,term(c->add,twenty_product,q));
 local=fol_rewrite_reverse(local,integer_le_translate(s,first,rhs,shift));
 Symbol l=term(c->add,first,shift),r=term(c->add,rhs,shift),charge=term(c->charge,v->h,v->scores);
 Theorem c120=proof_symm(numbers->twice_sixty),lower=under(g,four_color_replace_structural_term(l,c120));
 Theorem definition=opened(c->charge,v->h,v->scores);
 Symbol cexpr=get_thm(definition)->f;
 Theorem balance=integer_additive_equation(s,view(get_thm(lower)->y,equality_axioms.Eq).y,term(c->add,cexpr,cexpr));
 lower=weighted_eq_chain(lower,under(g,chain(balance,proof_symm(proof_diagonal_congruence(c->add,definition)))));
 Theorem upper=under(g,integer_additive_equation(s,r,unary(c->integer,boolean.True)));
 Theorem one_number=logic_from_truth(g,four_color_ordinal_literal_natural(s,1));
 Theorem one_integer=use(discharge_template_at(v->int_nat,boolean.True,Y),one_number);
 upper=weighted_eq_chain(upper,use(discharge_template_at(v->int_normal,boolean.True,Y),one_integer));
 Symbol target=term(c->add,charge,charge);
 local=discharge_move(local,lower,term(c->le,b,ctx_lift(r)));
 local=discharge_move(local,upper,term(c->le,ctx_lift(target),b));
 return weighted_charge_discrete(v,charge,local);
}

static Theorem weighted_aggregate(WeightedHubcap *v,ThmBody goal,const HubcapNumbers *numbers){
 const HubcapScore *c=v->c;DefinitionState *s=v->s;
 Symbol b=context.Bvar0,zero=boolean.False,h=v->h,n=v->n,count=v->count;
 Theorem conclusion=opened(c->hc_conclusion,h,h);
 Symbol quantifier=get_thm(conclusion)->f;
 v->scores=fol_witness(quantifier,false);
 ThmBody demand=view(get_thm(fol_evaluate(v->scores,fol_body(quantifier,false)))->f,boolean.Impl);
 Symbol g=both(goal.x,demand.x);
 Theorem number=discharge_template_at(v->normal_closed,score_p0(h),Y);
 Theorem length=hubcap_length_natural(c,v->rows,boolean.True);
 v->natural=logic_from_truth(g,number);
 v->natural_count=logic_from_truth(g,logic_close(length));
 Theorem check=fol_rewrite(logic_and_left(logic_assume(g)),opened(c->check,h,h));
 Theorem checked=logic_and_left(check),coverage=logic_and_left(logic_and_right(check));
 Theorem check_rows=hubcap_closed_fold(s,v->entry_all,v->entry_row,count,h,length,opened(v->entry_row,b,ctx_lift(h)));
 Theorem cover_rows=hubcap_closed_fold(s,v->cover_all,v->cover_row,n,h,logic_from_truth(boolean.True,number),
  opened(v->cover_row,b,ctx_lift(h)));
 v->entries=fol_rewrite(checked,check_rows);
 v->cover=fol_rewrite(coverage,cover_rows);
 Theorem premise=hubcap_premise_meaning(c,h,v->scores);
 Theorem scoped=logic_and_right(logic_assume(g));
 if(!fol_match(get_thm(scoped)->y,get_thm(premise)->out))scoped=fol_rewrite_reverse(scoped,hubcap_round_from_meaning(premise));
 v->premises=fol_rewrite(scoped,premise);

 Symbol matrix=weighted_matrix(v),family=weighted_family(v,n,matrix,false);
 Symbol pos=unary(c->normal,term(v->magnitude[0],b,ctx_lift(h)));
 Symbol neg=unary(c->normal,term(v->magnitude[1],b,ctx_lift(h)));
 Symbol plus=term(c->add,family,neg),base=term(c->total,h,v->scores),twice=term(c->add,base,base);
 WeightedRows data={.v=v,.matrix=matrix,.row_body=family,.positive=pos,.negative=neg};
 Theorem weighted=discharge_sum_from_rows(&v->a,count,plus,pos,v->natural_count,true,weighted_row_bound,&data);
 Theorem split=use(discharge_template_at(arithmetic_template(s,"integer-finite-sum-add"),count,score_pair(family,neg)),v->natural_count);
 Theorem lower=weighted_eq_chain(split,fol_object_congruence(weighted_total_double(v,matrix,family,v->natural),
  term(c->add,b,ctx_lift(weighted_sum(v,count,neg)))));
 const char *sums[]={"hubcap-positive-sum-meaning","hubcap-negative-sum-meaning"};
 Theorem magnitudes[2];
 Symbol raw[2];
 for(unsigned i=0;i<2;++i){
  raw[i]=term(v->budget[i],count,h);
  magnitudes[i]=use(four_color_finitary_fact(s,sums[i],count,h),v->natural_count);
  magnitudes[i]=fol_align_conclusion(magnitudes[i],both(unary(v->a.natural,raw[i]),eq_value(raw[i],weighted_sum(v,count,i?neg:pos))));
 }
 Theorem negative=fol_object_congruence(logic_eq_symmetry(logic_and_right(magnitudes[1])),term(c->add,ctx_lift(twice),b));
 lower=weighted_eq_chain(lower,negative);
 Symbol lhs=term(c->add,twice,raw[1]);
 weighted=discharge_move(weighted,lower,term(c->le,b,ctx_lift(weighted_sum(v,count,pos))));
 weighted=discharge_move(weighted,logic_eq_symmetry(logic_and_right(magnitudes[0])),term(c->le,ctx_lift(lhs),b));
 Theorem budget=logic_and_right(logic_and_right(check));
 Theorem result=weighted_budget_finish(v,budget,weighted,raw[0],raw[1],logic_and_left(magnitudes[0]),
  logic_and_left(magnitudes[1]),numbers);

 Symbol charge=term(c->charge,h,v->scores);
 result=fol_align_conclusion(result,term(c->le,charge,zero));
 if(!fol_match(get_thm(result)->y,demand.y)){
  Theorem meaning=opened(c->le,charge,zero);
  Theorem round=round_discharge_definition(meaning);
  result=fol_rewrite(result,round);
 }
 Theorem all=fol_all_intro(quantifier,logic_curry(fol_align_conclusion(result,demand.y)));
 return fol_align_conclusion(fol_rewrite_reverse(all,conclusion),goal.y);
}

static Theorem hubcap_weighted_aggregation(DefinitionState *s,Symbol target){
 const char *arith[]={"integer-finite-sum-interchange","integer-finite-sum-delta","integer-finite-sum-scale",
  "integer-finite-sum-congruence","integer-finite-sum-monotone","integer-finite-sum-closed","int-mul-one",
  "int-mul-one-left","int-mul-neg-left","int-add-zero-right","int-add-zero-left","int-nat-mul-add-left","int-mul-natural"};
 for(unsigned i=0;i<sizeof arith/sizeof *arith;++i)(void)arithmetic_template(s,arith[i]);
 const char *bounds[]={"hubcap-weight-sum-meaning","hubcap-positive-sum-meaning","hubcap-negative-sum-meaning",
  "hubcap-total-sum-meaning","map-degree-native-width"};
 for(unsigned i=0;i<sizeof bounds/sizeof *bounds;++i)(void)four_color_finitary_fact(s,bounds[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)integer_le_add(s,X,Y,X,Y);
 (void)integer_le_scale(s,X,Y,X);
 (void)integer_less_discrete(s,X,Y);
 HubcapNumbers numbers=weighted_literal_budget(s);
 HubcapScore c={.s=s,.premise=four_color_hubcap_require(s,HC_PREMISES),.row=four_color_hubcap_require(s,HC_PREMISE_ROW),
  .charge=four_color_hubcap_require(s,HC_CHARGE),.total=four_color_hubcap_require(s,HC_TOTAL),
  .check=four_color_hubcap_require(s,HC_CHECK),.hc_conclusion=four_color_hubcap_require(s,HC_CONCLUSION),
  .len=require_list_length(s),.normal=require_to_nat(s),.read=four_color_structure_require(s,SC_AT),
  .add=require_integer_add(s),.sub=require_integer_sub(s),.mul=require_integer_mul(s),.le=require_integer_le(s),
  .integer=require_to_int(s)};
 WeightedHubcap v={.c=&c,.s=s,.h=X,.rows=score_p1(X),.sum=require_integer_finite_sum(s),
  .weight=four_color_hubcap_require(s,HC_WEIGHT_ROW),.weight_sum=four_color_hubcap_require(s,HC_WEIGHT_SUM),
  .magnitude={four_color_hubcap_require(s,HC_POS_ROW),four_color_hubcap_require(s,HC_NEG_ROW)},
  .budget={four_color_hubcap_require(s,HC_POS_SUM),four_color_hubcap_require(s,HC_NEG_SUM)},
  .entry_row=four_color_hubcap_require(s,HC_ENTRY_ROW),.entry_all=four_color_hubcap_require(s,HC_ENTRY_ALL),
  .cover_row=four_color_hubcap_require(s,HC_COVER_ROW),.cover_all=four_color_hubcap_require(s,HC_COVER_ALL),
  .mul_closed=arithmetic_template(s,"int-mul-closed"),.mul_comm=arithmetic_template(s,"int-mul-comm"),
  .mul_add=arithmetic_template(s,"int-mul-add-left"),.mul_zero=arithmetic_template(s,"int-mul-zero-left"),
  .int_normal=arithmetic_template(s,"to-int-identity"),.int_nat=arithmetic_template(s,"int-natural"),
  .normal_closed=arithmetic_template(s,"to-nat-closed")};
 v.a=(ScoreArithmetic){.s=s,.natural=require_natural(s),.normal=c.normal,.add=c.add,.le=c.le,.difference=c.sub,
  .native=four_color_structure_require(s,SC_ADD),.lt=four_color_structure_require(s,SC_LT),.neg=require_integer_neg(s),
  .identity=arithmetic_template(s,"to-nat-identity"),.int_less=arithmetic_template(s,"int-less-natural"),
  .interval=arithmetic_template(s,"natural-add-interval")};
 v.d=(DischargeOrdinals){.s=s,.natural=v.a.natural,.normal=c.normal,.next=require_natural_successor(s),
  .identity=v.a.identity};
 (void)hubcap_premise_meaning(&c,X,Y);
 FolOperator ops[]={{c.premise,0,2},{c.row,0,2},{c.charge,0,2},{c.total,0,2},{c.check,0,1},{c.hc_conclusion,0,1},
  {c.len,0,1},{c.normal,0,1},{c.read,0,2},{c.add,0,2},{c.sub,0,2},{c.mul,0,2},{c.le,0,2},{c.integer,0,1},
  {v.a.natural,0,1},{v.a.native,0,2},{v.a.lt,0,2},{v.a.neg,0,1},{v.weight,0,2},{v.weight_sum,0,2},
  {v.magnitude[0],0,2},{v.magnitude[1],0,2},{v.budget[0],0,2},{v.budget[1],0,2},{v.entry_row,0,2},
  {v.entry_all,0,2},{v.cover_row,0,2},{v.cover_all,0,2},{require_integer_nat_mul(s),0,2},{require_integer_less(s),0,2},
  {require_natural_successor(s),0,1},{require_successor(s),0,1},{require_integer(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops+1];fol_operators_begin(scopes,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(scopes+sizeof ops/sizeof *ops,v.sum);
 discharge_ordinals(&v.d,2);
 v.n=unary(c.normal,score_p0(X));v.count=unary(c.len,v.rows);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=weighted_aggregate(&v,goal,&numbers);
 fol_operators_end(scopes,sizeof ops/sizeof *ops+1);
 return result;
}
