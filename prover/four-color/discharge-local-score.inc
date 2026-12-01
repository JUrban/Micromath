/* Specialize the local count conclusion on the actual face observation word.
 * One or two sites contribute exactly their source counts and at most their
 * target counts. Addition preserves the direction of each upper estimate. */
typedef struct {
 DefinitionState *s;
 ScoreArithmetic arithmetic;
 DischargeOrdinals ordinal;
 Symbol data,where,map,anchor,face,n,hub,sites,obs,scores,rules;
 Symbol list,at,read,len,cycle,orbit,card,out,score,edge,integer,to_int;
 Symbol target,source,targets,sources,target_fold,source_fold,target_row,source_row;
 Symbol count,cat,table,map_list,decode,instance;
 Theorem valid,minimal,live,slots,arity,number,site_floor,fit,local;
 Theorem step[2],integer_sub,integer_natural,int_identity;
} LocalScore;
typedef struct {
 Symbol site,incoming,outgoing,upper,value,sword,tword;
 Theorem in_nat,out_nat,upper_nat,upper_le,read_value,source_eq,target_eq;
} LocalSiteScore;

static Symbol local_score_field(Symbol x,unsigned i){
 while(i--)x=score_p1(x);
 return score_p0(x);
}
static Symbol local_score_site(const LocalScore *v,unsigned i){
 return unary(v->arithmetic.normal,term(v->read,v->sites,v->ordinal.raw[i]));
}
static Theorem local_score_type(const LocalScore *v,Symbol word,Symbol g){
 Theorem value=logic_from_truth(g,four_color_finitary_fact(v->s,"local-fit-count-natural",word,v->obs));
 Symbol typed=unary(v->arithmetic.natural,term(v->count,word,v->obs));
 FolFold expose;fol_unfold_begin(&expose,v->count);
 Theorem result=fol_align_conclusion(value,typed);
 fol_fold_end(&expose);return result;
}
static Theorem normalize_site_table(DefinitionState *s,Theorem equation,Symbol rules,bool incoming){
 Symbol b=context.Bvar0,normal=require_to_nat(s),align=four_color_local_bound_require(s,LB_ALIGN),
  decode=four_color_discharge_require(s,DR_BOX),map_list=require_list_map(s),part=unary(decode,b);
 SiteNormalization normalization={.normal=normal};
 ThmBody table=view(get_thm(equation)->f,four_color_local_bound_require(s,LB_TABLE)),guard=view(table.y,boolean.Pair);
 Theorem mapper=exact_value(four_color_finitary_fact(s,"local-table-map",table.x,table.y));
 Theorem selection=exact_value(four_color_finitary_fact(s,incoming?"discharge-target-normalized":"discharge-source-normalized",rules,guard.x));
 Theorem alignment=exact_value(four_color_finitary_fact(s,"discharge-align-normalized",part,ctx_lift(table.y)));
 ThmBody result=view(get_thm(alignment)->f,align);
 Symbol name=score_pair(unary(normal,guard.x),unary(normal,guard.y));
 Theorem lifting=lift_pair(unary(normal,guard.x),unary(normal,guard.y));
 Theorem normalize_first=proof_diagonal_congruence(normal,align_lift_projection(boolean.P0,table.y));
 Theorem normalize_second=proof_diagonal_congruence(normal,align_lift_projection(boolean.P1,table.y));
 normalize_first=chain(normalize_first,proof_symm(normalize_lift(&normalization,guard.x)));
 normalize_second=chain(normalize_second,proof_symm(normalize_lift(&normalization,guard.y)));
 Theorem args=chain(fol_equal(result.y,get_thm(proof_congruence(boolean.Pair,normalize_first,normalize_second))->out),
  proof_congruence(boolean.Pair,normalize_first,normalize_second));
 args=chain(args,proof_symm(lifting));
 alignment=chain(alignment,proof_congruence(align,proof_refl(part),args));
 Theorem updated=proof_congruence(map_list,selection,alignment);
 Symbol list=get_thm(selection)->f;
 Theorem back=exact_value(four_color_finitary_fact(s,"local-table-map",list,name));
 return chain(chain(chain(equation,mapper),updated),proof_symm(back));
}

static Theorem local_site_word(const LocalScore *v,Symbol row,Symbol index,bool incoming){
 return normalize_site_table(v->s,opened(row,index,v->data),v->rules,incoming);
}

static Theorem local_site_arity(const LocalScore *v,Symbol g){
 DefinitionState *s=v->s;Symbol map=v->map,a=v->anchor,two=v->ordinal.raw[2],four=v->ordinal.ordinal[4];
 Theorem geometry=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->minimal),logic_weaken(g,v->live)));
 Theorem large=use(four_color_finitary_fact(s,"map-spoke-face-arity",map,a),geometry);
 large=fol_align_conclusion(large,set_in(four,v->n));
 Theorem ord=logic_and_left(fol_rewrite(logic_weaken(g,v->number),opened(v->arithmetic.natural,v->n,v->n)));
 Symbol ordinal=require_ordinal(s);
 Theorem transitive=logic_and_left(fol_rewrite(ord,opened(ordinal,v->n,v->n)));
 transitive=fol_align_conclusion(transitive,set_subset(set_bigunion(v->n),v->n));
 Theorem small=logic_from_truth(g,four_color_ordinal_literal_member(s,2,4));
 small=fol_rewrite_reverse(small,proof_congruence(sets.In,v->ordinal.literal[2],proof_refl(four)));
 return set_theory_transitive_member(v->n,four,two,transitive,large,small);
}

static LocalSiteScore local_site_score(const LocalScore *v,unsigned i,Theorem member){
 DefinitionState *s=v->s;Symbol g=get_thm(member)->x,b=context.Bvar0,site=local_score_site(v,i),row=v->ordinal.raw[i];
 Symbol dart=term(v->at,unary(v->list,term(v->cycle,v->map,v->anchor)),site);
 Symbol in=term(v->out,v->map,term(v->at,unary(v->edge,v->map),dart)),out=term(v->out,v->map,dart);
 Symbol raw=term(v->read,v->scores,site),normalized=unary(v->to_int,raw);
 Symbol target_list=term(v->target_row,row,v->data),source_list=term(v->source_row,row,v->data);
 LocalSiteScore info={.site=site,.incoming=in,.outgoing=out,.upper=term(v->count,target_list,v->obs),.value=normalized,
  .sword=source_list,.tword=target_list};
 Theorem dimensions=bool_implications_conjoin(logic_weaken(g,v->live),bool_implications_conjoin(logic_weaken(g,v->site_floor),member));
 Theorem valid=logic_weaken(g,v->valid),minimal=logic_weaken(g,v->minimal);
 Theorem incoming=use(four_color_finitary_fact(s,"map-discharge-target-table-bound",v->where,site),
  bool_implications_conjoin(bool_implications_conjoin(valid,minimal),dimensions));
 Theorem outgoing=use(four_color_finitary_fact(s,"map-discharge-source-table",v->where,site),
  bool_implications_conjoin(valid,dimensions));
 Theorem h=logic_weaken(g,v->arity);
 Theorem source=under(g,local_site_word(v,v->source_row,row,false)),target=under(g,local_site_word(v,v->target_row,row,true));
 Symbol lp=term(v->table,term(v->source,ctx_lift(v->rules),b),score_pair(b,ctx_lift(site)));
 Symbol rp=term(v->table,term(v->target,ctx_lift(v->rules),b),score_pair(b,ctx_lift(site)));
 Theorem source_arity=fol_object_congruence(h,lp),target_arity=fol_object_congruence(h,rp);
 source_arity=fol_align_conclusion(source_arity,eq_value(view(get_thm(source)->y,equality_axioms.Eq).y,
  term(v->table,term(v->source,v->rules,v->n),score_pair(v->n,site))));
 target_arity=fol_align_conclusion(target_arity,eq_value(view(get_thm(target)->y,equality_axioms.Eq).y,
  term(v->table,term(v->target,v->rules,v->n),score_pair(v->n,site))));
 source=logic_eq_transitive(source,source_arity);
 target=logic_eq_transitive(target,target_arity);
 Symbol counted=term(v->count,b,ctx_lift(v->obs));
 info.source_eq=logic_eq_transitive(fol_object_congruence(source,counted),logic_eq_symmetry(outgoing));
 info.target_eq=fol_object_congruence(target,counted);
 incoming=discharge_move(incoming,logic_eq_symmetry(info.target_eq),set_subset(ctx_lift(in),b));
 info.in_nat=logic_from_truth(g,four_color_finitary_fact(s,"map-discharge-outgoing-natural",v->map,term(v->at,unary(v->edge,v->map),dart)));
 info.out_nat=logic_from_truth(g,four_color_finitary_fact(s,"map-discharge-outgoing-natural",v->map,dart));
 info.upper_nat=local_score_type(v,target_list,g);
 info.upper_le=score_subset_le(&v->arithmetic,in,info.upper,info.in_nat,info.upper_nat,incoming);

 Theorem value=use(four_color_finitary_fact(s,"map-discharge-score-position",v->where,site),bool_implications_conjoin(logic_weaken(g,v->live),member));
 Theorem signed_read=logic_and_right(value);
 Theorem opened_score=under(g,opened(v->score,v->map,dart));
 signed_read=logic_eq_transitive(signed_read,opened_score);
 Theorem integer=logic_from_truth(g,discharge_template_at(v->integer_sub,in,out));
 Theorem no_cast=use(discharge_template_at(v->int_identity,term(v->arithmetic.difference,in,out),Y),integer);
 info.read_value=logic_eq_transitive(fol_object_congruence(signed_read,unary(v->to_int,b)),no_cast);
 info.read_value=fol_align_conclusion(info.read_value,eq_value(normalized,term(v->arithmetic.difference,in,out)));
 return info;
}

static Theorem local_table_append_count(const LocalScore *v,Symbol left,Symbol right,Symbol g){
 Theorem eq=four_color_finitary_fact(v->s,"local-fit-count-concat",score_pair(left,right),v->obs);
 Symbol a=term(v->count,left,v->obs),b=term(v->count,right,v->obs);
 Symbol cat=term(v->count,term(v->cat,left,right),v->obs);
 Symbol expected=eq_value(cat,term(v->arithmetic.native,a,b));
 FolFold expose;fol_unfold_begin(&expose,v->count);
 Theorem result=fol_align_conclusion(logic_from_truth(g,eq),expected);
 fol_fold_end(&expose);return result;
}
static Theorem local_table_count_index(Symbol op,Symbol data,Theorem size){
 /* Form the congruence on generic arguments. Specialization preserves the
  * native field expression, including its projection aliases. */
 Symbol first=score_p0(X),second=score_p1(X),condition=eq_value(first,second);
 Theorem transport=fol_object_congruence(logic_assume(condition),term(op,context.Bvar0,ctx_lift(Y)));
 transport=fol_align_conclusion(transport,eq_value(term(op,first,Y),term(op,second,Y)));
 ThmBody sizes=view(get_thm(size)->y,equality_axioms.Eq);
 Theorem template=logic_close(logic_curry(logic_weaken(both(boolean.True,condition),transport)));
 Theorem instance=proof_equation(proof_template_instantiate(proof_equation(template),score_pair(sizes.x,sizes.y),data));
 return use(instance,size);
}
static Theorem local_table_count(const LocalScore *v,bool incoming,Theorem size,bool two){
 DefinitionState *s=v->s;
 Symbol g=get_thm(size)->x,b=context.Bvar0,z=boolean.False,one=v->ordinal.raw[1],
  cat=v->cat,count=v->count,op=incoming?v->target_fold:v->source_fold,row=incoming?v->target_row:v->source_row;
 Symbol wrapper=four_color_local_bound_require(s,incoming?LB_TARGETS:LB_SOURCES);
 Symbol item0=term(row,z,v->data),item1=term(row,one,v->data),a=term(count,item0,v->obs),d=term(count,item1,v->obs);
 Symbol previous=term(op,one,v->data);
 Theorem begin=four_color_natural_fold_zero(s,term(op,z,v->data));
 Theorem step0=catalog_apply_step(v->step[incoming],v->ordinal.fixed[0],z,v->data,op,row,cat);
 step0=chain(step0,proof_congruence(cat,begin,proof_refl(item0)));
 Theorem zero=logic_from_truth(g,four_color_finitary_fact(s,"local-fit-count-empty",X,v->obs));
 FolFold expose;fol_unfold_begin(&expose,count);
 zero=fol_align_conclusion(zero,eq_value(term(count,z,v->obs),z));
 fol_fold_end(&expose);
 Theorem first=local_table_append_count(v,z,item0,g);
 first=discharge_move(first,zero,eq_value(ctx_lift(term(count,term(cat,z,item0),v->obs)),term(v->arithmetic.native,b,ctx_lift(a))));
 Theorem nz=logic_from_truth(g,v->ordinal.typed[0]),na=local_score_type(v,item0,g);
 Theorem add=score_arithmetic_sum(&v->arithmetic,z,a,nz,na);
 Theorem to_int=use(discharge_template_at(v->integer_natural,a,Y),na);
 Theorem cast=use(discharge_template_at(v->int_identity,a,Y),to_int);
 Theorem clear=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"int-add-zero-left"),a,Y));
 first=logic_eq_transitive(logic_eq_transitive(first,add),logic_eq_transitive(clear,cast));
 first=logic_eq_transitive(under(g,proof_congruence(count,step0,proof_refl(v->obs))),first);
 Theorem definition=opened(wrapper,v->data,v->data);
 Theorem from=under(g,definition);
 Theorem extent=local_table_count_index(op,v->data,size);
 Symbol width=two?v->ordinal.raw[2]:one;
 extent=fol_align_conclusion(extent,eq_value(get_thm(definition)->f,term(op,width,v->data)));
 from=logic_eq_transitive(from,extent);
 from=fol_object_congruence(from,term(count,b,ctx_lift(v->obs)));
 if(!two)return logic_eq_transitive(from,first);
 Theorem step1=catalog_apply_step(v->step[incoming],v->ordinal.fixed[1],one,v->data,op,row,cat);
 Theorem show=logic_eq_transitive(from,under(g,proof_congruence(count,step1,proof_refl(v->obs))));
 Theorem pair_count=local_table_append_count(v,previous,item1,g);
 Symbol left=term(count,term(cat,previous,item1),v->obs);
 pair_count=discharge_move(pair_count,first,eq_value(ctx_lift(left),term(v->arithmetic.native,b,ctx_lift(d))));
 Theorem nd=local_score_type(v,item1,g);
 return logic_eq_transitive(logic_eq_transitive(show,pair_count),score_arithmetic_sum(&v->arithmetic,a,d,na,nd));
}

static Theorem local_score_selected(const LocalScore *v,Symbol g,Theorem size,Symbol a,Symbol b,bool two){
 Symbol next=term(v->arithmetic.add,a,b);
 Theorem plain=fol_object_congruence(size,eq_value(context.Bvar0,ctx_lift(v->ordinal.raw[2])));
 unsigned num=two?2:1;
 Theorem raw=proof_congruence(equality_axioms.Eq,v->ordinal.literal[num],v->ordinal.literal[2]);
 raw=chain(raw,four_color_ordinal_literal_equal(v->s,num,2));
 plain=logic_eq_transitive(plain,under(g,raw));
 Theorem yes=fol_object_congruence(plain,ite(context.Bvar0,ctx_lift(next),ctx_lift(a)));
 return logic_eq_transitive(yes,under(g,two?ite_true(next,a):ite_false(next,a)));
}

static Theorem local_score_group(const LocalScore *v,Theorem size,bool two){
 DefinitionState *s=v->s;const ScoreArithmetic *a=&v->arithmetic;
 Symbol g=get_thm(size)->x,b=context.Bvar0,add=a->add;
 Symbol p=local_score_field(v->data,3),q=local_score_field(v->data,4);
 Symbol positive=unary(a->normal,p),negative=unary(a->normal,q);
 Symbol second=local_score_site(v,1);
 Theorem sites=logic_weaken(g,v->slots);
 Theorem member1=logic_and_left(logic_and_right(sites));
 Theorem member2=two?fol_apply_bounded(logic_and_right(logic_and_right(sites)),size,NULL):0;
 LocalSiteScore x=local_site_score(v,0,member1),y={0};
 Symbol I=x.incoming,O=x.outgoing,U=x.upper;
 Theorem out_natural=x.out_nat,upper_natural=x.upper_nat,upper=x.upper_le;
 Theorem upper_count=local_table_count(v,true,size,two),out_count=local_table_count(v,false,size,two);
 Theorem source=x.source_eq,read=x.read_value;
 Symbol second_value=unary(v->to_int,term(v->read,v->scores,second));
 if(two){
  y=local_site_score(v,1,member2);
  I=term(add,x.incoming,y.incoming);O=term(add,x.outgoing,y.outgoing);U=term(add,x.upper,y.upper);
  out_natural=score_sum_natural(a,x.outgoing,y.outgoing,x.out_nat,y.out_nat);
  upper_natural=score_sum_natural(a,x.upper,y.upper,x.upper_nat,y.upper_nat);
  Theorem sum=integer_le_add(s,x.incoming,x.upper,y.incoming,y.upper);
  upper=use(sum,bool_implications_conjoin(x.upper_le,y.upper_le));
  source=fol_object_congruence(x.source_eq,term(add,b,ctx_lift(term(v->count,y.sword,v->obs))));
  Theorem move=fol_object_congruence(y.source_eq,term(add,ctx_lift(x.outgoing),b));
  source=logic_eq_transitive(source,move);
  Symbol xdiff=term(a->difference,x.incoming,x.outgoing),ydiff=term(a->difference,y.incoming,y.outgoing);
  read=logic_eq_transitive(fol_object_congruence(x.read_value,term(add,b,ctx_lift(y.value))),
   fol_object_congruence(y.read_value,term(add,ctx_lift(xdiff),b)));
  read=logic_eq_transitive(read,under(g,integer_additive_equation(s,term(add,xdiff,ydiff),term(a->difference,I,O))));
 }
 out_count=logic_eq_transitive(out_count,source);
 Symbol T=unary(v->targets,v->data),S=unary(v->sources,v->data);
 Theorem counts=proof_congruence(a->native,opened(v->count,T,v->obs),proof_refl(q));
 Theorem sources=proof_congruence(a->native,opened(v->count,S,v->obs),proof_refl(p));
 Theorem inline_counts=proof_diagonal_congruence(boolean.Not,proof_congruence(a->lt,sources,counts));
 Theorem compare=fol_rewrite_reverse(logic_weaken(g,v->local),inline_counts);
 Symbol rhs=term(a->native,term(v->count,S,v->obs),p),lhs=term(a->native,U,q);
 compare=discharge_move(compare,upper_count,unary(boolean.Not,term(a->lt,ctx_lift(rhs),term(a->native,b,ctx_lift(q)))));
 compare=discharge_move(compare,out_count,unary(boolean.Not,term(a->lt,term(a->native,b,ctx_lift(p)),ctx_lift(lhs))));
 Symbol left=term(add,U,negative),right=term(add,O,positive),low=term(add,I,negative);
 Theorem npos=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"to-nat-closed"),p,Y));
 Theorem nneg=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"to-nat-closed"),q,Y));
 Theorem left_eq=use(four_color_add_natural(s,U,q),upper_natural);
 Theorem right_eq=use(four_color_add_natural(s,O,p),out_natural);
 compare=discharge_move(compare,left_eq,unary(boolean.Not,term(a->lt,ctx_lift(term(a->native,O,p)),b)));
 compare=discharge_move(compare,right_eq,unary(boolean.Not,term(a->lt,b,ctx_lift(left))));
 Theorem nice_left=score_sum_natural(a,U,negative,upper_natural,nneg);
 Theorem nice_right=score_sum_natural(a,O,positive,out_natural,npos);
 compare=score_natural_comparison(a,left,right,nice_left,nice_right,compare);
 Theorem lower=fol_rewrite_reverse(upper,integer_le_translate(s,I,U,negative));
 Symbol endpoints[]={low,left,right};Theorem steps[]={lower,compare};
 Theorem bound=integer_le_chain_many(s,2,endpoints,steps);
 bound=score_cancel_difference(a,bound,I,O,positive,negative);
 Theorem score=logic_eq_transitive(local_score_selected(v,g,size,x.value,second_value,two),read);
 Symbol limit=term(a->difference,positive,negative);
 bound=discharge_move(bound,logic_eq_symmetry(score),term(a->le,b,ctx_lift(limit)));
 return bound;
}

static Theorem discharge_local_map_score(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-source-table","map-discharge-target-table-bound","map-discharge-score-position",
  "map-discharge-outgoing-natural","map-degree-observations-width","map-spoke-face-arity","local-fit-count-natural",
  "local-fit-count-concat","local-fit-count-empty","local-table-map","discharge-align-normalized","discharge-source-normalized",
  "discharge-target-normalized","part-fit-rows"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 (void)four_color_add_natural(s,X,Y);
 (void)arithmetic_template(s,"to-nat-closed");(void)arithmetic_template(s,"int-add-zero-left");
 LocalScore v={.s=s,.data=X,.where=Y,.list=require_to_list(s),.at=require_graph_apply(s),.read=four_color_structure_require(s,SC_AT),
  .len=require_list_length(s),.cycle=require_map_face_cycle(s),.orbit=require_map_face_orbit(s),.card=require_nat_cardinality(s),
  .out=require_map_discharge_outgoing(s),.score=require_map_discharge_score(s),.edge=require_map_edge(s),
  .integer=require_integer(s),.to_int=require_to_int(s),
  .source=four_color_discharge_require(s,DR_SOURCE),.target=four_color_discharge_require(s,DR_TARGET),
  .source_fold=four_color_local_bound_require(s,LB_SITE_S_ALL),.target_fold=four_color_local_bound_require(s,LB_SITE_T_ALL),
  .source_row=four_color_local_bound_require(s,LB_SITE_S_ROW),.target_row=four_color_local_bound_require(s,LB_SITE_T_ROW),
  .count=require_local_pattern_count(s),.cat=require_list_concat(s),.table=four_color_local_bound_require(s,LB_TABLE),
  .map_list=require_list_map(s),.decode=four_color_discharge_require(s,DR_BOX),.instance=four_color_local_bound_require(s,LB_INSTANCE),
  .integer_sub=arithmetic_template(s,"int-sub-closed"),.integer_natural=arithmetic_template(s,"int-natural"),
  .int_identity=arithmetic_template(s,"to-int-identity")};
 ScoreArithmetic *a=&v.arithmetic;
 *a=(ScoreArithmetic){.s=s,.natural=require_natural(s),.normal=require_to_nat(s),.add=require_integer_add(s),
  .native=four_color_structure_require(s,SC_ADD),.difference=require_integer_sub(s),.le=require_integer_le(s),
  .lt=four_color_structure_require(s,SC_LT),.neg=require_integer_neg(s),.identity=arithmetic_template(s,"to-nat-identity"),
  .interval=arithmetic_template(s,"natural-add-interval"),.int_less=arithmetic_template(s,"int-less-natural"),
  .irreflexive=discharge_set_template(s,"membership-irreflexive")};
 DischargeOrdinals *o=&v.ordinal;
 *o=(DischargeOrdinals){.s=s,.native=a->native,.integer=a->add,.normal=a->normal,.natural=a->natural,
  .next=require_natural_successor(s),.succ=require_successor(s),.identity=a->identity};
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  obs=require_map_degree_observations(s),scores=require_map_discharge_scores(s),fit=four_color_parts_require(s,PT_FIT),
  sym=four_color_discharge_require(s,DR_SYM),plan=four_color_local_bound_require(s,LB_FIT_COUNT),
  align=four_color_local_bound_require(s,LB_ALIGN),src=four_color_local_bound_require(s,LB_SOURCES),tgt=four_color_local_bound_require(s,LB_TARGETS);
 v.sources=src;v.targets=tgt;
 FolOperator ops[]={{v.list,0,1},{v.at,0,2},{v.read,0,2},{v.len,0,1},{v.cycle,0,2},{v.orbit,0,2},{v.card,0,1},
  {v.out,0,2},{v.score,0,2},{v.edge,0,1},{v.integer,0,1},{v.to_int,0,1},{v.source,0,2},{v.target,0,2},
  {v.source_row,0,2},{v.target_row,0,2},{v.source_fold,0,2},{v.target_fold,0,2},{v.count,0,2},{v.cat,0,2},
  {v.table,0,2},{v.decode,0,1},{v.instance,0,2},{a->natural,0,1},{a->normal,0,1},{a->native,0,2},
  {a->add,0,2},{a->difference,0,2},{a->lt,0,2},{a->le,0,2},{o->next,0,1},{o->succ,0,1},{require_ordinal(s),0,1},
  {valid,0,1},{minimal,0,1},{darts,0,1},{obs,0,2},{scores,0,2},{fit,0,2},{sym,0,1},{plan,0,2},{align,0,2},
  {src,0,1},{tgt,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops+1];fol_operators_begin(scopes,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(scopes+sizeof ops/sizeof *ops,v.map_list);
 discharge_ordinals(o,4);
 v.map=score_p0(Y);v.anchor=score_p1(Y);v.face=term(v.orbit,v.map,v.anchor);v.n=unary(v.card,v.face);
 v.hub=score_p0(X);v.sites=four_color_local_bound_site_list(s,X);
 Symbol info=score_pair(v.anchor,v.n);
 v.obs=term(obs,v.map,info);v.scores=term(scores,v.map,info);
 v.rules=unary(sym,require_discharge_base_rules(s));
 v.step[0]=catalog_fold_step(s,v.source_fold,v.source_row,v.cat);
 v.step[1]=catalog_fold_step(s,v.target_fold,v.target_row,v.cat);

 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,b=context.Bvar0;
 Theorem input=logic_assume(g),geometry=logic_and_left(input),tail=logic_and_right(input);
 v.valid=logic_and_left(geometry);
 geometry=logic_and_right(geometry);v.minimal=logic_and_left(geometry);
 geometry=logic_and_right(geometry);v.live=logic_and_left(geometry);v.arity=logic_and_right(geometry);
 v.slots=logic_and_left(tail);tail=logic_and_right(tail);v.fit=logic_and_left(tail);
 v.number=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",v.face,Y));
 v.site_floor=local_site_arity(&v,g);
 Theorem known=fol_rewrite(logic_and_right(tail),opened(v.instance,X,v.obs));
 Theorem width=use(four_color_finitary_fact(s,"map-degree-observations-width",v.map,info),v.number);
 Symbol half=term(a->native,b,b),four=term(a->native,half,half),five=term(a->native,b,four);
 width=discharge_move(width,logic_eq_symmetry(v.arity),eq_value(ctx_lift(unary(v.len,v.obs)),five));
 v.local=fol_apply_bounded(known,bool_implications_conjoin(width,v.fit),NULL);

 Theorem options=logic_and_left(v.slots);
 ThmBody lengths=view(get_thm(options)->y,boolean.Or);
 Symbol one=both(g,lengths.x),two=both(g,lengths.y);
 Theorem single=local_score_group(&v,logic_and_right(logic_assume(one)),false);
 Theorem pair=local_score_group(&v,logic_and_right(logic_assume(two)),true);
 Theorem result=logic_or_cases(options,fol_align_conclusion(single,goal.y),fol_align_conclusion(pair,goal.y));
 fol_operators_end(scopes,sizeof ops/sizeof *ops+1);return result;
}
