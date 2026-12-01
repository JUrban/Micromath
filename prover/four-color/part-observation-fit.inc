static Theorem observed_row(const Part *p,Symbol box,Symbol word,Symbol i,Theorem all,Theorem member){
 Symbol op=require_part_observation_fit(p->s);
 Theorem scope=fol_rewrite(all,opened(op,box,word));
 return apply(fol_all_eliminate(scope,i),member);
}
static Theorem observed_fit(const Part *p,Symbol box,Symbol word,Symbol q,Theorem body){
 Theorem proof=fol_all_intro(q,body);
 return fol_rewrite_reverse(proof,opened(require_part_observation_fit(p->s),box,word));
}

static Theorem part_obs_equivalence(const Part *p,Symbol formula){
 DefinitionState *s=p->s;Symbol b=context.Bvar0;
 ThmBody target=view(formula,boolean.And),raw=view(target.x,boolean.Impl),guarded=view(target.y,boolean.Impl);
 Symbol fit=raw.x,padded=raw.y,eq_width=guarded.x;
 Symbol q=get_thm(opened(require_part_observation_fit(s),X,Y))->f,i=fol_witness(q,false);
 Symbol obs_bound=set_in(i,unary(p->len,Y)),h=both(fit,obs_bound);
 Theorem input=logic_and_left(logic_assume(h));
 Theorem test=then(input,four_color_finitary_fact(s,"part-fit-at",X,pair(Y,i)));
 Theorem result=observed_fit(p,X,Y,q,logic_curry(test));

 Theorem fold=kernel_eq(four_color_finitary_fact(s,"part-fit-rows",X,Y));
 q=get_thm(fold)->f;i=fol_witness(q,false);
 Symbol range_bound=set_in(i,unary(p->len,X)),g=both(eq_width,padded);
 h=both(g,range_bound);
 Theorem given=logic_and_left(logic_assume(h)),range_member=logic_and_right(logic_assume(h));
 Theorem observation_member=fol_eq_rewrite_bounded(range_member,
   fol_object_congruence(logic_and_left(given),set_in(ctx_lift(i),b)),NULL);
 Theorem direct=observed_row(p,X,Y,i,logic_and_right(given),observation_member);
 Theorem same=read_present(p,X,i,range_member);
 direct=fol_eq_rewrite_bounded(direct,fol_object_congruence(same,term(p->contains,b,ctx_lift(term(p->at,Y,i)))),NULL);
 Symbol row=four_color_parts_require(s,PT_FIT_ROW);
 direct=fol_rewrite_reverse(direct,opened(row,i,pair(X,Y)));
 Theorem rows=fol_all_intro(q,logic_curry(direct));
 Theorem reverse=fol_align_conclusion(fol_rewrite_reverse(rows,fold),fit);
 reverse=logic_curry(reverse);
 Theorem combined=bool_implications_conjoin(logic_from_truth(boolean.True,proof_equation(result)),
  logic_from_truth(boolean.True,proof_equation(reverse)));
 return logic_close(fol_align_conclusion(combined,formula));
}

static Theorem observation_transport(const Part *p,Theorem fact,Symbol box,Symbol i,Theorem read){
 Symbol b=context.Bvar0,range=term(p->read,box,i);
 return fol_eq_rewrite_bounded(fact,fol_object_congruence(read,term(p->contains,ctx_lift(range),b)),NULL);
}

static Theorem observation_outside(const Part *p,Symbol box,Symbol word,Symbol i,Theorem natural,Theorem outside){
 Symbol g=get_thm(outside)->x,b=context.Bvar0,lo=unary(p->len,box),value=term(p->at,word,i);
 Symbol normal=unary(p->norm,i),test=term(p->lt,normal,lo),universal=pair(boolean.False,boolean.False);
 Theorem endpoint=normalize(p,lo,length_natural(p,box,g)),coordinate=normalize(p,i,natural);
 Theorem condition=logic_eq_transitive(under(g,opened(p->lt,normal,lo)),logic_eq_congruence(sets.In,coordinate,endpoint));
 Theorem absent=fol_eq_rewrite_bounded(outside,fol_object_congruence(logic_eq_symmetry(condition),no(b)),NULL);
 Theorem choice=select_branch(absent,test,term(p->at,box,i),universal,false);
 Theorem padded=logic_eq_transitive(under(g,opened(p->read,box,i)),choice);
 Theorem feasible=logic_from_truth(g,four_color_finitary_fact(p->s,"part-fit-universal-range",X,value));
 return fol_eq_rewrite_bounded(feasible,fol_object_congruence(logic_eq_symmetry(padded),term(p->contains,b,ctx_lift(value))),NULL);
}

static Theorem part_obs_prefix(const Part *p,Symbol formula){
 DefinitionState *s=p->s;
 Symbol cat=require_list_concat(s),prefix=p0(Y),tail=p1(Y),word=term(cat,prefix,tail),op=require_part_observation_fit(s);
 FitConcat v={.part=p,.cat=cat,.add=require_integer_add(s),.at=require_graph_apply(s),.list=require_to_list(s)};
 Symbol both_lists[]={prefix,tail};
 ThmBody two=view(formula,boolean.And),remove=view(two.x,boolean.Impl),extend=view(two.y,boolean.Impl);
 Symbol q=get_thm(opened(op,X,prefix))->f,i=fol_witness(q,false);
 Symbol short_bound=set_in(i,unary(p->len,prefix)),g=remove.x,h=both(g,short_bound);
 Theorem local=logic_and_right(logic_assume(h));
 Theorem extended=list_concat_index(s,prefix,tail,i,local,false);
 Theorem test=observed_row(p,X,word,i,logic_and_left(logic_assume(h)),extended);
 Theorem entry=fit_concat_read(&v,both_lists,i,local,false);
 test=observation_transport(p,test,X,i,entry);
 Theorem shorter=observed_fit(p,X,prefix,q,logic_curry(test));

 q=get_thm(opened(op,X,word))->f;i=fol_witness(q,false);
 short_bound=set_in(i,unary(p->len,prefix));
 Symbol full_bound=set_in(i,unary(p->len,word)),short_test=term(op,X,prefix);
 g=extend.x;h=both(g,full_bound);
 Symbol yes=both(h,short_bound),no_branch=both(h,no(short_bound));
 Theorem original=logic_extract(yes,short_test),inside=logic_and_right(logic_assume(yes));
 test=observed_row(p,X,prefix,i,original,inside);
 entry=fit_concat_read(&v,both_lists,i,inside,false);
 Theorem inherited=observation_transport(p,test,X,i,logic_eq_symmetry(entry));
 Theorem valid_index=natural_index(p,word,i,logic_extract(no_branch,full_bound));
 Symbol box_bound=set_in(i,unary(p->len,X)),bad=both(no_branch,box_bound);
 Theorem inclusion=logic_and_right(logic_extract(bad,g));
 Theorem cannot=then(inclusion,proof_equation(set_subset_eliminate(i,unary(p->len,X),unary(p->len,prefix))));
 cannot=apply(cannot,logic_and_right(logic_assume(bad)));
 Theorem denial=logic_extract(bad,no(short_bound));
 Theorem impossible=logic_contradiction(cannot,denial,boolean.False);
 Theorem not_box=logic_curry(impossible);
 not_box=fol_rewrite(not_box,boolean_equation(term(boolean.Impl,box_bound,boolean.False),no(box_bound),1,&box_bound));
 Theorem vacuous=observation_outside(p,X,word,i,valid_index,not_box);
 Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(short_bound)));
 Theorem together=logic_or_cases(cases,inherited,vacuous);
 Theorem larger=observed_fit(p,X,word,q,logic_curry(together));
 Theorem result=bool_implications_conjoin(logic_from_truth(boolean.True,proof_equation(shorter)),
  logic_from_truth(boolean.True,proof_equation(larger)));
 return logic_close(fol_align_conclusion(result,formula));
}

static Theorem observation_fit_law(const Part *p,Symbol target,bool prefix){
 DefinitionState *s=p->s;
 const char *common[]={"to-nat-identity","to-nat-idempotent"};
 for(unsigned i=0;i<2;++i)(void)named(p,common[i],X,Y,true);
 (void)named(p,"nat-member",X,Y,false);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)four_color_finitary_fact(s,prefix?"part-fit-universal-range":"part-fit-at",X,Y);
 if(prefix){
  const char *deps[]={"list-concat-left-value","list-concat-length","list-concat-valid","to-list-identity"};
  for(unsigned i=0;i<4;++i)(void)list_truth(s,deps[i],X,Y);
 }else{
  (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
 }
 FolOperator ops[]={{p->at,0,2},{p->len,0,1},{p->norm,0,1},{p->nat,0,1},{p->lt,0,2},{p->read,0,2},
  {p->contains,0,2},{p->fit,0,2},{require_part_observation_fit(s),0,2},{require_list_concat(s),0,2},
  {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_integer_add(s),0,2},{four_color_parts_require(s,PT_FIT_ROW),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 Symbol formula=get_thm(opened(target,X,Y))->f;
 Theorem result=prefix?part_obs_prefix(p,formula):part_obs_equivalence(p,formula);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
