typedef struct {
 DefinitionState *s;
 Symbol len,read,normal,natural,lt,sub,obs,orbit,arity,out,count,fit,decode,table,source,site;
 Theorem site_normal;
 Symbol instance,map_instance,map_conclusion,source_table,fit_count;
} UniformSource;

static Symbol uniform_field(Symbol data,unsigned index){
 while(index--)data=score_p1(data);
 return score_p0(data);
}

static Theorem uniform_case_row(const UniformSource *v,unsigned family,Symbol length,Symbol index,
                                Theorem natural,Theorem bounded,Theorem checked){
 DefinitionState *s=v->s;
 Symbol fold=require_natural_and_fold(s),op=four_color_uniform_bound_require(s,family),
   row=four_color_uniform_bound_require(s,family-1),body=term(row,context.Bvar0,ctx_lift(X));
 Theorem raw=four_color_raw_bounded_conjunction(s,op,length,X,length,body,natural);
 checked=fol_eq_rewrite_bounded(checked,raw,NULL);
 Theorem rule=use(list_truth(s,"natural-and-fold-member",score_pair(length,index),body),
   bool_implications_conjoin(natural,bounded));
 Theorem value=fol_apply_bounded(rule,fol_align_conclusion(checked,term(fold,length,body)),NULL);
 return fol_rewrite(fol_rewrite(value,fol_value(index,body)),opened(row,index,X));
}

static Theorem source_comparison_round(const UniformSource *v,Symbol proposition){
 ThmBody less=view(view(proposition,boolean.Not).x,v->lt);
 return round_discharge_definition(proof_diagonal_congruence(boolean.Not,opened(v->lt,less.x,less.y)));
}

static Theorem uniform_source_instance(const UniformSource *v,Symbol data,Symbol where,Symbol obs,
                                       Theorem scoped,Theorem eligible){
 DefinitionState *s=v->s;
 Theorem map=opened(v->map_instance,data,where),bound=opened(v->instance,data,obs);
 ThmBody point=view(get_thm(map)->f,boolean.Impl),test=view(get_thm(bound)->f,boolean.Impl);
 ThmBody fit_guard=view(test.x,boolean.And),fit=view(fit_guard.y,v->fit);
 Theorem rows=exact_value(four_color_finitary_fact(s,"part-fit-rows",fit.x,fit.y));
 Theorem rounded_fit=round_discharge_definition(proof_congruence(boolean.And,proof_refl(fit_guard.x),rows));
 Theorem rounded_bound=hubcap_implication_round(bound,rounded_fit,source_comparison_round(v,test.y));
 Theorem rounded_map=hubcap_implication_round(map,logic_proposition(point.x),rounded_bound);
 Theorem cell=hubcap_scope_instance(scoped,where,rounded_map);
 cell=fol_apply_bounded(fol_rewrite(cell,map),eligible,NULL);
 return fol_rewrite(cell,bound);
}

static Theorem uniform_source_supported(const UniformSource *v,Symbol map,Symbol dart,Symbol n,
                                        Theorem minimal,Theorem live,Theorem number,Theorem check,
                                        Theorem local,Theorem safe,Theorem interval,Symbol goal){
 DefinitionState *s=v->s;
 Symbol g=get_thm(check)->x,b=context.Bvar0,lo=unary(v->normal,uniform_field(X,0)),
   cases=uniform_field(X,3),length=unary(v->len,cases),index=term(v->sub,n,lo);
 Theorem selected=use(four_color_finitary_fact(s,"uniform-source-case-index",X,n),
   bool_implications_conjoin(check,bool_implications_conjoin(number,interval)));
 Theorem bounded=logic_and_left(selected);
 Theorem len_nat=logic_from_truth(g,list_truth(s,"list-length-natural",cases,Y));
 Theorem header=fol_rewrite(check,opened(four_color_uniform_bound_require(s,UB_CHECK),X,X));
 Theorem case_checks=logic_and_right(logic_and_right(logic_and_right(header)));
 Theorem row=uniform_case_row(v,UB_CASE_ALL,length,index,len_nat,bounded,case_checks);
 Theorem conclusion=uniform_case_row(v,UB_LOCAL_ALL,length,index,len_nat,bounded,local);
 Theorem exclusion=uniform_case_row(v,UB_SAFE_ALL,length,index,len_nat,bounded,safe);
 Symbol c=term(v->read,cases,index),source_case=score_p0(c),part=uniform_field(source_case,1),
   hub=unary(v->normal,uniform_field(source_case,0)),box=unary(v->decode,part);
 Theorem case_arity=weighted_eq_chain(logic_and_left(row),logic_and_right(selected));
 Theorem tail=logic_and_right(row),budget=logic_and_left(tail),initial=logic_and_left(logic_and_right(tail));
 Theorem proposal=logic_and_right(logic_and_right(tail));
 Theorem inspected=fol_rewrite(proposal,opened(four_color_source_bound_require(s,SB_CHECK),c,c));
 Theorem part_size=logic_and_right(logic_and_right(logic_and_left(inspected)));
 part_size=weighted_eq_chain(part_size,case_arity);

 Theorem valid=use(four_color_finitary_fact(s,"embedding-dart-valid",map,dart),live);
 Theorem anchor=use(four_color_finitary_fact(s,"map-discharge-source-at-anchor",map,dart),
   bool_implications_conjoin(valid,bool_implications_conjoin(minimal,live)));
 Theorem anchor_live=logic_and_left(anchor),size=logic_and_left(logic_and_right(anchor));
 Theorem outgoing=logic_and_right(logic_and_right(anchor));
 Symbol a=view(get_thm(anchor_live)->y,sets.In).x,where=score_pair(map,a),
   arbor=view(get_thm(size)->y,equality_axioms.Eq).x;
 Theorem anchor_size=weighted_eq_chain(size,logic_eq_symmetry(case_arity));
 Theorem part_arity=weighted_eq_chain(part_size,logic_eq_symmetry(size));
 Theorem fitting=use(four_color_finitary_fact(s,"map-initial-part-fits",part,where),
   bool_implications_conjoin(minimal,bool_implications_conjoin(anchor_live,bool_implications_conjoin(part_arity,initial))));
 Symbol fit_arg=score_pair(map,score_pair(a,arbor));
 Symbol exact=require_part_map_exact_fit(s),part_fit=require_part_map_fit(s);
 fitting=fol_rewrite(fitting,opened(exact,box,fit_arg));
 fitting=logic_and_right(fitting);
 fitting=logic_and_right(fol_rewrite(fitting,opened(part_fit,box,fit_arg)));
 Symbol fit_body=term(v->fit,ctx_lift(box),term(v->obs,ctx_lift(map),score_pair(ctx_lift(a),b)));
 fitting=discharge_move(fitting,anchor_size,fit_body);
 Symbol observations=term(v->obs,map,score_pair(a,hub));

 Theorem hub_number=discharge_move(number,logic_eq_symmetry(case_arity),unary(v->natural,b));
 Theorem width=use(four_color_finitary_fact(s,"map-degree-observations-width",map,score_pair(a,hub)),hub_number);

 Theorem scoped=fol_apply_bounded(fol_rewrite(conclusion,opened(v->map_conclusion,c,c)),exclusion,NULL);
 Theorem bound=uniform_source_instance(v,c,where,observations,scoped,
   bool_implications_conjoin(minimal,bool_implications_conjoin(anchor_live,anchor_size)));
 bound=fol_apply_bounded(bound,bool_implications_conjoin(width,fitting),NULL);

 Symbol rules=unary(four_color_discharge_require(s,DR_SYM),require_discharge_base_rules(s));
 Symbol boxes=term(v->table,term(v->source,ctx_lift(rules),b),score_pair(b,ctx_lift(v->site)));
 Symbol obs=term(v->obs,ctx_lift(map),score_pair(ctx_lift(a),b)),value=term(v->out,map,dart);
 outgoing=discharge_move(outgoing,logic_eq_symmetry(case_arity),eq_value(ctx_lift(value),term(v->count,boxes,obs)));
 Symbol table=unary(v->source_table,c);
 Theorem normalized=normalize_site_table(s,opened(v->source_table,c,c),rules,false);
 ThmBody computed=view(get_thm(normalized)->f,v->table),env=view(computed.y,boolean.Pair);
 Theorem same_site=proof_congruence(boolean.Pair,proof_refl(env.x),v->site_normal);
 normalized=chain(normalized,proof_congruence(v->table,proof_refl(computed.x),same_site));
 Theorem same_table=proof_congruence(v->count,proof_symm(normalized),proof_refl(observations));
 outgoing=weighted_eq_chain(outgoing,under(g,same_table));
 Theorem counted=opened(v->count,table,observations);
 outgoing=weighted_eq_chain(outgoing,under(g,counted));
 Symbol limit=view(view(get_thm(bound)->y,boolean.Not).x,v->lt).x;
 bound=discharge_move(bound,logic_eq_symmetry(outgoing),unary(boolean.Not,term(v->lt,ctx_lift(limit),b)));
 bound=discharge_move(bound,budget,unary(boolean.Not,term(v->lt,b,ctx_lift(value))));
 return fol_align_conclusion(bound,goal);
}

static Theorem uniform_source_outside(const UniformSource *v,Symbol map,Symbol dart,Symbol goal,
                                      Theorem live,Theorem minimal,Theorem support,Theorem outside){
 DefinitionState *s=v->s;
 Symbol z=boolean.False,g=get_thm(outside)->x,b=context.Bvar0;
 Theorem zero=use(four_color_finitary_fact(s,"uniform-source-unsupported",X,score_pair(map,dart)),
   bool_implications_conjoin(bool_implications_conjoin(minimal,live),bool_implications_conjoin(support,outside)));
 Symbol limit=view(view(goal,boolean.Not).x,v->lt).x;
 Theorem test=opened(v->lt,limit,z);
 Theorem zero_normal=four_color_structural_law(s,"nat-normal-zero",unary(v->normal,z),z);
 Theorem no=proof_congruence(sets.In,proof_refl(limit),zero_normal);
 test=chain(test,chain(no,set_empty(limit)));
 test=chain(proof_diagonal_congruence(boolean.Not,test),bool_evaluate(unary(boolean.Not,z)));
 Theorem bound=logic_from_truth(g,proof_symm(test));
 return discharge_move(bound,logic_eq_symmetry(zero),unary(boolean.Not,term(v->lt,ctx_lift(limit),b)));
}

static Theorem uniform_source_coverage(DefinitionState *s,Symbol target){
 const char *deps[]={"uniform-source-case-index","uniform-source-unsupported","map-discharge-source-at-anchor",
   "embedding-dart-valid","map-initial-part-fits","map-degree-observations-width","part-fit-rows",
   "local-table-map","discharge-source-normalized","discharge-align-normalized"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_truth(s,"natural-and-fold-member",X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Symbol premise=four_color_uniform_bound_require(s,UB_PREMISE),conclusion=four_color_uniform_bound_require(s,UB_CONCLUSION),
   instance=four_color_uniform_bound_require(s,UB_INSTANCE),check=four_color_uniform_bound_require(s,UB_CHECK),
   minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),next=require_natural_successor(s),
   add=four_color_structure_require(s,SC_ADD),sym=four_color_discharge_require(s,DR_SYM);
 UniformSource v={.s=s,.len=require_list_length(s),.read=four_color_structure_require(s,SC_AT),
   .normal=require_to_nat(s),.natural=require_natural(s),.lt=four_color_structure_require(s,SC_LT),
   .sub=four_color_structure_require(s,SC_SUB),.obs=require_map_degree_observations(s),.orbit=require_map_face_orbit(s),
   .arity=require_nat_cardinality(s),.out=require_map_discharge_outgoing(s),.count=require_local_pattern_count(s),
   .fit=four_color_parts_require(s,PT_FIT),.decode=four_color_discharge_require(s,DR_BOX),
   .table=four_color_local_bound_require(s,LB_TABLE),.source=four_color_discharge_require(s,DR_SOURCE),
   .site=unary(next,unary(next,boolean.False)),.instance=four_color_source_bound_require(s,SB_INSTANCE),
   .map_instance=four_color_source_bound_require(s,SB_MAP_INSTANCE),.map_conclusion=four_color_source_bound_require(s,SB_MAP_CONCLUSION),
   .source_table=four_color_source_bound_require(s,SB_TABLE),.fit_count=four_color_local_bound_require(s,LB_FIT_COUNT)};
 Symbol rules=unary(sym,require_discharge_base_rules(s));
 Symbol next_x=unary(next,X),site_prev=unary(next,boolean.False);
 Theorem normal_successor=four_color_structural_law(s,"nat-normal-successor",unary(v.normal,next_x),next_x);
 v.site_normal=proof_equation(proof_template_instantiate(normal_successor,site_prev,Y));
 (void)fol_prove_constant(rules);
 (void)fol_prove_constant(v.site);
 FolOperator ops[]={{premise,0,1},{conclusion,0,1},{instance,0,2},{check,0,1},{minimal,0,1},{darts,0,1},
   {v.len,0,1},{v.read,0,2},{v.normal,0,1},{v.natural,0,1},{v.lt,0,2},{v.sub,0,2},{v.obs,0,2},
   {v.orbit,0,2},{v.arity,0,1},{v.out,0,2},{v.count,0,2},{v.fit,0,2},{v.decode,0,1},
   {v.table,0,2},{v.source,0,2},{v.instance,0,2},{v.map_instance,0,2},{v.map_conclusion,0,1},
   {v.source_table,0,1},{v.fit_count,0,2},{next,0,1},{add,0,2},{sym,0,1},
   {four_color_local_bound_require(s,LB_ALIGN),0,2},
   {require_is_finite_map(s),0,1},{require_map_face(s),0,1},{require_inverse(s),0,1},{require_graph_apply(s),0,2},
   {require_part_map_fit(s),0,2},{require_part_map_exact_fit(s),0,2},{require_natural_and_fold(s),2,2},
   {four_color_uniform_bound_require(s,UB_CASE_ALL),0,2},{four_color_uniform_bound_require(s,UB_CASE_ROW),0,2},
   {four_color_uniform_bound_require(s,UB_LOCAL_ALL),0,2},{four_color_uniform_bound_require(s,UB_LOCAL_ROW),0,2},
   {four_color_uniform_bound_require(s,UB_SAFE_ALL),0,2},{four_color_uniform_bound_require(s,UB_SAFE_ROW),0,2},
   {four_color_uniform_bound_require(s,UB_INITIAL_ALL),0,2},{four_color_uniform_bound_require(s,UB_SUPPORT),0,1},
   {four_color_source_bound_require(s,SB_CHECK),0,1},{four_color_guarded_bound_require(s,GB_SAFE_ALL),0,2}};
 FolFold folds[sizeof ops/sizeof *ops+1];
 fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 fol_fold_function_data_begin(folds+sizeof ops/sizeof *ops,require_list_map(s));
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem definition=opened(conclusion,X,X);
 ThmBody out=view(get_thm(definition)->f,boolean.Impl);
 Symbol witness=fol_witness(out.y,false),map=score_p0(witness),dart=score_p1(witness),orbit=term(v.orbit,map,dart);
 Theorem at=opened(instance,X,witness);
 ThmBody point=view(get_thm(at)->f,boolean.Impl);
 Symbol base=both(rule.x,out.x),g=both(base,point.x),n=unary(v.arity,orbit);
 Theorem given=fol_rewrite(logic_extract(g,rule.x),opened(premise,X,X));
 Theorem needs=logic_extract(g,point.x),safe=logic_extract(g,out.x);
 Symbol lo=unary(v.normal,uniform_field(X,0)),hi=unary(v.normal,uniform_field(X,1));
 Symbol inside=both(unary(boolean.Not,term(v.lt,n,lo)),term(v.lt,n,hi)),outside=unary(boolean.Not,inside);
 Symbol supported=both(g,inside),unsupported=both(g,outside);
 Theorem number=logic_from_truth(supported,cardinal_truth(s,"nat-cardinality-natural",orbit,Y));
 Theorem positive=uniform_source_supported(&v,map,dart,n,logic_weaken(supported,logic_and_left(needs)),
   logic_weaken(supported,logic_and_right(needs)),number,logic_weaken(supported,logic_and_left(given)),
   logic_weaken(supported,logic_and_right(given)),logic_weaken(supported,safe),logic_extract(supported,inside),point.y);
 Theorem header=fol_rewrite(logic_and_left(given),opened(check,X,X));
 Theorem support=logic_and_left(logic_and_right(logic_and_right(header)));
 Theorem negative=uniform_source_outside(&v,map,dart,point.y,logic_weaken(unsupported,logic_and_right(needs)),
   logic_weaken(unsupported,logic_and_left(needs)),logic_weaken(unsupported,support),logic_extract(unsupported,outside));
 Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(inside)));
 Theorem result=logic_or_cases(cases,positive,fol_align_conclusion(negative,point.y));
 Theorem rounded=hubcap_implication_round(at,logic_proposition(point.x),source_comparison_round(&v,point.y));
 Theorem all=hubcap_scope_all(out.y,witness,result,at,rounded);
 result=fol_align_conclusion(fol_rewrite_reverse(logic_curry(all),definition),rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
