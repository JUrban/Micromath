static Theorem discharge_at_index(Symbol index,Symbol length,Symbol body){
 Theorem membership=set_select_membership(index,length,body);
 return chain(membership,proof_congruence(boolean.And,proof_refl(set_in(index,length)),fol_evaluate(index,body)));
}

static Theorem discharge_incoming_bound(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-outgoing-indices","map-discharge-converse-outgoing-site","map-discharge-converse-fit",
  "discharge-map-exact-fit-observations","part-fit-rows"};
 for(unsigned j=0;j<5;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)cardinal_natural_value(s,X);
 (void)cardinal_truth(s,"finite-subset",X,Y);
 (void)cardinal_truth(s,"finite-subset-cardinality",X,Y);
 Symbol out=require_map_discharge_outgoing(s),upper=require_map_discharge_incoming_upper(s),
  row=require_map_discharge_fit_row(s),converse=require_map_discharge_converse_row(s),
  at=require_graph_apply(s),read=four_color_structure_require(s,SC_AT),edge=require_map_edge(s),
  face=require_map_face(s),inverse=require_inverse(s),anchor=require_map_discharge_converse_anchor(s),
  valid=require_is_finite_map(s),darts=require_map_darts(s),minimal=require_map_minimal_counterexample(s),
  len=require_list_length(s),nat=require_natural(s),finite=require_finite(s),card=require_cardinality(s),
  exact=require_discharge_map_exact_fit(s),fit=four_color_parts_require(s,PT_FIT),
  has=four_color_parts_require(s,PT_CONTAINS),raw=require_map_discharge_raw_fit(s);
 FolOperator ops[]={{out,0,2},{upper,0,2},{row,0,2},{converse,0,2},{at,0,2},{read,0,2},{edge,0,1},
  {face,0,1},{inverse,0,1},{anchor,0,2},{valid,0,1},{darts,0,1},{minimal,0,1},{len,0,1},{nat,0,1},
  {finite,0,1},{card,0,1},{exact,0,2},{fit,0,2},{has,0,2},{raw,0,2},{require_select(s),2,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);

 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,back=unary(inverse,unary(face,X)),mate=term(at,unary(edge,X),Y);
 Symbol incoming=term(at,back,term(at,back,mate));
 Symbol rules=unary(four_color_discharge_require(s,DR_SYM),require_discharge_base_rules(s));
 Symbol length=unary(len,rules),source=term(boolean.Pair,X,incoming);
 Symbol source_data=term(boolean.Pair,rules,source);
 Theorem upper_count=opened(upper,X,Y);
 Symbol T=view(get_thm(upper_count)->f,card).x;
 ThmBody options=view(T,require_select(s));
 Symbol selected=term(row,b,ctx_lift(source_data)),candidate=options.y;
 Theorem width=fol_equal(length,options.x);
 Symbol S=set_select(length,selected),j=set_subset_witness(S,T);
 Symbol h=both(g,set_in(j,S)),part=term(read,rules,j);
 Theorem given=logic_weaken(h,logic_assume(g));
 Theorem place=use(four_color_finitary_fact(s,deps[1],X,Y),given);
 Theorem membership=fol_rewrite(logic_and_right(logic_assume(h)),discharge_at_index(j,length,selected));
 Theorem row_definition=opened(row,j,source_data);
 Theorem exact_definition=exact_value(four_color_finitary_fact(s,deps[3],part,source));
 ThmBody exact_test=view(get_thm(exact_definition)->f,boolean.And),pt=view(exact_test.y,fit);
 Theorem fit_rows=exact_value(four_color_finitary_fact(s,deps[4],pt.x,pt.y));
 Theorem rounded=chain(exact_definition,proof_congruence(boolean.And,proof_refl(exact_test.x),fit_rows));
 Theorem row_round=round_discharge_definition(chain(row_definition,rounded));
 Theorem fitting=fol_rewrite_reverse(logic_and_right(membership),row_round);
 fitting=fol_rewrite(fitting,row_definition);
 fitting=fol_align_conclusion(fitting,term(exact,part,source));
 Theorem prerequisites=bool_implications_conjoin(logic_and_left(given),
  bool_implications_conjoin(logic_and_left(logic_and_right(given)),bool_implications_conjoin(logic_and_left(place),fitting)));
 Theorem transported=use(four_color_finitary_fact(s,deps[2],part,source),prerequisites);
 Symbol actual_anchor=term(anchor,X,incoming),original_data=term(boolean.Pair,rules,term(boolean.Pair,X,actual_anchor));
 transported=fol_align_conclusion(transported,get_thm(opened(converse,j,original_data))->f);
 transported=fol_rewrite_reverse(transported,opened(converse,j,original_data));
 Symbol body=term(converse,ctx_lift(j),term(boolean.Pair,ctx_lift(rules),term(boolean.Pair,ctx_lift(X),b)));
 transported=fol_eq_rewrite_bounded(transported,fol_object_congruence(logic_and_right(place),body),NULL);
 Symbol rounded_row=get_thm(fol_value(j,candidate))->f;
 ThmBody native=view(rounded_row,converse);
 FolFold alias;fol_unfold_begin(&alias,face);
 transported=fol_align_conclusion(transported,rounded_row);
 fol_fold_end(&alias);
 Theorem output=opened(converse,native.x,native.y);
 ThmBody tests=view(get_thm(output)->f,boolean.And),range=view(tests.x,has),raw_test=view(tests.y,raw);
 Theorem tested=opened(raw,raw_test.x,raw_test.y);
 ThmBody decoded=view(get_thm(tested)->f,fit);
 tested=chain(tested,exact_value(four_color_finitary_fact(s,deps[4],decoded.x,decoded.y)));
 Theorem membership_round=chain(output,proof_congruence(boolean.And,opened(has,range.x,range.y),tested));
 Theorem positive=fol_rewrite(transported,round_discharge_definition(membership_round));
 Theorem target_index=fol_rewrite(logic_and_left(membership),proof_congruence(sets.In,proof_refl(j),width));
 Theorem present=fol_rewrite_reverse(bool_implications_conjoin(target_index,positive),
  discharge_at_index(j,options.x,candidate));
 Theorem subset=set_subset_intro(S,T,logic_curry(present));

 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",rules,Y));
 Theorem length_card=use(cardinal_natural_value(s,length),number);
 Theorem finite_length=fol_eq_rewrite_bounded(number,fol_object_congruence(logic_eq_symmetry(length_card),unary(nat,b)),NULL);
 finite_length=fol_rewrite_reverse(finite_length,opened(finite,length,length));
 Theorem T_bounded=logic_from_truth(g,proof_equation(set_select_subset(options.x,candidate)));
 T_bounded=fol_rewrite(T_bounded,proof_congruence(sets.Subset,proof_refl(T),proof_symm(width)));
 Theorem T_finite=use(cardinal_truth(s,"finite-subset",T,length),bool_implications_conjoin(finite_length,T_bounded));
 Theorem compare=use(cardinal_truth(s,"finite-subset-cardinality",S,T),bool_implications_conjoin(T_finite,subset));
 Theorem incoming_count=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,mate));
 incoming_count=fol_align_conclusion(incoming_count,eq_value(term(out,X,mate),unary(card,S)));
 compare=fol_eq_rewrite_bounded(compare,fol_object_congruence(logic_eq_symmetry(incoming_count),
  set_subset(b,ctx_lift(unary(card,T)))),NULL);
 compare=fol_rewrite_reverse(compare,proof_congruence(sets.Subset,proof_refl(term(out,X,mate)),upper_count));
 Theorem result=fol_align_conclusion(compare,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
