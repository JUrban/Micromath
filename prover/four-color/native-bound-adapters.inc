static bool native_append_name(const char *name){
 return !strcmp(name,"catalog-append-empty")||!strcmp(name,"catalog-append-empty-right")||
  !strcmp(name,"catalog-append-cons");
}

static bool native_catalog_empty_name(const char *name){
 return !strcmp(name,"catalog-source-empty")||!strcmp(name,"catalog-target-empty")||!strcmp(name,"catalog-sym-empty");
}

static const char *native_reversed_scalar(const char *name){
 if(!strcmp(name,"count natural zero (global)"))return "nat-normal-zero";
 if(!strcmp(name,"count natural successor (global)"))return "nat-normal-successor";
 if(!strcmp(name,"count add zero (global)"))return "add-zero";
 if(!strcmp(name,"count add successor (global)"))return "add-successor";
 return NULL;
}

static bool native_scalar_table_name(const char *name){
 return !strcmp(name,"scalar-table-cat")||!strcmp(name,"scalar-table-cons")||
  !strcmp(name,"scalar-table-singleton")||!strcmp(name,"scalar-table-empty");
}

static Theorem native_adapter_endpoints(Theorem result,Symbol lhs,Symbol rhs){
 result=proof_trans(fol_equal(lhs,get_thm(result)->out),result);
 return proof_trans(result,fol_equal(get_thm(result)->f,rhs));
}

static Theorem native_scalar_table(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 if(!strcmp(name,"scalar-table-cat"))return four_color_fit_count_constructor(s,true,lhs,rhs);
 if(!strcmp(name,"scalar-table-cons")){
  Symbol total=require_local_pattern_count(s),cons=require_list_cons(s),cat=require_list_concat(s);
  Symbol add=four_color_structure_require(s,SC_ADD),fit=four_color_parts_require(s,PT_FIT);
  Symbol a=boolean.P0,b=boolean.P1,z=boolean.False,singleton=term(cons,a,z);
  Theorem concat=four_color_fit_count_constructor(s,true,term(total,term(cat,a,b),Y),
    term(add,term(total,a,Y),term(total,b,Y)));
  concat=proof_equation(proof_template_instantiate(concat,term(boolean.Pair,singleton,b),Y));
  Theorem converted=list_equation(s,"list-cons-concat",term(boolean.Pair,a,z),b);
  Theorem tail=list_equation(s,"list-concat-empty-left",b,Y);
  converted=proof_trans(converted,proof_congruence(cons,proof_refl(a),tail));
  converted=proof_trans(converted,list_equation(s,"list-cons-normalized",a,b));
  Theorem result=proof_congruence(total,proof_symm(converted),proof_refl(Y));
  result=proof_trans(result,concat);
  Symbol bit=unary(conditional.RoundBool,term(fit,X,Y));
  Theorem first=native_scalar_table(s,"scalar-table-singleton",term(total,term(cons,X,z),Y),bit);
  first=proof_equation(proof_template_instantiate(first,a,Y));
  result=proof_trans(result,proof_congruence(add,first,proof_refl(term(total,b,Y))));
  return native_adapter_endpoints(result,lhs,rhs);
 }
 bool empty=!strcmp(name,"scalar-table-empty");
 Theorem equal=exact(four_color_finitary_fact(s,empty?"local-fit-count-empty":"local-fit-count-singleton",X,Y));
 ThmBody left=view(lhs,require_local_pattern_count(s));
 Theorem result=opened(left.f,left.x,left.y);
 result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(equal)->out));
 result=proof_trans(result,equal);
 if(!empty){
  ThmBody selector=view(get_thm(result)->f,conditional.Ite);
  Theorem one=four_color_ordinal_literal_next(s,0);
  Theorem choices=ite_rewrite(proof_refl(selector.x),one,proof_refl(boolean.False));
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(choices)->out));
  result=proof_trans(result,choices);
  result=proof_trans(result,proof_symm(ite_round_definition(selector.x)));
 }
 return native_adapter_endpoints(result,lhs,rhs);
}

static Theorem native_catalog_append(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 const char *law=!strcmp(name,"catalog-append-cons")?"list-cons-concat":
  !strcmp(name,"catalog-append-empty")?"list-concat-empty-left":"list-concat-empty-right";
 Symbol x=!strcmp(name,"catalog-append-empty")?Y:X;
 Theorem result=list_equation(s,law,x,Y);
 FolOperator ops[]={{require_list_concat(s),0,2},{require_list_cons(s),0,2},{require_to_list(s),0,1}};
 FolFold folds[3];fol_operators_begin(folds,3,ops);
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,3);
 return result;
}

static Theorem native_catalog_empty(DefinitionState *s,Symbol lhs,Symbol rhs){
 ThmBody call=*get_thm(theory_node(lhs).definition);
 Theorem definition=opened(call.f,call.x,call.y);
 ThmBody prefix=*get_thm(theory_node(get_thm(definition)->f).definition);
 Theorem length=list_equation(s,"list-length-empty",X,Y);
 Theorem count=proof_trans(fol_equal(prefix.x,get_thm(length)->out),length);
 Theorem empty=proof_trans(definition,proof_congruence(prefix.f,count,proof_refl(prefix.y)));
 empty=proof_trans(empty,recursion_zero(s,get_thm(empty)->f));
 return native_adapter_endpoints(empty,lhs,rhs);
}

static Theorem native_box_subset_reflexive(DefinitionState *s,Symbol lhs){
 Symbol subset=four_color_local_bound_require(s,LB_SUB),
  all=four_color_local_bound_require(s,LB_SUB_ALL),row=four_color_local_bound_require(s,LB_SUB_ROW),
  interval=four_color_parts_require(s,PT_SUBSET),read=four_color_parts_require(s,PT_AT),
  lt=four_color_structure_require(s,SC_LT),len=require_list_length(s),nat=require_to_nat(s),t=boolean.True;
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)four_color_natural_order_rule(s,lt,X,false);
 FolOperator ops[]={{subset,0,2},{all,0,2},{row,0,2},{interval,0,2},{read,0,2},{lt,0,2},{len,0,1},{nat,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem definition=opened(subset,X,X);
 ThmBody fold=view(get_thm(definition)->f,all);
 Theorem n=logic_from_truth(t,list_truth(s,"list-length-natural",X,Y));
 Theorem quantify=four_color_bounded_row_law_with_round(s,all,row,fold.x,fold.y,n,0);
 Theorem formula=exact(logic_close(quantify));
 Symbol given=get_thm(formula)->f,i=fol_witness(given,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(given,false)))->f,boolean.Impl);
 Theorem item=opened(row,i,fold.y);
 ThmBody ranges=view(get_thm(item)->f,interval);
 Theorem tests=opened(interval,ranges.x,ranges.y);
 ThmBody optional=view(get_thm(tests)->f,boolean.Or),need=view(optional.y,boolean.And);
 ThmBody upper=view(need.y,boolean.Or),finite=view(upper.y,boolean.And);
 Symbol h=both(t,point.x),inf=upper.x,not_inf=unary(boolean.Not,inf);
 ThmBody low_lt=view(view(need.x,boolean.Not).x,lt);
 ThmBody high_lt=view(view(finite.y,boolean.Not).x,lt);
 Theorem lower=logic_from_truth(h,four_color_natural_order_rule(s,lt,low_lt.x,false));
 Theorem higher=logic_from_truth(h,four_color_natural_order_rule(s,lt,high_lt.x,false));
 Symbol a=both(h,inf),b=both(h,not_inf);
 Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(inf)));
 Theorem left=logic_or_intro(logic_extract(a,inf),upper.y,false);
 Theorem bounded=bool_implications_conjoin(logic_extract(b,not_inf),logic_weaken(b,higher));
 Theorem right=logic_or_intro(fol_align_conclusion(bounded,upper.y),inf,true);
 Theorem upper_ok=logic_or_cases(cases,left,right);
 Theorem condition=bool_implications_conjoin(fol_align_conclusion(lower,need.x),upper_ok);
 Theorem interval_ok=logic_or_intro(condition,optional.x,true);
 Theorem value=fol_rewrite_reverse(interval_ok,proof_trans(item,tests));
 if(!fol_match(get_thm(value)->y,point.y)){
  Theorem meaning=proof_trans(item,tests);
  Theorem round=logic_proposition(get_thm(meaning)->f);
  round=proof_trans(meaning,round);
  round=proof_trans(round,proof_congruence(conditional.Ite,proof_symm(meaning),proof_refl(term(boolean.Pair,t,boolean.False))));
  value=fol_rewrite(value,round);
 }
 Theorem every=fol_all_intro(given,logic_curry(fol_align_conclusion(value,point.y)));
 Theorem result=proof_symm(logic_close(fol_rewrite_reverse(every,proof_trans(definition,formula))));
 result=native_adapter_endpoints(result,lhs,t);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
