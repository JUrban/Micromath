static bool native_alignment_name(const char *name){
 return !strcmp(name,"box-align-length")||!strcmp(name,"box-align-at")||!strcmp(name,"box-align-range");
}
static bool native_table_name(const char *name){
 return !strcmp(name,"catalog-table-empty")||!strcmp(name,"catalog-table-cons")||!strcmp(name,"catalog-table-concat")||
  !strcmp(name,"box-table-onto")||!strcmp(name,"box-table-onto-empty")||!strcmp(name,"box-table-onto-cons")||
  !strcmp(name,"box-table-onto-concat");
}
static Theorem native_table_view(DefinitionState *s,Symbol word,Symbol env){
 return exact(four_color_finitary_fact(s,"local-table-map",word,env));
}

static Theorem native_table_constructor(DefinitionState *s,Symbol word,Symbol env){
 Symbol map=require_list_map(s);
 Symbol cons=require_list_cons(s),cat=require_list_concat(s);
 Theorem whole=native_table_view(s,word,env);
 ThmBody mapping=view(get_thm(whole)->f,map);
 if(word==boolean.False)return proof_trans(whole,list_equation(s,"list-map-empty",X,mapping.y));
 ThmBody w=*get_thm(theory_node(word).definition);
 theory_require(w.f==cons||w.f==cat,"native table list constructor");
 Theorem distribution=list_equation(s,w.f==cons?"list-map-cons":"list-map-concat",term(boolean.Pair,w.x,w.y),mapping.y);
 Theorem result=proof_trans(whole,distribution);
 ThmBody output=view(get_thm(result)->f,w.f);
 Theorem tail=proof_symm(native_table_view(s,w.y,env));
 Theorem first;
 if(w.f==cons)first=fol_value(w.x,mapping.y);
 else first=proof_symm(native_table_view(s,w.x,env));
 Theorem left=proof_trans(fol_equal(output.x,get_thm(first)->out),first);
 Theorem right=proof_trans(fol_equal(output.y,get_thm(tail)->out),tail);
 return proof_trans(result,proof_congruence(w.f,left,right));
}

static Theorem native_alignment_law(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 Theorem result;
 if(native_alignment_name(name))result=exact(four_color_finitary_fact(s,name,X,Y));
 else if(!strncmp(name,"catalog-table-",14)){
  ThmBody call=view(lhs,four_color_local_bound_require(s,LB_TABLE));
  result=native_table_constructor(s,call.x,call.y);
 }else{
  Symbol onto=require_local_table_onto(s),table=four_color_local_bound_require(s,LB_TABLE),cat=require_list_concat(s);
  Symbol env=unary(boolean.P0,Y),tail=unary(boolean.P1,Y);
  bool convert=!strcmp(name,"box-table-onto");
  ThmBody call=view(convert?rhs:lhs,onto);
  Symbol w=call.x;
  if(convert){
   env=Y;tail=boolean.False;
   result=opened(onto,w,call.y);
   Symbol table_word=term(table,w,env);
   Theorem nil=list_equation(s,"list-concat-empty-right",table_word,Y);
   Theorem map=native_table_view(s,w,env);
   ThmBody mapped=view(get_thm(map)->f,require_list_map(s));
   Theorem typed=list_truth(s,"list-map-valid",mapped.x,mapped.y);
   Symbol list=require_is_list(s);
   typed=proof_trans(typed,proof_diagonal_congruence(list,proof_symm(map)));
   Theorem identity=use(list_truth(s,"to-list-identity",table_word,Y),typed);
   ThmBody actual=view(get_thm(result)->f,cat);
   Theorem relation=proof_congruence(cat,fol_equal(actual.x,table_word),fol_equal(actual.y,tail));
   result=proof_symm(proof_trans(proof_trans(result,relation),proof_trans(nil,exact(identity))));
  }else{
   result=opened(onto,w,call.y);
   ThmBody composition=view(get_thm(result)->f,cat);
   ThmBody inner=view(composition.x,table);
   Theorem unfold=native_table_constructor(s,inner.x,inner.y);
   result=proof_trans(result,proof_congruence(cat,unfold,proof_refl(composition.y)));
   Symbol body=get_thm(result)->f;
   ThmBody append=view(body,cat);
   if(w==boolean.False)result=proof_trans(result,list_equation(s,"list-concat-empty-left",append.y,Y));
   else{
    ThmBody head=*get_thm(theory_node(append.x).definition);
    const char *law=head.f==cat?"list-concat-assoc":"list-cons-concat";
    result=proof_trans(result,list_equation(s,law,term(boolean.Pair,head.x,head.y),append.y));
   }
  }
 }
 result=proof_trans(fol_equal(lhs,get_thm(result)->out),result);
 return proof_trans(result,fol_equal(get_thm(result)->f,rhs));
}
