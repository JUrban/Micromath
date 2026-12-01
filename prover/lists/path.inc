typedef struct {
  ConsUnique indices;
  Symbol op,body;
  Theorem length,equalCons;
} ConsPath;

static Symbol path_pair(Symbol word,Symbol i,Symbol succ){
  return term(boolean.Pair,at(norm(word),i),at(norm(word),unary(succ,i)));
}

static Symbol path_value(Symbol body,Symbol pair){
  return unary(conditional.RoundBool,ctx_let(pair,body));
}

static Theorem path_value_view(Symbol body,Symbol data){
  return chain(ite_round_definition(ctx_let(data,body)),fol_evaluate(data,body));
}

static Theorem path_from_truth(Theorem law,Theorem proof){
  return logic_apply(law,match(proof,app(get_thm(law)->y,boolean.Impl).x));
}

static Theorem path_read(const ConsPath *v,Symbol word,Symbol i,Theorem path,Theorem first,Theorem second){
  Symbol g=get_thm(first)->x;
  Theorem universal=fol_rewrite(logic_weaken(g,path),opened(v->op,word,v->body));
  Theorem rule=fol_all_eliminate(universal,i);
  Theorem result=path_from_truth(rule,bool_implications_conjoin(first,second));
  return fol_rewrite_reverse(result,path_value_view(v->body,path_pair(word,i,v->indices.succ)));
}

static Theorem path_change(Symbol body,Theorem row,Theorem pairEq,Symbol request){
  Theorem equal=fol_predicate_congruence(pairEq,body);
  Symbol from=app(get_thm(pairEq)->y,equality_axioms.Eq).x;
  Theorem conversion=proof_congruence(equality_axioms.Eq,path_value_view(body,from),path_value_view(body,request));
  equal=fol_rewrite_reverse(equal,conversion);
  Theorem result=unique_rewrite(row,equal);
  return match(result,path_value(body,request));
}

static Theorem preserve_path_pair(Theorem left,Theorem right){
  return logic_eq_congruence(boolean.Pair,left,right);
}

static Theorem pair_from_cons(const ConsPath *v,Symbol i,Theorem first,Theorem second){
  const ConsUnique *c=&v->indices;
  Symbol g=get_thm(first)->x,si=unary(c->succ,i),ssi=unary(c->succ,si);
  Symbol input=term(boolean.Pair,c->head,c->raw);
  Theorem normal=logic_from_truth(g,v->equalCons);
  Theorem from=arg(require_graph_apply(state),normal,si,false);
  Theorem to=arg(require_graph_apply(state),normal,ssi,false);
  from=equal_chain(from,use_truth(truth("list-cons-tail-value",input,i),first));
  to=equal_chain(to,use_truth(truth("list-cons-tail-value",input,si),second));
  return preserve_path_pair(from,to);
}

static Theorem pair_from_head(const ConsPath *v,Theorem zeroInTail){
  const ConsUnique *c=&v->indices;
  Symbol z=boolean.False,g=get_thm(zeroInTail)->x,sz=unary(c->succ,z);
  Symbol data=term(boolean.Pair,c->head,c->raw);
  Theorem normal=logic_from_truth(g,v->equalCons);
  Theorem from=arg(require_graph_apply(state),normal,z,false);
  Theorem to=arg(require_graph_apply(state),normal,sz,false);
  from=equal_chain(from,under(g,eq_law("list-cons-head",c->head,c->raw)));
  to=equal_chain(to,use_truth(truth("list-cons-tail-value",data,z),zeroInTail));
  return preserve_path_pair(from,to);
}

static Theorem ordinal_bound(const ConsPath *v,Symbol i,Theorem bound,bool forward){
  return fol_rewrite(bound,proof_congruence(sets.In,proof_refl(i),forward?v->length:proof_symm(v->length)));
}

static Theorem path_enter_cons(const ConsPath *v,Symbol i,Theorem bound){
  const ConsUnique *c=&v->indices;
  Symbol g=get_thm(bound)->x,si=unary(c->succ,i);
  Theorem number=number_in(c->size[0],i,logic_from_truth(g,c->natural[0]),bound);
  Theorem actual=unique_rewrite(bound,logic_eq_symmetry(successor_index(c,i,number)));
  return ordinal_bound(v,si,actual,false);
}

static Theorem leave_cons(const ConsPath *v,Symbol i,Theorem number,Theorem atSuccessor){
  const ConsUnique *c=&v->indices;
  Theorem moved=ordinal_bound(v,unary(c->succ,i),atSuccessor,true);
  return unique_rewrite(moved,successor_index(c,i,number));
}

static Theorem path_intro(const ConsPath *v,Theorem all,Theorem row,Symbol data){
  Symbol q=get_thm(all)->f;
  row=fol_rewrite(row,path_value_view(v->body,data));
  return fol_rewrite_reverse(fol_all_intro(q,logic_curry(row)),all);
}

static Theorem tail_path(const ConsPath *v,Theorem wholePath){
  const ConsUnique *c=&v->indices;
  Symbol g=get_thm(wholePath)->x,t=c->raw,n=c->size[0];
  Theorem statement=opened(v->op,t,v->body);
  Symbol q=get_thm(statement)->f,i=fol_witness(q,false),si=unary(c->succ,i);
  Symbol local=both(g,both(set_in(i,n),set_in(si,n)));
  Theorem inside=logic_and_right(logic_assume(local));
  Theorem first=logic_and_left(inside),second=logic_and_right(inside);
  Theorem combined=path_read(v,c->whole,si,wholePath,path_enter_cons(v,i,first),path_enter_cons(v,si,second));
  Theorem equal=pair_from_cons(v,i,first,second);
  Theorem end=path_change(v->body,combined,equal,path_pair(t,i,c->succ));
  return path_intro(v,statement,end,path_pair(t,i,c->succ));
}

static Theorem head_to_tail(const ConsPath *v,Theorem wholePath){
  const ConsUnique *c=&v->indices;
  Symbol g=get_thm(wholePath)->x,z=boolean.False,zero=eq_value(c->size[0],z),local=both(g,neg(zero));
  Theorem natural=logic_from_truth(local,c->natural[0]);
  Theorem ordo=use_truth(set_law("ordinal-zero-order",c->size[0],Y),ord_of_natural(c->size[0],natural));
  Theorem atTail=unique_rewrite(logic_and_right(logic_assume(local)),logic_eq_symmetry(ordo));
  Theorem wholeZero=ordinal_bound(v,z,zero_index(c,local),false);
  Theorem row=path_read(v,c->whole,z,wholePath,wholeZero,path_enter_cons(v,z,atTail));
  Theorem eq=pair_from_head(v,atTail);
  Symbol request=term(boolean.Pair,c->head,at(c->tail,z));
  return logic_curry(path_change(v->body,row,eq,request));
}

static Theorem prepend_path(const ConsPath *v,Theorem parts){
  const ConsUnique *c=&v->indices;
  Symbol g=get_thm(parts)->x,z=boolean.False,w=c->whole,n=len(w);
  Theorem expression=opened(v->op,w,v->body);
  Symbol q=get_thm(expression)->f,j=fol_witness(q,false),sj=unary(c->succ,j);
  Symbol local=both(g,both(set_in(j,n),set_in(sj,n))),test=eq_value(j,z);
  Symbol yes=both(local,test),no=both(local,neg(test));
  Theorem inside=logic_and_right(logic_assume(local)),old=logic_and_left(inside),next=logic_and_right(inside);
  Theorem zero=logic_and_right(logic_assume(yes)),zeroNat=logic_from_truth(yes,set_law("nat-zero",X,Y));
  Theorem moved=unique_change_point(logic_weaken(yes,next),n,map(c->succ,zero));
  Theorem zeroTail=leave_cons(v,z,zeroNat,moved);
  Theorem nonempty=set_member_nonempty(c->size[0],z,zeroTail);
  Theorem available=logic_weaken(yes,logic_and_right(parts));
  Theorem source=path_from_truth(available,nonempty);
  Theorem eq=pair_from_head(v,zeroTail);
  Theorem toZero=fol_object_congruence(zero,path_pair(ctx_lift(w),context.Bvar0,c->succ));
  Theorem start=logic_eq_symmetry(equal_chain(toZero,eq));
  Theorem first=path_change(v->body,source,start,path_pair(w,j,c->succ));

  Theorem actual=logic_weaken(no,old),actualNext=logic_weaken(no,next);
  Theorem size=logic_from_truth(no,c->natural[1]);
  Theorem jNat=number_in(c->size[1],j,size,ordinal_bound(v,j,actual,true));
  Theorem predecessor=use_truth(set_law("nat-predecessor",j,Y),bool_implications_conjoin(jNat,
    logic_and_right(logic_assume(no))));
  Symbol p=set_bigunion(j),sp=unary(c->succ,p);
  Theorem pNat=match(logic_and_left(predecessor),nat(p)),mapIndex=logic_eq_symmetry(logic_and_right(predecessor));
  Theorem spNat=use_truth(set_law("nat-successor",p,Y),pNat);
  Theorem pBound=leave_cons(v,p,pNat,unique_change_point(actual,n,mapIndex));
  Theorem spBound=leave_cons(v,sp,spNat,unique_change_point(actualNext,n,map(c->succ,mapIndex)));
  Theorem tail=logic_weaken(no,logic_and_left(parts));
  Theorem path=path_read(v,c->raw,p,tail,pBound,spBound);
  Theorem tailPair=pair_from_cons(v,p,pBound,spBound);
  Theorem substitute=fol_object_congruence(mapIndex,path_pair(ctx_lift(w),context.Bvar0,c->succ));
  Theorem bridge=logic_eq_symmetry(equal_chain(substitute,tailPair));
  Theorem second=path_change(v->body,path,bridge,path_pair(w,j,c->succ));

  Theorem cases=logic_from_truth(local,proof_symm(bool_or_complement(test)));
  return path_intro(v,expression,logic_or_cases(cases,first,second),path_pair(w,j,c->succ));
}

static Theorem path_cons(void){
  Symbol a=unary(boolean.P0,X),t=unary(boolean.P1,X),op=require_list_path(state),cons=require_list_cons(state);
  FolOperator ops[]={{op,2,2},{cons,0,2},{require_list_length(state),0,1},{require_to_list(state),0,1},
    {require_graph_apply(state),0,2},{require_is_list(state),0,1},{require_natural(state),0,1},
    {require_successor(state),0,1},{require_ordinal(state),0,1},{require_to_nat(state),0,1},
    {require_natural_successor(state),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ConsPath v={.indices=cons_unique_setup(a,t),.op=op,.body=Y,.length=ordinal_cons_length(a,t)};
  Symbol w=v.indices.whole,zero=boolean.False,all=term(op,w,Y),atHead=term(boolean.Pair,a,at(norm(t),zero));
  Theorem known=logic_from_truth(boolean.True,truth("list-cons-valid",a,t));
  v.equalCons=logic_close(use_truth(truth("to-list-identity",w,Y),known));
  Symbol clause=term(boolean.Impl,neg(eq_value(len(t),zero)),path_value(v.body,atHead)),body=both(term(op,t,Y),clause);
  Theorem old=logic_assume(all);
  Theorem forward=bool_implications_conjoin(tail_path(&v,old),head_to_tail(&v,old));
  Theorem backward=prepend_path(&v,logic_assume(body));
  Theorem eq=logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),
    logic_from_truth(boolean.True,proof_equation(backward)));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return logic_close(eq);
}
