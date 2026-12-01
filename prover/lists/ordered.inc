typedef struct {
  Symbol word,values,size,quantifier,i,j;
  Theorem definition,firstBound,secondBound,order,firstValue,secondValue;
} OrderedOccurrence;

static Symbol order_pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}

static OrderedOccurrence open_ordered(Symbol word,Symbol values,Theorem occurrence){
  Symbol op=require_list_ordered_occurrence(state);
  OrderedOccurrence v={.word=word,.values=values,.size=len(word),.definition=opened(op,word,values)};
  v.quantifier=get_thm(v.definition)->f;
  Symbol p=fol_witness(v.quantifier,true);
  v.i=unary(boolean.P0,p);v.j=unary(boolean.P1,p);
  Theorem row=fol_exists_eliminate(fol_rewrite(occurrence,v.definition));
  Theorem bounds=logic_and_left(row),data=logic_and_right(row),entries=logic_and_right(data);
  v.firstBound=match(logic_and_left(bounds),set_in(v.i,v.size));
  v.secondBound=match(logic_and_right(bounds),set_in(v.j,v.size));
  v.order=match(logic_and_left(data),set_subset(v.i,v.j));
  v.firstValue=match(logic_and_left(entries),eq_value(at(norm(word),v.i),unary(boolean.P0,values)));
  v.secondValue=match(logic_and_right(entries),eq_value(at(norm(word),v.j),unary(boolean.P1,values)));
  return v;
}

static Theorem make_ordered(Symbol word,Symbol values,Symbol i,Symbol j,Theorem iIn,Theorem jIn,
    Theorem le,Theorem ai,Theorem bj){
  Theorem d=opened(require_list_ordered_occurrence(state),word,values);
  Theorem row=bool_implications_conjoin(bool_implications_conjoin(iIn,jIn),
    bool_implications_conjoin(le,bool_implications_conjoin(ai,bj)));
  Theorem exists=fol_exists_intro(get_thm(d)->f,order_pair(i,j),row);
  return fol_rewrite_reverse(exists,d);
}

static Theorem order_at_range(Symbol word,Symbol i,Theorem bound,Theorem entry){
  Symbol g=get_thm(bound)->x,w=norm(word);
  Theorem lenEq=under(g,proof_symm(eq_law("list-length-normalized",word,Y)));
  Theorem in=list_index_range(state,w,i,logic_from_truth(g,truth("to-list-valid",word,Y)),
    unique_change_set(bound,lenEq,i));
  FolFold image;
  fol_unfold_begin(&image,require_function_image(state));
  Theorem result=unique_change_point(in,fun_image(w),entry);
  fol_fold_end(&image);
  return result;
}

static Theorem occurrence_members(const OrderedOccurrence *v){
  Theorem first=order_at_range(v->word,v->i,v->firstBound,v->firstValue);
  Theorem second=order_at_range(v->word,v->j,v->secondBound,v->secondValue);
  return bool_implications_conjoin(first,second);
}

static Theorem ordered_members(void){
  Symbol op=require_list_ordered_occurrence(state);
  OrderedOccurrence v=open_ordered(X,Y,logic_assume(term(op,X,Y)));
  return occurrence_members(&v);
}

static Theorem ordered_empty(void){
  Symbol z=boolean.False,op=require_list_ordered_occurrence(state),test=term(op,z,X),g=both(boolean.True,test);
  OrderedOccurrence v=open_ordered(z,X,logic_and_right(logic_assume(g)));
  Theorem empty=fol_rewrite(v.firstBound,proof_congruence(sets.In,proof_refl(v.i),eq_law("list-length-empty",Y,X)));
  empty=fol_rewrite(empty,set_empty(v.i));
  return logic_close(fol_rewrite(logic_curry(empty),boolean_equation(term(boolean.Impl,test,z),neg(test),1,&test)));
}

static Theorem ordered_same(void){
  Symbol op=require_list_ordered_occurrence(state),a=term(op,X,order_pair(Y,Y)),mem=set_in(Y,fun_image(norm(X))),i;
  OrderedOccurrence v=open_ordered(X,order_pair(Y,Y),logic_assume(a));
  Theorem forward=match(logic_and_left(occurrence_members(&v)),mem);
  Theorem read=list_range_witness(state,X,Y,logic_assume(mem),&i);
  Theorem bound=logic_and_left(read),value=logic_eq_symmetry(logic_and_right(read));
  Theorem self=logic_from_truth(mem,proof_equation(set_subset_reflexive(i)));
  Theorem backward=make_ordered(X,order_pair(Y,Y),i,i,bound,bound,self,value,value);
  return logic_close(logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),
    logic_from_truth(boolean.True,proof_equation(backward))));
}

typedef struct {
  ConsUnique index;
  Symbol pairValues,a,b;
  Theorem length,normal;
} OrderCons;

typedef struct {
  Symbol pred;
  Theorem index,bound,natural,value;
} OrderedPred;

static Theorem ord_length_move(const OrderCons *v,Symbol i,Theorem bound,bool expose){
  Theorem eq=expose?v->length:proof_symm(v->length);
  return fol_rewrite(bound,proof_congruence(sets.In,proof_refl(i),eq));
}

static Theorem successor_order(Symbol i,Symbol j,Theorem ni,Theorem nj){
  Theorem typed=bool_implications_conjoin(ord_of_natural(i,ni),ord_of_natural(j,nj));
  return use_truth(set_law("ordinal-successor-subset",i,j),typed);
}

static Theorem order_cons_head_value(const OrderCons *v,Symbol g){
  const ConsUnique *c=&v->index;
  Theorem atZero=arg(require_graph_apply(state),logic_from_truth(g,v->normal),boolean.False,false);
  return equal_chain(atZero,under(g,eq_law("list-cons-head",c->head,c->raw)));
}

static Theorem order_cons_tail_value(const OrderCons *v,Symbol i,Theorem bound){
  const ConsUnique *c=&v->index;
  Symbol g=get_thm(bound)->x,si=unary(c->succ,i);
  Theorem atNext=arg(require_graph_apply(state),logic_from_truth(g,v->normal),si,false);
  return equal_chain(atNext,use_truth(truth("list-cons-tail-value",order_pair(c->head,c->raw),i),bound));
}

static OrderedPred ordered_pred(const OrderCons *v,Symbol i,Theorem bound,Theorem nonzero){
  const ConsUnique *c=&v->index;
  Symbol g=get_thm(nonzero)->x,p=set_bigunion(i);
  Theorem inside=ord_length_move(v,i,bound,true);
  Theorem natural=number_in(c->size[1],i,logic_from_truth(g,c->natural[1]),inside);
  Theorem facts=use_truth(set_law("nat-predecessor",i,Y),bool_implications_conjoin(natural,nonzero));
  Theorem predecessor=match(logic_and_left(facts),nat(p));
  Theorem index=logic_eq_symmetry(logic_and_right(facts));
  Theorem shifted=unique_change_point(inside,c->size[1],index);
  Theorem at=unique_rewrite(shifted,successor_index(c,p,predecessor));
  Theorem moved=arg(require_graph_apply(state),index,norm(c->whole),true);
  Theorem value=equal_chain(moved,order_cons_tail_value(v,p,at));
  return (OrderedPred){.pred=p,.index=index,.bound=at,.natural=predecessor,.value=value};
}

static Theorem order_second_nonzero(Symbol i,Symbol j,Theorem nonzero,Theorem le){
  Symbol g=get_thm(nonzero)->x,z=boolean.False,test=eq_value(j,z),local=both(g,test);
  Theorem eq=logic_and_right(logic_assume(local));
  Theorem sub=unique_rewrite(logic_weaken(local,le),fol_object_congruence(eq,set_subset(ctx_lift(i),context.Bvar0)));
  Theorem empty=logic_from_truth(local,proof_equation(set_empty_subset(i)));
  Theorem same=fol_rewrite(bool_implications_conjoin(sub,empty),set_extensionality(i,z));
  return unique_refute(test,same,logic_weaken(local,nonzero));
}

static Theorem ordered_strip_cons(const OrderCons *v,Theorem whole){
  const ConsUnique *c=&v->index;
  OrderedOccurrence o=open_ordered(c->whole,v->pairValues,whole);
  Symbol g=get_thm(whole)->x,z=boolean.False,test=eq_value(o.i,z),yes=both(g,test),no=both(g,neg(test));
  Symbol first=both(eq_value(c->head,v->a),set_in(v->b,fun_image(norm(c->whole))));
  Symbol second=term(require_list_ordered_occurrence(state),c->raw,v->pairValues);
  Theorem member=order_at_range(c->whole,o.j,o.secondBound,o.secondValue);
  Theorem atZero=arg(require_graph_apply(state),logic_and_right(logic_assume(yes)),norm(c->whole),true);
  Theorem toHead=equal_chain(atZero,order_cons_head_value(v,yes));
  Theorem hA=equal_chain(logic_eq_symmetry(toHead),logic_weaken(yes,o.firstValue));
  Theorem left=logic_or_intro(match(bool_implications_conjoin(hA,logic_weaken(yes,member)),first),second,false);

  Theorem noI=logic_and_right(logic_assume(no)),oldOrder=logic_weaken(no,o.order);
  Theorem noJ=order_second_nonzero(o.i,o.j,noI,oldOrder);
  OrderedPred a=ordered_pred(v,o.i,logic_weaken(no,o.firstBound),noI),b=ordered_pred(v,o.j,logic_weaken(no,o.secondBound),noJ);
  Theorem ij=fol_object_congruence(a.index,set_subset(context.Bvar0,ctx_lift(o.j)));
  Theorem ij2=fol_object_congruence(b.index,set_subset(ctx_lift(unary(c->succ,a.pred)),context.Bvar0));
  Theorem older=unique_rewrite(oldOrder,equal_chain(ij,ij2));
  Theorem order=unique_rewrite(older,logic_eq_symmetry(successor_order(a.pred,b.pred,a.natural,b.natural)));
  Theorem av=equal_chain(logic_eq_symmetry(a.value),logic_weaken(no,o.firstValue));
  Theorem bv=equal_chain(logic_eq_symmetry(b.value),logic_weaken(no,o.secondValue));
  Theorem off=make_ordered(c->raw,v->pairValues,a.pred,b.pred,a.bound,b.bound,order,av,bv);
  Theorem right=logic_or_intro(off,first,true);
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
  return logic_or_cases(cases,left,right);
}

static Theorem ordered_prepend_cons(const OrderCons *v,Symbol disjunction){
  const ConsUnique *c=&v->index;
  Symbol zero=boolean.False,g=disjunction,op=require_list_ordered_occurrence(state),goal=term(op,c->whole,v->pairValues);
  ThmBody parts=app(disjunction,boolean.Or);
  Symbol yes=both(g,parts.x),no=both(g,parts.y),j;
  Theorem headCase=logic_and_right(logic_assume(yes));
  Theorem here=equal_chain(order_cons_head_value(v,yes),logic_and_left(headCase));
  Theorem atJ=list_range_witness(state,c->whole,v->b,logic_and_right(headCase),&j);
  Theorem start=ord_length_move(v,zero,zero_index(c,yes),false);
  Theorem order=logic_from_truth(yes,proof_equation(set_empty_subset(j)));
  Theorem head=make_ordered(c->whole,v->pairValues,zero,j,start,logic_and_left(atJ),order,here,logic_eq_symmetry(logic_and_right(atJ)));

  OrderedOccurrence tail=open_ordered(c->raw,v->pairValues,logic_and_right(logic_assume(no)));
  Symbol i=tail.i,k=tail.j,si=unary(c->succ,i),sk=unary(c->succ,k);
  Theorem natural=logic_from_truth(no,c->natural[0]);
  Theorem ni=number_in(c->size[0],i,natural,tail.firstBound),nk=number_in(c->size[0],k,natural,tail.secondBound);
  Theorem moved=unique_rewrite(tail.order,successor_order(i,k,ni,nk));
  Theorem bi=ord_length_move(v,si,unique_rewrite(tail.firstBound,logic_eq_symmetry(successor_index(c,i,ni))),false);
  Theorem bk=ord_length_move(v,sk,unique_rewrite(tail.secondBound,logic_eq_symmetry(successor_index(c,k,nk))),false);
  Theorem ai=equal_chain(order_cons_tail_value(v,i,tail.firstBound),tail.firstValue);
  Theorem b=equal_chain(order_cons_tail_value(v,k,tail.secondBound),tail.secondValue);
  Theorem fromTail=make_ordered(c->whole,v->pairValues,si,sk,bi,bk,moved,ai,b);
  return logic_or_cases(logic_assume(g),match(head,goal),match(fromTail,goal));
}

static Theorem ordered_cons(void){
  Symbol op=require_list_ordered_occurrence(state),head=unary(boolean.P0,X),tail=unary(boolean.P1,X);
  OrderCons v={.index=cons_unique_setup(head,tail),.pairValues=Y,.a=unary(boolean.P0,Y),.b=unary(boolean.P1,Y),
    .length=ordinal_cons_length(head,tail)};
  Symbol g=boolean.True,w=v.index.whole;
  v.normal=logic_close(use_truth(truth("to-list-identity",w,Y),logic_from_truth(g,truth("list-cons-valid",head,tail))));
  Symbol a=term(op,w,Y),first=both(eq_value(head,v.a),set_in(v.b,fun_image(norm(w))));
  Symbol b=term(boolean.Or,first,term(op,tail,Y));
  Theorem forward=match(ordered_strip_cons(&v,logic_assume(a)),b);
  Theorem back=match(ordered_prepend_cons(&v,b),a);
  return logic_close(logic_equivalence(logic_from_truth(g,proof_equation(forward)),logic_from_truth(g,proof_equation(back))));
}
