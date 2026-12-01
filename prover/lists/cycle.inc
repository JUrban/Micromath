typedef struct {
  Symbol w,n,body,cycle,path,head,last,succ,next;
} LinkedCycle;

static Symbol cycle_pair(const LinkedCycle *v,Symbol i){
  Symbol w=norm(v->w),step=unary(v->next,i);
  Symbol j=ite(eq_value(step,v->n),boolean.False,step);
  return term(boolean.Pair,at(w,i),at(w,j));
}

static Symbol closing_pair(const LinkedCycle *v){return term(boolean.Pair,v->last,v->head);}

static Theorem cycle_read(const LinkedCycle *v,Symbol i,Theorem cycle,Theorem bound){
  Symbol g=get_thm(bound)->x;
  Theorem all=fol_rewrite(logic_weaken(g,cycle),opened(v->cycle,v->w,v->body));
  Theorem row=path_from_truth(fol_all_eliminate(all,i),bound);
  return fol_rewrite_reverse(row,path_value_view(v->body,cycle_pair(v,i)));
}

static Theorem cycle_finish(Symbol body,Theorem definition,Theorem row,Symbol pair){
  Symbol all=get_thm(definition)->f;
  row=fol_rewrite(row,path_value_view(body,pair));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(row)),definition);
}

static Theorem natural_successor_value(const LinkedCycle *v,Symbol i,Theorem natural){
  Symbol g=get_thm(natural)->x;
  Theorem normal=use_truth(arithmetic("to-nat-identity",i,Y),natural);
  return equal_chain(under(g,opened(v->next,i,i)),map(v->succ,normal));
}

static Theorem unwrap_cycle_index(const LinkedCycle *v,Symbol i,Theorem natural,Theorem position,bool last){
  Symbol next=unary(v->next,i),test=eq_value(next,v->n),g=get_thm(natural)->x,z=boolean.False;
  Theorem view=natural_successor_value(v,i,natural),cond;
  if(last)cond=equal_chain(view,position);
  else{
    Symbol local=both(g,test);
    Theorem into=unique_change_point(position,v->n,logic_eq_symmetry(view));
    Theorem same=logic_and_right(logic_assume(local));
    Theorem impossible=unique_change_set(logic_weaken(local,into),logic_eq_symmetry(same),next);
    Theorem no=logic_from_truth(local,set_law("membership-irreflexive",next,Y));
    cond=unique_refute(test,impossible,no);
  }
  Theorem chosen=bool_implication_transitive(match(cond,last?test:neg(test)),select_value(test,z,next,last));
  return last?chosen:equal_chain(chosen,view);
}

static Theorem current_pair(const LinkedCycle *v,Symbol i,Theorem index){
  Symbol atOp=require_graph_apply(state),w=norm(v->w),g=get_thm(index)->x;
  Theorem next=arg(atOp,index,w,true);
  return preserve_path_pair(under(g,proof_refl(at(w,i))),next);
}

static Theorem cycle_gives_path(const LinkedCycle *v,Theorem cycle){
  Symbol g=get_thm(cycle)->x;
  Theorem def=opened(v->path,v->w,v->body);
  Symbol q=get_thm(def)->f,i=fol_witness(q,false),si=unary(v->succ,i),local=both(g,both(set_in(i,v->n),set_in(si,v->n)));
  Theorem bothIn=logic_and_right(logic_assume(local));
  Theorem iIn=logic_and_left(bothIn),nextIn=logic_and_right(bothIn);
  Theorem natural=number_in(v->n,i,length_nat(v->w,local),iIn);
  Theorem select=unwrap_cycle_index(v,i,natural,nextIn,false);
  Theorem fact=cycle_read(v,i,cycle,iIn);
  Symbol data=path_pair(v->w,i,v->succ);
  Theorem row=path_change(v->body,fact,current_pair(v,i,select),data);
  return cycle_finish(v->body,def,row,data);
}

static Theorem last_index_value(const LinkedCycle *v,Symbol i,Theorem position,Theorem natural,Theorem nonempty){
  Theorem last=last_select(v->w,boolean.False,nonempty,false);
  Theorem unionValue=use_truth(set_law("nat-successor-union",i,Y),natural);
  Theorem before=map(sets.Bigunion,logic_eq_symmetry(position));
  Theorem previous=equal_chain(before,unionValue);
  Theorem value=arg(require_graph_apply(state),previous,norm(v->w),true);
  return equal_chain(last,value);
}

static Theorem cycle_closing_pair(const LinkedCycle *v,Symbol i,Theorem pos,Theorem natural,Theorem nonempty){
  Theorem first=logic_eq_symmetry(last_index_value(v,i,pos,natural,nonempty));
  Theorem index=unwrap_cycle_index(v,i,natural,pos,true);
  Theorem second=arg(require_graph_apply(state),index,norm(v->w),true);
  return preserve_path_pair(first,second);
}

static Theorem cycle_gives_closing(const LinkedCycle *v,Theorem cycle){
  Symbol g=get_thm(cycle)->x,n=v->n,z=boolean.False,i=set_bigunion(n),test=neg(eq_value(n,z)),local=both(g,test);
  Theorem nonempty=logic_and_right(logic_assume(local));
  Theorem before=use_truth(set_law("nat-predecessor",n,Y),bool_implications_conjoin(length_nat(v->w,local),nonempty));
  Theorem natural=match(logic_and_left(before),nat(i));
  Theorem pos=match(logic_and_right(before),eq_value(unary(v->succ,i),n));
  Theorem bound=unique_change_set(successor_self_member(i,local),pos,i);
  Theorem fact=cycle_read(v,i,cycle,bound);
  Theorem pair=cycle_closing_pair(v,i,pos,natural,nonempty);
  return logic_curry(path_change(v->body,fact,pair,closing_pair(v)));
}

static Theorem next_possibilities(const LinkedCycle *v,Symbol i,Theorem in,Theorem natural){
  Symbol g=get_thm(in)->x,n=v->n,ord=require_ordinal(state),next=unary(v->succ,i);
  Theorem size=ord_of_natural(n,length_nat(v->w,g));
  Theorem trans=logic_and_left(fol_rewrite(size,opened(ord,n,n)));
  Theorem subset=use_truth(set_law("transitive-successor-subset",i,n),trans);
  subset=unique_rewrite(in,logic_eq_symmetry(subset));
  Theorem suc=use_truth(set_law("nat-successor",i,Y),natural);
  Theorem ordNext=ord_of_natural(next,suc);
  Theorem either=use_truth(set_law("ordinal-subset-order",next,n),bool_implications_conjoin(ordNext,size));
  return unique_rewrite(subset,either);
}

static Theorem path_and_closing_make_cycle(const LinkedCycle *v,Theorem parts){
  Symbol g=get_thm(parts)->x;
  Theorem def=opened(v->cycle,v->w,v->body);
  Symbol q=get_thm(def)->f,i=fol_witness(q,false),next=unary(v->succ,i),local=both(g,set_in(i,v->n));
  Theorem current=logic_and_right(logic_assume(local));
  Theorem natural=number_in(v->n,i,length_nat(v->w,local),current);
  Theorem cases=next_possibilities(v,i,current,natural);
  Symbol middle=both(local,set_in(next,v->n)),last=both(local,eq_value(next,v->n));
  Theorem steps=logic_and_left(parts);
  ConsPath reader={.op=v->path,.body=v->body,.indices={.succ=v->succ}};
  Theorem first=path_read(&reader,v->w,i,steps,logic_weaken(middle,current),logic_and_right(logic_assume(middle)));
  Theorem selection=unwrap_cycle_index(v,i,logic_weaken(middle,natural),logic_and_right(logic_assume(middle)),false);
  Theorem inside=path_change(v->body,first,logic_eq_symmetry(current_pair(v,i,selection)),cycle_pair(v,i));

  Theorem atEnd=logic_and_right(logic_assume(last));
  Theorem nonempty=set_member_nonempty(v->n,i,logic_weaken(last,current));
  Theorem closing=path_from_truth(logic_weaken(last,logic_and_right(parts)),nonempty);
  Theorem same=cycle_closing_pair(v,i,atEnd,logic_weaken(last,natural),nonempty);
  Theorem end=path_change(v->body,closing,logic_eq_symmetry(same),cycle_pair(v,i));
  return cycle_finish(v->body,def,logic_or_cases(cases,inside,end),cycle_pair(v,i));
}

static Theorem cycle_path(void){
  Symbol last=require_list_last_or(state),z=boolean.False;
  LinkedCycle v={.w=X,.n=len(X),.body=Y,.cycle=require_list_cycle(state),.path=require_list_path(state),
    .head=at(norm(X),z),.last=term(last,X,z),.succ=require_successor(state),.next=require_natural_successor(state)};
  FolOperator ops[]={{v.cycle,2,2},{v.path,2,2},{last,0,2},{require_list_length(state),0,1},{require_to_list(state),0,1},
    {require_graph_apply(state),0,2},{require_natural(state),0,1},{require_ordinal(state),0,1},
    {require_to_nat(state),0,1},{v.succ,0,1},{v.next,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol cyclic=term(v.cycle,X,Y),ordinary=term(v.path,X,Y);
  Symbol closing=term(boolean.Impl,neg(eq_value(v.n,z)),path_value(Y,closing_pair(&v)));
  Theorem base=logic_assume(cyclic);
  Theorem leave=bool_implications_conjoin(cycle_gives_path(&v,base),cycle_gives_closing(&v,base));
  Theorem come=path_and_closing_make_cycle(&v,logic_assume(both(ordinary,closing)));
  Theorem result=logic_equivalence(logic_from_truth(boolean.True,proof_equation(leave)),
    logic_from_truth(boolean.True,proof_equation(come)));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return logic_close(result);
}
