typedef struct {
  Symbol word, area, length, predicate, successor;
  Theorem path, head, invariant, unique;
} PathRange;

static Theorem path_step_before_end(const PathRange *v,Symbol i,Theorem first,Theorem second){
  Symbol g=get_thm(first)->x,n=v->length,j=set_bigunion(n),w=v->word,f=norm(w),z=boolean.False;
  Symbol test=eq_value(at(f,i),term(require_list_last_or(state),w,z)),h=both(g,test);
  Theorem nonempty=set_member_nonempty(n,i,logic_weaken(h,first));
  Theorem predecessor=use_truth(set_law("nat-predecessor",n,Y),bool_implications_conjoin(length_nat(w,h),nonempty));
  Theorem size=match(logic_and_right(predecessor),eq_value(unary(v->successor,j),n));
  Theorem previous=unique_change_set(successor_self_member(j,h),size,j);
  Theorem last=last_select(w,z,nonempty,false);
  Theorem same=equal_chain(logic_and_right(logic_assume(h)),last);
  ConsUnique indices=single_list_indices(w);
  Theorem iDomain=bound_to_domain(&indices,0,i,logic_weaken(h,first));
  Theorem jDomain=bound_to_domain(&indices,0,j,previous);
  FolFold raw[4];
  fol_unfold_begin(&raw[0],require_injective_function(state));
  fol_unfold_begin(&raw[1],require_inverse(state));
  fol_unfold_begin(&raw[2],require_function(state));
  fol_unfold_begin(&raw[3],require_relation(state));
  Theorem inj=match(logic_weaken(h,v->unique),fun_injective(f));
  Theorem iEq=cons_cancel(f,i,j,iDomain,jDomain,same,inj);
  for(unsigned k=4;k-->0;)fol_fold_end(&raw[k]);
  Theorem next=equal_chain(map(v->successor,iEq),size);
  Theorem bad=unique_change_point(logic_weaken(h,second),n,next);
  Theorem impossible=logic_from_truth(h,set_law("membership-irreflexive",n,Y));
  return unique_refute(test,bad,impossible);
}

static Theorem path_range_step(const PathRange *v,Symbol i,Theorem bound,Symbol inductionRow){
  Symbol g=get_thm(bound)->x,j=fol_witness(inductionRow,false);
  ThmBody row=app(get_thm(fol_evaluate(j,fol_body(inductionRow,false)))->f,boolean.Impl);
  ThmBody step=app(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x),sj=unary(v->successor,j),si=unary(v->successor,i);
  Theorem below=match(logic_extract(k,row.x),set_in(j,i)),iIn=logic_weaken(k,bound);
  Theorem nNat=length_nat(v->word,k);
  Theorem iNat=number_in(v->length,i,nNat,iIn),jNat=number_in(i,j,iNat,below);
  Theorem ord=ord_of_natural(v->length,nNat);
  Theorem trans=logic_and_left(fol_rewrite(ord,opened(require_ordinal(state),v->length,v->length)));
  trans=match(trans,set_subset(set_bigunion(v->length),v->length));
  Theorem first=set_theory_transitive_member(v->length,i,j,trans,iIn,below);
  Theorem pair=bool_implications_conjoin(ord_of_natural(j,jNat),ord_of_natural(i,iNat));
  Theorem compare=use_truth(set_law("ordinal-successor-comparison",j,i),pair);
  Theorem sjIn=unique_rewrite(below,logic_eq_symmetry(compare));
  Theorem sub=use_truth(set_law("transitive-successor-subset",i,v->length),trans);
  sub=unique_rewrite(iIn,logic_eq_symmetry(sub));
  Theorem second=path_from_truth(path_from_truth(logic_from_truth(k,proof_equation(
    set_subset_eliminate(sj,si,v->length))),sub),sjIn);

  Symbol graph=norm(v->word),a=at(graph,j),b=at(graph,sj);
  Theorem aIn=order_at_range(v->word,j,first,under(k,proof_refl(a)));
  Theorem bIn=order_at_range(v->word,sj,second,under(k,proof_refl(b)));
  Theorem previous=match(logic_and_right(logic_assume(k)),set_in(a,v->area));
  Theorem property=previous;
  if(v->unique)property=bool_implications_conjoin(previous,path_step_before_end(v,j,first,second));
  Theorem premises=bool_implications_conjoin(aIn,bool_implications_conjoin(bIn,property));
  Symbol endpoints=term(boolean.Pair,a,b);
  Theorem close=path_from_truth(fol_all_eliminate(logic_weaken(k,v->invariant),endpoints),premises);
  ConsPath view={.op=require_list_path(state),.body=v->predicate,.indices={.succ=v->successor}};
  Theorem link=path_read(&view,v->word,j,v->path,first,second);
  link=fol_rewrite(link,path_value_view(v->predicate,endpoints));
  Theorem reached=path_from_truth(close,link);
  return fol_all_intro(inductionRow,logic_curry(logic_curry(match(reached,step.y))));
}

static Theorem path_range_closure(bool simple){
  const char *name=simple?"list-simple-path-closed-range":"list-path-closed-range";
  Symbol op=definition_require(state,&list_challenge(name)->recipe);
  ThmBody rule=app(get_thm(opened(op,X,Y))->f,boolean.Impl);
  Symbol w=unary(boolean.P0,X),a=unary(boolean.P1,X),b=context.Bvar0,g=rule.x;
  Symbol range=fun_image(norm(w)),n=len(w);
  Theorem assumptions=logic_assume(g),rest=simple?logic_and_right(assumptions):assumptions,data=logic_and_right(rest);
  PathRange v={.word=w,.area=a,.length=n,.predicate=Y,.successor=require_successor(state),
    .unique=simple?logic_and_left(assumptions):0,.path=logic_and_left(rest),.head=logic_and_left(data),.invariant=logic_and_right(data)};
  Symbol x=set_subset_witness(range,a),h=both(g,set_in(x,range)),i;
  Theorem found=list_range_witness(state,w,x,logic_and_right(logic_assume(h)),&i);
  Theorem bound=logic_and_left(found);
  Symbol body=set_in(at(ctx_lift(norm(w)),b),ctx_lift(a));
  Theorem induct=logic_from_truth(h,truth("bounded-induction",i,body));
  ThmBody input=app(app(get_thm(induct)->y,boolean.Impl).x,boolean.And);
  ThmBody others=app(input.y,boolean.And);
  Theorem base=fol_rewrite_reverse(logic_weaken(h,v.head),path_value_view(body,boolean.False));
  Theorem rows=path_range_step(&v,i,bound,others.y);
  Theorem natural=number_in(n,i,length_nat(w,h),bound);
  Theorem result=path_from_truth(induct,bool_implications_conjoin(natural,bool_implications_conjoin(base,rows)));
  result=fol_rewrite(result,path_value_view(body,i));
  result=unique_change_point(result,a,logic_eq_symmetry(logic_and_right(found)));
  return match(set_subset_intro(range,a,logic_curry(result)),rule.y);
}

static Theorem simple_path_closed_range(void){return path_range_closure(true);}
static Theorem path_closed_range(void){return path_range_closure(false);}

static Theorem path_value_successor(void){
  Symbol op=definition_require(state,&list_challenge("list-path-value-successor")->recipe);
  ThmBody rule=app(get_thm(opened(op,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,w=unary(boolean.P0,X),i=unary(boolean.P1,X),n=len(w),succ=require_successor(state);
  Symbol j=unary(succ,i),entry=at(norm(w),i),last=term(require_list_last_or(state),w,boolean.False);
  Theorem given=logic_assume(g),rest=logic_and_right(given),inside=logic_and_left(rest);
  Theorem natural=number_in(n,i,length_nat(w,g),inside);
  LinkedCycle indices={.w=w,.n=n,.succ=succ};
  Theorem possibilities=next_possibilities(&indices,i,inside,natural);
  Symbol test=set_in(j,n),eq=eq_value(j,n),yes=both(g,test),no=both(g,eq);
  Theorem value=use_truth(truth("list-last-at-index",X,boolean.False),
    bool_implications_conjoin(logic_weaken(no,natural),logic_eq_symmetry(logic_and_right(logic_assume(no)))));
  Theorem incorrect=match(logic_eq_symmetry(value),eq_value(entry,last));
  Theorem distinct=match(logic_weaken(no,logic_and_right(rest)),neg(get_thm(incorrect)->y));
  Theorem unreachable=logic_contradiction(incorrect,distinct,test);
  Theorem bounded=logic_or_cases(match(possibilities,term(boolean.Or,test,eq)),logic_and_right(logic_assume(yes)),unreachable);
  ConsPath reader={.op=require_list_path(state),.body=Y,.indices={.succ=succ}};
  Theorem step=path_read(&reader,w,i,logic_and_left(given),inside,bounded);
  Theorem result=bool_implications_conjoin(bounded,step);
  return match(result,rule.y);
}

static Theorem simple_path_value_predecessor(void){
  Symbol op=definition_require(state,&list_challenge("list-simple-path-value-predecessor")->recipe);
  ThmBody rule=app(get_thm(opened(op,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,w=unary(boolean.P0,X),i=unary(boolean.P1,X),n=len(w),succ=require_successor(state);
  Symbol j=set_bigunion(i),sj=unary(succ,j),f=norm(w),test=eq_value(i,boolean.False),h=both(g,test);
  Theorem given=logic_assume(g),rest=logic_and_right(given),bounds=logic_and_right(rest),index=logic_and_left(bounds);
  index=match(index,set_in(i,n));
  Theorem zero=logic_and_right(logic_assume(h));
  Theorem reads=arg(require_graph_apply(state),zero,f,true);
  Theorem positive=unique_refute(test,reads,logic_weaken(h,logic_and_right(bounds)));
  Theorem nNat=length_nat(w,g),iNat=number_in(n,i,nNat,index);
  Theorem predecessor=use_truth(set_law("nat-predecessor",i,Y),bool_implications_conjoin(iNat,positive));
  Theorem size=match(logic_and_right(predecessor),eq_value(sj,i));
  Theorem jIn=unique_change_set(successor_self_member(j,g),size,j);
  Theorem ord=ord_of_natural(n,nNat);
  Theorem trans=logic_and_left(fol_rewrite(ord,opened(require_ordinal(state),n,n)));
  trans=match(trans,set_subset(set_bigunion(n),n));
  Theorem first=set_theory_transitive_member(n,i,j,trans,index,jIn);
  Theorem second=unique_change_point(index,n,logic_eq_symmetry(size));
  PathRange v={.word=w,.length=n,.successor=succ,.unique=logic_and_left(rest)};
  Theorem beforeLast=path_step_before_end(&v,j,first,second);
  ConsPath reader={.op=require_list_path(state),.body=Y,.indices={.succ=succ}};
  Theorem step=path_read(&reader,w,j,logic_and_left(given),first,second);
  Theorem pairs=preserve_path_pair(under(g,proof_refl(at(f,j))),arg(require_graph_apply(state),size,f,true));
  Symbol endpoints=term(boolean.Pair,at(f,j),at(f,i));
  Theorem link=path_change(Y,step,pairs,endpoints);
  link=fol_rewrite(link,path_value_view(Y,endpoints));
  Theorem payload=bool_implications_conjoin(first,bool_implications_conjoin(size,bool_implications_conjoin(beforeLast,link)));
  return fol_exists_intro(rule.y,j,payload);
}
