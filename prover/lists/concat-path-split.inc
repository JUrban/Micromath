static Theorem concat_left_bound(const ConcatPath *v,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x;
  Theorem either=logic_or_intro(bound,set_in(i,v->shift),false);
  Theorem member=fol_rewrite_reverse(either,set_union2_membership(i,v->n,v->shift));
  Theorem size=equal_chain(logic_weaken(g,v->length),logic_eq_symmetry(logic_weaken(g,v->partition)));
  return unique_change_set(member,logic_eq_symmetry(size),i);
}

static Theorem concat_split_inside(const ConcatPath *v,Symbol body,bool right,Theorem path){
  Symbol word=right?v->right:v->left,op=require_list_path(state),g=get_thm(path)->x;
  Theorem def=opened(op,word,body);
  Symbol all=get_thm(def)->f,i=fol_witness(all,false),j=unary(v->succ,i);
  ThmBody row=app(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem values=logic_and_right(logic_assume(h));
  Theorem a=logic_and_left(values),b=logic_and_right(values),first,second,leftRead,rightRead;
  Symbol start=i;
  if(right){
    start=add(v->n,i);
    Symbol jcat=add(v->n,j),expected=unary(v->succ,start);
    Theorem natural=number_in(v->m,i,logic_weaken(h,v->naturalM),a);
    Theorem shift=match(natural_concat_successor(v,i,natural),eq_value(jcat,expected));
    first=concat_shift_bound(v,i,a);
    second=unique_change_point(concat_shift_bound(v,j,b),len(v->out),shift);
    leftRead=concat_right_read(v,start,i,a,under(h,proof_refl(start)));
    rightRead=concat_right_read(v,expected,j,b,logic_eq_symmetry(shift));
  }else{
    first=concat_left_bound(v,i,a);
    second=concat_left_bound(v,j,b);
    leftRead=concat_left_read(v,i,a);
    rightRead=concat_left_read(v,j,b);
  }
  ConsPath reader={.op=op,.body=body,.indices={.succ=v->succ}};
  Theorem link=path_read(&reader,v->out,start,path,first,second);
  Symbol args=path_pair(word,i,v->succ);
  Theorem target=path_change(body,link,preserve_path_pair(leftRead,rightRead),args);
  return path_intro(&reader,def,target,args);
}

static Theorem concat_split_bridge(const ConcatPath *v,Symbol body,Symbol goal,Theorem path){
  ThmBody gate=app(goal,boolean.Impl);
  Symbol g=get_thm(path)->x,h=both(g,gate.x),z=boolean.False,n=v->n,m=v->m,
    i=set_bigunion(n),j=unary(v->succ,i),final=term(require_list_last_or(state),v->left,z);
  Theorem rows=logic_and_right(logic_assume(h));
  Theorem previous=use_truth(set_law("nat-predecessor",n,Y),
    bool_implications_conjoin(logic_weaken(h,v->naturalN),logic_and_left(rows)));
  Theorem nat=logic_and_left(previous),size=logic_and_right(previous);
  Theorem first=unique_change_set(successor_self_member(i,h),size,i);
  Theorem ordinal=ord_of_natural(m,logic_weaken(h,v->naturalM));
  Theorem positive=use_truth(set_law("ordinal-zero-order",m,Y),ordinal);
  Theorem zeroIn=unique_rewrite(logic_and_right(rows),logic_eq_symmetry(positive));
  Theorem atZero=equal_chain(under(h,exact(arithmetic("int-add-zero-right",n,Y))),natural_int(n,logic_weaken(h,v->naturalN)));
  Theorem same=equal_chain(size,logic_eq_symmetry(atZero));
  Theorem shifted=concat_shift_bound(v,z,zeroIn);
  Theorem second=unique_change_point(shifted,len(v->out),logic_eq_symmetry(same));
  ConsPath reader={.op=require_list_path(state),.body=body,.indices={.succ=v->succ}};
  Theorem edge=path_read(&reader,v->out,i,path,concat_left_bound(v,i,first),second);
  Theorem last=use_truth(truth("list-last-at-index",order_pair(v->left,i),z),bool_implications_conjoin(nat,logic_eq_symmetry(size)));
  Theorem left=equal_chain(concat_left_read(v,i,first),logic_eq_symmetry(last));
  Theorem right=concat_right_read(v,j,z,zeroIn,same);
  Symbol args=order_pair(final,at(v->b,z));
  Theorem result=path_change(body,edge,preserve_path_pair(left,right),args);
  return logic_curry(match(result,gate.y));
}

static Theorem concat_path_split(void){
  Symbol op=definition_require(state,&list_challenge("list-concat-path-split")->recipe);
  ThmBody rule=app(get_thm(opened(op,X,Y))->f,boolean.Impl);
  Symbol left=unary(boolean.P0,X),right=unary(boolean.P1,X),g=rule.x;
  ConcatPath v=concat_path_terms(left,right,g);
  Theorem given=logic_assume(g),a=concat_split_inside(&v,Y,false,given),b=concat_split_inside(&v,Y,true,given);
  Symbol gate=app(app(rule.y,boolean.And).y,boolean.And).y;
  Theorem last=concat_split_bridge(&v,Y,gate,given);
  return match(bool_implications_conjoin(a,bool_implications_conjoin(b,last)),rule.y);
}
