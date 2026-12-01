typedef struct {
  Symbol index;
  Theorem member,value;
} ConcatRead;

static ConcatRead concat_lift_index(const ConcatPath *v,Symbol i,Theorem bound,bool right){
  if(!right)return (ConcatRead){i,concat_left_bound(v,i,bound),concat_left_read(v,i,bound)};
  Symbol g=get_thm(bound)->x,j=add(v->n,i);
  return (ConcatRead){j,concat_shift_bound(v,i,bound),concat_right_read(v,j,i,bound,under(g,proof_refl(j)))};
}

static Theorem concat_split_cancel(const ConcatPath *v,const ConsUnique *indices,ConcatRead a,ConcatRead b,
    Theorem same,Theorem injective){
  Symbol w=norm(v->out);
  Theorem values=equal_chain(equal_chain(a.value,same),logic_eq_symmetry(b.value));
  Theorem first=bound_to_domain(indices,0,a.index,a.member);
  Theorem second=bound_to_domain(indices,0,b.index,b.member);
  return cons_cancel(w,a.index,b.index,first,second,values,injective);
}

static Theorem concat_sublist_injective(const ConcatPath *v,const ConsUnique *indices,bool right,Theorem injective){
  Symbol source=right?v->right:v->left,word=norm(source),g=get_thm(injective)->x;
  ConsUnique own=single_list_indices(source);
  InjectiveValues test=value_test(&own,word,0,g);
  Symbol i=test.point[0],j=test.point[1],h=test.local;
  ConcatRead a=concat_lift_index(v,i,test.member[0],right),b=concat_lift_index(v,j,test.member[1],right);
  Theorem same=concat_split_cancel(v,indices,a,b,test.equal,injective);
  if(right){
    Theorem cancel=use_truth(arithmetic("int-add-cancel-left",order_pair(i,j),v->n),same);
    Theorem ni=number_in(v->m,i,logic_weaken(h,v->naturalM),test.member[0]);
    Theorem nj=number_in(v->m,j,logic_weaken(h,v->naturalM),test.member[1]);
    same=equal_chain(equal_chain(logic_eq_symmetry(natural_int(i,ni)),cancel),natural_int(j,nj));
  }
  return injected(&own,0,word,&test,match(same,eq_value(i,j)));
}

static Theorem concat_split_disjoint(const ConcatPath *v,const ConsUnique *indices,Theorem injective){
  Symbol g=get_thm(injective)->x,A=fun_image(v->a),B=fun_image(v->b),i,j;
  Theorem def=set_disjoint_definition(A,B);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=app(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),test=set_in(x,B),k=both(h,test);
  Theorem pickA=list_range_witness(state,v->left,x,logic_extract(k,row.x),&i);
  Theorem pickB=list_range_witness(state,v->right,x,logic_and_right(logic_assume(k)),&j);
  Theorem left=logic_and_left(pickA),right=logic_and_left(pickB);
  ConcatRead a=concat_lift_index(v,i,left,false),b=concat_lift_index(v,j,right,true);
  Theorem agree=equal_chain(logic_eq_symmetry(logic_and_right(pickA)),logic_and_right(pickB));
  Theorem equal=concat_split_cancel(v,indices,a,b,agree,injective);
  Theorem rightSum=sum_right(v->n,v->m,j,logic_weaken(k,v->naturalN),logic_weaken(k,v->naturalM),right);
  Theorem outside=logic_and_right(logic_and_left(rightSum));
  Theorem wrong=unique_change_point(left,v->n,equal);
  Theorem failure=logic_contradiction(wrong,match(outside,neg(get_thm(wrong)->y)),boolean.False);
  Theorem off=fol_rewrite(logic_curry(failure),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(match(off,row.y))),def);
}

static Theorem concat_injective_split(void){
  Symbol left=unary(boolean.P0,X),right=unary(boolean.P1,X),inj=require_injective_function(state);
  Symbol op=definition_require(state,&list_challenge("list-concat-injective-split")->recipe);
  ThmBody rule=app(get_thm(opened(op,X,Y))->f,boolean.Impl);
  ConcatPath v=concat_path_terms(left,right,rule.x);
  ConsUnique indices=single_list_indices(v.out);
  FolFold raw[5];
  fol_unfold_begin(&raw[0],inj);fol_unfold_begin(&raw[1],require_function(state));
  fol_unfold_begin(&raw[2],require_relation(state));fol_unfold_begin(&raw[3],require_inverse(state));
  fol_unfold_begin(&raw[4],require_graph_apply(state));
  Theorem injective=match(logic_assume(rule.x),fun_injective(norm(v.out)));
  Theorem a=concat_sublist_injective(&v,&indices,false,injective);
  Theorem b=concat_sublist_injective(&v,&indices,true,injective);
  Theorem separate=concat_split_disjoint(&v,&indices,injective);
  Theorem result=match(bool_implications_conjoin(a,bool_implications_conjoin(b,separate)),rule.y);
  for(unsigned i=5;i-->0;)fol_fold_end(&raw[i]);
  return result;
}
