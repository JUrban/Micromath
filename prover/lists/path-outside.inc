typedef struct {
  Symbol word,set,range,head,body;
  Theorem path,headIn;
} ListOutside;

static Theorem list_outside_member(const ListOutside *v,Symbol x){
  Symbol b=context.Bvar0,predicate=neg(set_in(b,ctx_lift(v->set)));
  Theorem raw=set_select_membership(x,v->range,predicate);
  Theorem value=proof_congruence(boolean.And,proof_refl(set_in(x,v->range)),fol_evaluate(x,predicate));
  return chain(raw,value);
}

static Theorem list_outside_step(const ListOutside *v,Symbol all,Symbol g,bool inside){
  Symbol pair=fol_witness(all,false),x=unary(boolean.P0,pair),y=unary(boolean.P1,pair),b=context.Bvar0;
  ThmBody row=app(get_thm(fol_evaluate(pair,fol_body(all,false)))->f,boolean.Impl),step=app(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),step.x);
  Theorem data=logic_and_right(logic_extract(h,row.x)),from=logic_and_right(data);
  Theorem law=path_value_view(v->body,pair);
  Theorem known=logic_and_right(logic_assume(h)),direct=fol_match(get_thm(known)->y,get_thm(law)->f);
  Theorem via=direct?fol_rewrite(known,direct):fol_rewrite(match(known,get_thm(law)->out),law);
  Theorem result;
  if(inside)result=unique_rewrite(from,via);
  else{
    Theorem old=logic_and_right(fol_rewrite(from,list_outside_member(v,x)));
    Theorem outside=unique_rewrite(old,fol_object_congruence(via,neg(b)));
    Theorem parts=bool_implications_conjoin(logic_and_left(data),outside);
    Theorem membership=list_outside_member(v,y);
    result=fol_rewrite_reverse(match(parts,get_thm(membership)->f),membership);
  }
  return fol_all_intro(all,logic_curry(logic_curry(match(result,step.y))));
}

static Theorem list_outside_closure(const ListOutside *v,Symbol g,bool inside){
  Symbol tested=set_in(v->head,v->set);
  Symbol chosen=inside?v->set:set_difference(v->range,v->set);
  Theorem last=logic_and_right(logic_assume(g));
  Theorem seed;
  if(inside)seed=match(last,tested);
  else{
    Theorem cases=bool_implications_conjoin(logic_weaken(g,v->headIn),match(last,neg(tested)));
    seed=fol_rewrite_reverse(cases,list_outside_member(v,v->head));
  }
  Theorem law=logic_from_truth(g,truth("list-path-closed-range",order_pair(v->word,chosen),v->body));
  ThmBody data=app(app(get_thm(law)->y,boolean.Impl).x,boolean.And);
  Symbol all=app(data.y,boolean.And).y;
  Theorem next=list_outside_step(v,all,g,inside);
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->path),bool_implications_conjoin(seed,next));
  return path_from_truth(law,input);
}

static Theorem list_outside_head(const ListOutside *v,Theorem member){
  Symbol g=get_thm(member)->x,w=v->word,n=len(w),zero=boolean.False,k;
  Theorem where=list_range_witness(state,w,Y,member,&k),bound=logic_and_left(where);
  Theorem nonempty=set_member_nonempty(n,k,match(bound,set_in(k,n)));
  Theorem base=use_truth(set_law("ordinal-zero-order",n,Y),ord_of_natural(n,length_nat(w,g)));
  Theorem first=unique_rewrite(nonempty,logic_eq_symmetry(base));
  Theorem toNormal=under(g,proof_symm(eq_law("list-length-normalized",w,Y)));
  Theorem index=unique_change_set(first,toNormal,zero);
  Theorem typed=logic_from_truth(g,truth("to-list-valid",w,Y));
  return list_index_range(state,norm(w),zero,typed,index);
}

static Theorem list_path_membership_side(bool outside){
  const char *name=outside?"list-path-membership-outside":"list-path-membership-inside";
  Symbol target=definition_require(state,&list_challenge(name)->recipe),b=context.Bvar0;
  Symbol w=unary(boolean.P0,X),S=unary(boolean.P1,X),range=unary(require_function_image(state),norm(w)),zero=boolean.False;
  Symbol p0=unary(boolean.P0,b),p1=unary(boolean.P1,b),test=eq_value(set_in(p0,ctx_lift(S)),set_in(p1,ctx_lift(S)));
  ThmBody rule=app(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;
  Theorem given=logic_assume(g),parts=logic_and_right(given),member=logic_and_left(parts),anchor=logic_and_right(parts);
  ListOutside v={.word=w,.set=S,.range=range,.head=at(norm(w),zero),.body=test,.path=logic_and_left(given)};
  v.headIn=list_outside_head(&v,member);
  Symbol atHead=set_in(v.head,S),a=both(g,atHead),c=both(g,neg(atHead)),allowed=set_difference(range,S);
  Theorem positive=list_outside_closure(&v,a,true);
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(atHead)));
  Theorem negative=list_outside_closure(&v,c,false);
  if(!outside){
    Theorem bound=logic_from_truth(c,proof_equation(set_subset_eliminate(Y,range,allowed)));
    Theorem classified=path_from_truth(path_from_truth(bound,negative),logic_weaken(c,member));
    Theorem off=logic_and_right(fol_rewrite(classified,list_outside_member(&v,Y)));
    Theorem in=match(logic_weaken(c,anchor),set_in(Y,S));
    Theorem impossible=logic_contradiction(in,match(off,neg(get_thm(in)->y)),rule.y);
    return logic_or_cases(cases,match(positive,rule.y),impossible);
  }
  Theorem all=logic_from_truth(a,proof_equation(set_subset_eliminate(Y,range,S)));
  Theorem contradiction=path_from_truth(path_from_truth(all,positive),logic_weaken(a,member));
  Theorem first=logic_contradiction(contradiction,match(logic_weaken(a,anchor),neg(get_thm(contradiction)->y)),rule.y);
  Theorem def=set_disjoint_definition(range,S);
  Symbol every=get_thm(def)->f,x=fol_witness(every,false);
  ThmBody row=app(get_thm(fol_evaluate(x,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=both(c,row.x);
  Theorem bound=logic_from_truth(h,proof_equation(set_subset_eliminate(x,range,allowed)));
  Theorem classified=path_from_truth(path_from_truth(bound,logic_weaken(h,negative)),logic_and_right(logic_assume(h)));
  Theorem off=logic_and_right(fol_rewrite(classified,list_outside_member(&v,x)));
  Theorem second=fol_rewrite_reverse(fol_all_intro(every,logic_curry(match(off,row.y))),def);
  return logic_or_cases(cases,first,match(second,rule.y));
}
static Theorem list_path_membership_outside(void){return list_path_membership_side(true);}
static Theorem list_path_membership_inside(void){return list_path_membership_side(false);}
