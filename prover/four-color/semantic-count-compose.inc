/* The constructor equations express sums of multiplicity-preserving
 * fitting counts. Their pointwise applications share one observation. */
static Symbol fit_count(const Charge *c,Symbol list,Symbol obs) {
  return term(c->count,unary(c->length,list),pair(list,obs));
}
static Theorem two_values(Symbol op,Theorem first,Theorem second) {
  ThmBody f=view(get_thm(first)->y,equality_axioms.Eq),s=view(get_thm(second)->y,equality_axioms.Eq);
  Theorem a=fol_object_congruence(first,term(op,context.Bvar0,ctx_lift(s.x)));
  Theorem b=fol_object_congruence(second,term(op,ctx_lift(f.y),context.Bvar0));
  return logic_eq_transitive(a,b);
}
static Theorem sum_counts(const Charge *c,Symbol left,Symbol right,Symbol obs,bool cons) {
  Symbol full=require_local_pattern_count(c->s),cat=require_list_concat(c->s),construct=require_list_cons(c->s);
  Symbol first=cons?term(construct,left,boolean.False):left;
  Theorem equality=exact(four_color_finitary_fact(c->s,"local-fit-count-concat",pair(first,right),obs));
  if(cons) {
    Theorem relation=list_equation(c->s,"list-cons-concat",pair(left,boolean.False),right);
    Theorem nil=list_equation(c->s,"list-concat-empty-left",right,Y);
    relation=chain(relation,proof_congruence(construct,proof_refl(left),nil));
    relation=chain(relation,list_equation(c->s,"list-cons-normalized",left,right));
    Theorem change=proof_congruence(full,proof_symm(relation),proof_refl(obs));
    equality=chain(change,equality);
  }
  Symbol list=term(cons?construct:cat,left,right);
  equality=chain(proof_symm(opened(full,list,obs)),equality);
  return chain(equality,proof_congruence(c->add,opened(full,first,obs),opened(full,right,obs)));
}

static Theorem count_join(const Charge *c,ThmBody statement,bool upper,bool cons) {
  Symbol op=upper?c->upper:c->lower;
  ThmBody output=view(statement.y,op);
  Theorem definition=opened(op,output.x,output.y);
  Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(statement.x,point.x),guard=statement.x;
  Theorem assumptions=logic_extract(g,guard),allowed=logic_extract(g,point.x);
  Symbol l=p0(p0(Y)),r=p0(p1(Y)),bound_l=p1(p0(Y)),bound_r=p1(p1(Y));
  Symbol left=cons?term(require_list_cons(c->s),l,boolean.False):l;
  Symbol u=unary(c->norm,bound_l),v=unary(c->norm,bound_r);
  Symbol a=fit_count(c,left,obs),b=fit_count(c,r,obs);
  Theorem na=counted_natural(c,left,obs,g),nb=counted_natural(c,r,obs,g);
  Theorem nu=norm_natural(c,bound_l,g),nv=norm_natural(c,bound_r,g);
  Theorem round=rounded(c,X,obs);
  Theorem first=logic_and_left(assumptions),second=logic_and_right(assumptions);
  ThmBody first_input=view(get_thm(first)->y,op),second_input=view(get_thm(second)->y,op);
  Theorem one=state_at(op,first_input.x,first_input.y,obs,first,allowed,round);
  Theorem two=state_at(op,second_input.x,second_input.y,obs,second,allowed,round);
  if(upper) {
    one=integer_bound(c,a,u,na,nu,one);
    two=integer_bound(c,b,v,nb,nv,two);
  } else {
    one=integer_bound(c,u,a,nu,na,one);
    two=integer_bound(c,v,b,nv,nb,two);
  }
  Theorem increasing=integer_le_add(c->s,upper?a:u,upper?u:a,upper?b:v,upper?v:b);
  Theorem inequality=use(increasing,bool_implications_conjoin(one,two));
  Symbol count_sum=term(c->int_add,a,b),allow_sum=term(c->int_add,u,v),limit=term(c->add,u,v);
  Theorem nn=sum_natural(c,a,b,na,nb),nl=sum_natural(c,u,v,nu,nv);
  Theorem count_view=sum_view(c,a,b,na,nb),limit_view=sum_view(c,u,v,nu,nv);
  Theorem result=upper?equal_sum_compare(c,count_sum,allow_sum,count_view,limit_view,nn,nl):
    equal_sum_compare(c,allow_sum,count_sum,limit_view,count_view,nl,nn);
  result=fol_eq_rewrite_bounded(inequality,logic_eq_symmetry(result),NULL);

  Theorem count_eq=under(g,proof_symm(sum_counts(c,l,r,obs,cons)));
  Theorem natural_limit=fol_eq_rewrite_bounded(nl,fol_object_congruence(logic_eq_symmetry(limit_view),
    unary(c->nat,context.Bvar0)),NULL);
  Theorem limit_eq=logic_eq_symmetry(normalize(c,limit,natural_limit));
  Theorem replace=upper?two_values(c->lt,limit_eq,count_eq):two_values(c->lt,count_eq,limit_eq);
  result=fol_eq_rewrite_bounded(result,logic_eq_argument(boolean.Not,replace,boolean.False,false),NULL);
  result=fol_align_conclusion(result,point.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem zero_count(const Charge *c,Symbol list,Symbol obs,Theorem upper) {
  Symbol zero=boolean.False,g=get_thm(upper)->x,value=fit_count(c,list,obs);
  Theorem number=counted_natural(c,list,obs,g),zero_nat=logic_from_truth(g,named(c,"nat-zero",X,Y,false));
  Theorem test=opened(c->lt,unary(c->norm,zero),value);
  upper=fol_rewrite(upper,proof_diagonal_congruence(boolean.Not,test));
  Theorem read=logic_eq_congruence(sets.In,normalize(c,zero,zero_nat),normalize(c,value,number));
  upper=fol_eq_rewrite_bounded(upper,logic_eq_argument(boolean.Not,read,boolean.False,false),NULL);
  Theorem ord=logic_and_left(fol_rewrite(number,opened(c->nat,value,value)));
  Theorem strictly_positive=use(named(c,"ordinal-zero-order",value,Y,false),ord);
  upper=fol_eq_rewrite_bounded(upper,logic_eq_argument(boolean.Not,strictly_positive,boolean.False,false),NULL);
  Theorem double_negative=proof_symm(proof_equation(proof_instantiate(boolean.involution,eq_value(value,zero),Y)));
  return fol_rewrite(upper,double_negative);
}
static Theorem sum_zero(const Charge *c,Symbol value,Theorem natural) {
  Symbol g=get_thm(natural)->x,zero=boolean.False,rhs=unary(c->norm,Y);
  Theorem base=four_color_structural_law(c->s,"add-zero",term(c->add,zero,Y),rhs);
  base=proof_equation(proof_template_instantiate(base,X,value));
  return logic_eq_transitive(under(g,base),normalize(c,value,natural));
}

static Theorem count_residual(const Charge *c,ThmBody statement,const char *name) {
  Symbol same=require_local_count_equivalent(c->s);
  ThmBody output=view(statement.y,same);
  Theorem definition=opened(same,output.x,output.y);
  Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(statement.x,point.x);
  Theorem assumptions=logic_extract(local,statement.x),allowed=logic_extract(local,point.x);
  Theorem state_round=rounded(c,X,obs);
  Symbol head=p0(p0(Y)),tail=p1(p0(Y)),rest=p1(Y),result_old,result_new=rest;
  bool drop=!strcmp(name,"semantic-count-drop"),join=!strcmp(name,"semantic-count-join");
  Symbol cons=require_list_cons(c->s),cat=require_list_concat(c->s);
  result_old=term(join?cat:cons,head,tail);
  Theorem value=under(local,sum_counts(c,head,tail,obs,!join));
  if(drop) {
    Symbol one=term(cons,head,boolean.False),old=fit_count(c,tail,obs);
    Theorem no_fit=state_at(c->upper,X,pair(one,boolean.False),obs,logic_and_left(assumptions),allowed,state_round);
    Theorem zero=zero_count(c,one,obs,no_fit);
    Theorem ignored=fol_object_congruence(zero,term(c->add,context.Bvar0,ctx_lift(old)));
    value=logic_eq_transitive(value,ignored);
    value=logic_eq_transitive(value,sum_zero(c,old,counted_natural(c,tail,obs,local)));
    Theorem same_tail=state_at(same,X,pair(tail,rest),obs,logic_and_right(assumptions),allowed,state_round);
    value=logic_eq_transitive(value,same_tail);
  } else {
    Symbol a=join?p0(rest):head,b=join?p1(rest):rest;
    Theorem left=join?state_at(same,X,pair(head,a),obs,logic_and_left(assumptions),allowed,state_round):
      under(local,proof_refl(fit_count(c,term(cons,head,boolean.False),obs)));
    Theorem right=state_at(same,X,pair(tail,b),obs,join?logic_and_right(assumptions):assumptions,allowed,state_round);
    value=logic_eq_transitive(value,two_values(c->add,left,right));
    value=logic_eq_transitive(value,under(local,proof_symm(sum_counts(c,a,b,obs,!join))));
    result_new=term(join?cat:cons,a,b);
  }
  value=fol_align_conclusion(value,eq_value(fit_count(c,result_old,obs),fit_count(c,result_new,obs)));
  value=fol_align_conclusion(value,point.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(value)),definition);
}

static bool count_composition(const char *name) {
  return !strcmp(name,"semantic-upper-join")||!strcmp(name,"semantic-lower-join")||
    !strcmp(name,"semantic-upper-cons")||!strcmp(name,"semantic-lower-cons")||
    !strcmp(name,"semantic-count-drop")||!strcmp(name,"semantic-count-keep")||
    !strcmp(name,"semantic-count-join");
}

static Theorem derived_count(const Charge *c,Symbol formula,const char *name) {
  ThmBody rule=view(formula,boolean.Impl);
  Symbol g=rule.x;
  Theorem given=logic_assume(g);
  if(!strcmp(name,"semantic-count-upper")) {
    Symbol residual=p1(Y),limit=unary(c->length,residual),same=require_local_count_equivalent(c->s);
    ThmBody goal=view(rule.y,c->upper);
    Theorem definition=opened(c->upper,goal.x,goal.y);
    Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
    ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
    Symbol local=both(g,point.x);
    Theorem allowed=logic_extract(local,point.x),round=rounded(c,X,obs);
    Theorem upper=logic_from_truth(local,proof_equation(four_color_finitary_fact(c->s,"semantic-upper-default",X,residual)));
    Theorem inequality=state_at(c->upper,X,pair(residual,limit),obs,upper,allowed,round);
    Theorem equal=state_at(same,X,Y,obs,logic_weaken(local,given),allowed,round);
    ThmBody order=view(view(get_thm(inequality)->y,boolean.Not).x,c->lt);
    Symbol conclusion=no(term(c->lt,ctx_lift(order.x),context.Bvar0));
    Theorem result=fol_eq_rewrite_bounded(inequality,fol_object_congruence(logic_eq_symmetry(equal),conclusion),NULL);
    return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,point.y))),definition);
  }
  Symbol head=p0(p0(Y)),index=p1(p0(Y)),tail=p0(p1(Y)),rest=p1(p1(Y));
  Theorem missing=use(four_color_finitary_fact(c->s,"semantic-upper-disjoint",X,pair(head,index)),logic_and_left(given));
  Theorem premises=bool_implications_conjoin(missing,logic_and_right(given));
  return use(four_color_finitary_fact(c->s,"semantic-count-drop",X,pair(pair(head,tail),rest)),premises);
}

static Theorem prove_count_composition(const Charge *c,Symbol formula,const char *name) {
  ThmBody rule=view(formula,boolean.Impl);
  if(!strncmp(name,"semantic-count-",15))return count_residual(c,rule,name);
  bool upper=!strncmp(name,"semantic-upper-",15),cons=!strcmp(name+15,"cons");
  return count_join(c,rule,upper,cons);
}
