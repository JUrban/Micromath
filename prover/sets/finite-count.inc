/* A structural counter is the cardinality of the indices at which its
 * predicate holds. Keep both finiteness and cardinality in one induction;
 * finite-subset and a second natural-cardinality induction are unnecessary. */
static Symbol fc_pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol fc_rebase(Symbol body){return ctx_comp(body,ctx_keep(context.Tail));}
static Theorem fc_chain(Theorem a,Theorem b){
 a=proof_equation(a);b=proof_equation(b);ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem fc_under(Symbol g,Theorem eq){return logic_from_truth(g,proof_equation(eq_introduce(proof_equation(eq))));}
static ThmBody fc_view(Symbol x,Symbol op){
 if(x==op)return (ThmBody){x,op,X,theory_node(op).unary?X:Y};
 ThmBody d=*get_thm(theory_node(x).definition);theory_require(d.f==op,"finite count term");return d;
}
static Theorem fc_eq_chain(Theorem a,Theorem b){
 ThmBody x=fc_view(get_thm(a)->y,equality_axioms.Eq),y=fc_view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,fc_under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem fc_rewrite(Theorem fact,Theorem eq){return logic_eq_rewrite(matched(fact,fc_view(get_thm(eq)->y,equality_axioms.Eq).x),eq);}
static Theorem fc_exact(Theorem t){
 t=proof_equation(t);ThmBody e=fc_view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem fc_law(const char*name,bool arith,Symbol a,Symbol b){
 const DefinitionChallenge*c=arith?arithmetic_challenge(name):set_theory_challenge(name);
 return formula_fact(c,arith?require_arithmetic_theorem:require_set_theory_theorem,a,b,
   get_thm(opened(definition_require(state,&c->recipe),a,b))->f);
}
static Theorem fc_cardinal(const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=cardinal_challenge(name);
 return formula_fact(c,require_cardinal_theorem,a,b,get_thm(opened(definition_require(state,&c->recipe),a,b))->f);
}
static Theorem fc_use(Theorem law,Theorem fact){return apply(logic_from_truth(get_thm(fact)->x,proof_equation(law)),fact);}
static Symbol fc_step(Symbol predicate){
 Symbol b=context.Bvar0,k=unary(boolean.P0,b),v=unary(boolean.P1,b);
 return ite(ctx_let(k,fc_rebase(predicate)),unary(require_natural_successor(state),v),v);
}
static Symbol fc_count(Symbol n,Symbol predicate){return term(require_natural_recursion(state),fc_pair(boolean.False,n),fc_step(predicate));}
static Symbol fc_claim(Symbol n,Symbol predicate){
 Symbol selected=set_select(n,predicate);
 return and(is_finite(selected),eq_value(cardinality(selected),fc_count(n,predicate)));
}
static Theorem fc_selected(Theorem yes,Symbol a,Symbol b){
 Symbol c=get_thm(yes)->y;
 Theorem t=fc_chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 return fc_use(proof_equation(eq_conditional_intro(c,ite(c,a,b),a,t)),logic_rewrite(yes,logic_proposition(c)));
}
static Theorem fc_select_no(Theorem no,Symbol c,Symbol a,Symbol b){
 return fc_eq_chain(fc_under(get_thm(no)->x,proof_symm(ite_swap(c,b,a))),fc_selected(no,b,a));
}
static Theorem fc_successor(Symbol n,Theorem natural){
 Theorem normal=fc_use(fc_law("to-nat-identity",true,n,Y),natural);
 return fc_eq_chain(fc_under(get_thm(natural)->x,opened(require_natural_successor(state),n,n)),fol_object_congruence(normal,succ(context.Bvar0)));
}
static Theorem fc_induction_step(Symbol n,Theorem number,Theorem hypothesis){
 Symbol g=get_thm(number)->x,z=boolean.False,predicate=Y,old=set_select(n,predicate),
  inserted=set_union2(old,set_singleton(n)),value=ctx_let(n,predicate),c=ite_round(value),r=fc_count(n,predicate),nr=fc_count(succ(n),predicate),
  ns=unary(require_natural_successor(state),r);
 hypothesis=matched(hypothesis,fc_claim(n,predicate));Theorem finite=logic_and_left(hypothesis),ih=logic_and_right(hypothesis);
 // Selection excludes its own natural endpoint by regularity, independently
 // of whether the predicate is rounded or the entries are ordered.
 Symbol member=set_in(n,old),h=and(g,member);
 Theorem m=logic_rewrite(logic_extract(h,member),set_select_membership(n,n,predicate));
 Theorem no=refute_last(logic_and_left(m),logic_from_truth(h,fc_law("membership-irreflexive",false,n,Y)));
 Theorem added=fc_use(fc_cardinal("finite-insert",old,n),bool_implications_conjoin(finite,no));
 Theorem selected=fc_chain(proof_congruence(require_select(state),opened(require_successor(state),n,n),proof_refl(predicate)),set_select_insert(n,predicate,n));
 selected=fc_chain(selected,proof_symm(ite_round_condition(value,inserted,old)));
 Theorem rec=fc_use(fc_law("nat-recursion-successor",false,fc_pair(z,n),fc_step(predicate)),number);
 ThmBody e=fc_view(get_thm(rec)->y,equality_axioms.Eq),call=fc_view(e.y,context.Let);
 rec=fc_eq_chain(rec,fc_under(g,fol_value(call.x,call.y)));
 rec=matched(rec,eq_value(nr,ite(value,ns,r)));
 rec=fc_eq_chain(rec,fc_under(g,proof_symm(ite_round_condition(value,ns,r))));
 Theorem result[2];
 for(unsigned yes=0;yes<2;++yes){
  Symbol condition=yes?c:not(c),branch=and(g,condition);
  Theorem sv=yes?fc_selected(logic_extract(branch,c),inserted,old):fc_select_no(logic_extract(branch,not(c)),c,inserted,old);
  sv=fc_eq_chain(fc_under(branch,selected),sv);
  Theorem fin=logic_weaken(branch,yes?logic_and_left(added):finite);
  fin=fc_rewrite(fin,fol_object_congruence(logic_eq_symmetry(sv),is_finite(context.Bvar0)));
  Theorem cv=fol_object_congruence(sv,cardinality(context.Bvar0));
  if(yes){
   cv=fc_eq_chain(cv,logic_weaken(branch,logic_and_right(added)));
   cv=fc_eq_chain(cv,logic_eq_symmetry(fc_successor(cardinality(old),logic_weaken(branch,finite))));
   cv=fc_eq_chain(cv,fol_object_congruence(logic_weaken(branch,ih),unary(require_natural_successor(state),context.Bvar0)));
  }else cv=fc_eq_chain(cv,logic_weaken(branch,ih));
  Theorem rv=yes?fc_selected(logic_extract(branch,c),ns,r):fc_select_no(logic_extract(branch,not(c)),c,ns,r);
  rv=fc_eq_chain(logic_weaken(branch,rec),rv);cv=fc_eq_chain(cv,logic_eq_symmetry(rv));
  result[yes]=bool_implications_conjoin(fin,cv);
 }
 Symbol alternatives=term(boolean.Or,c,not(c));
 Theorem cases=logic_from_truth(g,proof_symm(boolean_equation(alternatives,boolean.True,1,&c)));
 return logic_or_cases(cases,result[1],result[0]);
}
static Theorem natural_filter_data_build(void*unused){
 (void)unused;
 FolOperator ops[]={{require_select(state),2,2},{require_cardinality(state),0,1},{require_natural_recursion(state),2,2},
  {require_natural_successor(state),0,1},{require_successor(state),0,1},{require_natural(state),0,1},{require_to_nat(state),0,1}};
 FolFold folds[7];fol_operators_begin(folds,7,ops);
 Symbol z=boolean.False,b=context.Bvar0;
 Theorem empty=set_select_empty(Y),finite=logic_from_truth(boolean.True,fc_cardinal("finite-empty",X,Y));
 finite=fc_rewrite(finite,fol_object_congruence(fc_under(boolean.True,proof_symm(empty)),is_finite(b)));
 Theorem count=fc_chain(proof_diagonal_congruence(require_cardinality(state),empty),fc_exact(fc_cardinal("cardinality-empty",X,Y)));
 Theorem rec=fc_exact(fc_law("nat-recursion-zero",false,z,fc_step(Y)));
 count=fc_chain(count,proof_symm(rec));
 Theorem base=logic_close(bool_implications_conjoin(finite,fc_under(boolean.True,count)));
 Symbol predicate=fc_claim(b,fc_rebase(Y));
 Theorem all=arithmetic_natural_induction(state,predicate,base,fc_induction_step,require_to_nat(state));
 Symbol n=unary(require_to_nat(state),X);
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,all),n);
 at=apply(at,logic_from_truth(boolean.True,fc_law("to-nat-closed",true,X,Y)));
 at=matched(at,fc_claim(n,Y));
 Theorem out=proof_equation(logic_close(at));
 fol_operators_end(folds,7);return out;
}
static Theorem natural_filter_data(void){
 Symbol n=unary(require_to_nat(state),X);
 return lemma_require("cardinality.natural-filter-data.v1",(ThmBody){boolean.True,fc_claim(n,Y),X,Y},natural_filter_data_build,NULL);
}
static Theorem natural_filter_count(void){
 return logic_close(logic_and_right(logic_from_truth(boolean.True,natural_filter_data())));
}
static Theorem natural_filter_valid(void){
 return logic_close(logic_and_left(logic_from_truth(boolean.True,natural_filter_data())));
}

/* Removing the first test from a finite count. The proof commutes two
 * conditional increments, rather than splitting on all predicate values. */
static Symbol fc_shift(Symbol p){return ctx_let(succ(context.Bvar0),fc_rebase(p));}
static Symbol fc_increment(Symbol c,Symbol value){
 return ite(c,unary(require_natural_successor(state),value),value);
}
static Theorem fc_increment_commute(Symbol c,Symbol d,Symbol value){
 Symbol op=require_natural_successor(state),next=unary(op,value),twice=unary(op,next);
 Theorem left=ite_rewrite(proof_refl(c),fol_ite_argument(op,d,next,value,X,false),proof_refl(fc_increment(d,value)));
 left=fc_chain(left,ite_interchange(c,d,twice,next,next,value));
 Theorem right=ite_rewrite(proof_refl(d),fol_ite_argument(op,c,next,value,X,false),proof_refl(fc_increment(c,value)));
 return fc_chain(left,proof_symm(right));
}
static Theorem fc_count_next(Symbol n,Symbol predicate,Theorem number){
 Theorem t=fc_use(fc_law("nat-recursion-successor",false,fc_pair(boolean.False,n),fc_step(predicate)),number);
 return fc_eq_chain(t,fc_under(get_thm(number)->x,fol_value(fc_pair(n,fc_count(n,predicate)),fc_step(predicate))));
}
static Symbol fc_shift_claim(Symbol n,Symbol p){
 return eq_value(fc_count(succ(n),p),fc_increment(ctx_let(boolean.False,p),fc_count(n,fc_shift(p))));
}
static Theorem fc_shift_step(Symbol n,Theorem number,Theorem hypothesis){
 Symbol g=get_thm(number)->x,p=Y,head=ctx_let(boolean.False,p),test=ctx_let(succ(n),p),
  tail=fc_count(n,fc_shift(p)),op=require_natural_successor(state);
 hypothesis=matched(hypothesis,fc_shift_claim(n,p));
 Theorem sn=fc_use(fc_law("nat-successor",false,n,Y),number);
 Theorem left=fc_count_next(succ(n),p,sn);
 left=fc_eq_chain(left,fol_object_congruence(hypothesis,fc_increment(ctx_lift(test),context.Bvar0)));
 left=fc_eq_chain(left,fc_under(g,fc_increment_commute(test,head,tail)));
 Theorem right=fc_count_next(n,fc_shift(p),number);
 right=fc_eq_chain(right,fc_under(g,ite_rewrite(fol_value(n,fc_shift(p)),proof_refl(unary(op,tail)),proof_refl(tail))));
 right=fol_object_congruence(right,fc_increment(ctx_lift(head),context.Bvar0));
 return fc_eq_chain(left,logic_eq_symmetry(right));
}
static Theorem fc_count_as_cardinal(Symbol n,Symbol p,Theorem number){
 Symbol g=get_thm(number)->x;
 Theorem normal=fc_use(fc_law("to-nat-identity",true,n,Y),number);
 Theorem t=fc_under(g,fc_exact(fc_cardinal("natural-filter-count",n,p)));
 Symbol body=cardinality(set_select(context.Bvar0,fc_rebase(p)));
 t=fc_eq_chain(logic_eq_symmetry(fol_object_congruence(normal,body)),t);
 return fc_eq_chain(t,fol_object_congruence(normal,fc_count(context.Bvar0,fc_rebase(p))));
}
static Theorem natural_filter_shift(void){
 Symbol z=boolean.False,p=Y,op=require_natural_successor(state),rec=require_natural_recursion(state);
 FolOperator ops[]={{require_select(state),2,2},{require_cardinality(state),0,1},
  {rec,2,2},{op,0,1},{require_successor(state),0,1},{require_natural(state),0,1},{require_to_nat(state),0,1}};
 FolFold folds[7],data;fol_operators_begin(folds,7,ops);fol_fold_function_data_begin(&data,rec);
 Theorem number=logic_from_truth(boolean.True,fc_law("nat-zero",false,X,Y));
 Theorem zero=fc_exact(fc_law("nat-recursion-zero",false,z,fc_step(p))),
  shifted=fc_exact(fc_law("nat-recursion-zero",false,z,fc_step(fc_shift(p))));
 Theorem base=fc_exact(logic_close(fc_count_next(z,p,number)));
 base=fc_chain(base,ite_rewrite(proof_refl(ctx_let(z,p)),proof_diagonal_congruence(op,zero),zero));
 Theorem rhs=ite_rewrite(proof_refl(ctx_let(z,p)),proof_diagonal_congruence(op,shifted),shifted);
 base=fc_chain(base,proof_symm(rhs));
 Theorem all=arithmetic_natural_induction(state,fc_shift_claim(context.Bvar0,fc_rebase(p)),
   proof_equation(eq_introduce(base)),fc_shift_step,require_to_nat(state));
 Symbol g=unary(require_natural(state),X);
 Theorem natural=logic_assume(g),at=fol_all_eliminate(logic_from_truth(g,all),X);
 at=fol_apply_bounded(at,natural,NULL);at=matched(at,fc_shift_claim(X,p));
 Theorem next=fc_use(fc_law("nat-successor",false,X,Y),natural);
 Theorem result=fc_eq_chain(fc_count_as_cardinal(succ(X),p,next),at);
 Theorem tail=fc_count_as_cardinal(X,fc_shift(p),natural);
 result=fc_eq_chain(result,fol_object_congruence(logic_eq_symmetry(tail),fc_increment(ctx_lift(ctx_let(z,p)),context.Bvar0)));
 fol_fold_end(&data);fol_operators_end(folds,7);return result;
}
static Theorem natural_filter_successor(void){
 Symbol g=unary(require_natural(state),X),p=Y,rec=require_natural_recursion(state);
 FolOperator ops[]={{require_select(state),2,2},{require_cardinality(state),0,1},
  {rec,2,2},{require_natural_successor(state),0,1},{require_successor(state),0,1},
  {require_natural(state),0,1},{require_to_nat(state),0,1}};
 FolFold folds[7],data;fol_operators_begin(folds,7,ops);fol_fold_function_data_begin(&data,rec);
 Theorem number=logic_assume(g),next=fc_use(fc_law("nat-successor",false,X,Y),number);
 Theorem result=fc_eq_chain(fc_count_as_cardinal(succ(X),p,next),fc_count_next(X,p,number));
 Theorem old=fc_count_as_cardinal(X,p,number);
 result=fc_eq_chain(result,fol_object_congruence(logic_eq_symmetry(old),fc_increment(ctx_lift(ctx_let(X,p)),context.Bvar0)));
 fol_fold_end(&data);fol_operators_end(folds,7);return result;
}
static Theorem natural_filter_restrict(void){
 Symbol n=unary(boolean.P0,Y),p=unary(boolean.P1,Y),g=and(unary(require_natural(state),n),set_subset(n,X)),
   selected=set_select(n,p),nc=require_nat_cardinality(state);
 FolOperator ops[]={{require_select(state),2,2},{require_cardinality(state),0,1},{nc,0,1},{require_natural(state),0,1},{require_to_nat(state),0,1}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem normal=fc_use(fc_law("to-nat-identity",true,n,Y),logic_and_left(logic_assume(g)));
 Theorem finite=logic_from_truth(g,fc_cardinal("natural-filter-valid",n,p));
 finite=fc_rewrite(finite,fol_object_congruence(normal,is_finite(set_select(context.Bvar0,fc_rebase(p)))));
 Theorem same=bool_implication_transitive(logic_and_right(logic_assume(g)),set_select_restrict(n,X,p));
 Theorem result=fol_object_congruence(same,unary(nc,context.Bvar0));
 result=fc_eq_chain(result,fc_under(g,opened(nc,selected,selected)));
 result=fc_eq_chain(result,fc_use(fc_law("to-nat-identity",true,cardinality(selected),Y),finite));
 fol_operators_end(folds,5);return result;
}

/* This is a finite-function fact, independent of sorting, counters, or graph
 * shapes. A proper image would have a strictly smaller cardinality. */
static Theorem finite_injective_endomorphism(void){
 Symbol f=X,a=fun_domain(f),b=fun_image(f),g=and(is_finite(a),and(fun_injective(f),set_subset(b,a))),same=eq_value(b,a),h=and(g,not(same));
 FolFold fold;fol_fold_begin(&fold,require_cardinality(state));
 Theorem bij=bool_implications_conjoin(logic_extract(g,fun_injective(f)),bool_implications_conjoin(fc_under(g,proof_refl(a)),fc_under(g,proof_refl(b))));
 Theorem cards=bool_implication_transitive(bij,cardinal_bijection_cardinality(state,a,b,f));
 Theorem smaller=fc_use(fc_cardinal("finite-proper-subset-cardinality",b,a),
  bool_implications_conjoin(logic_extract(h,is_finite(a)),bool_implications_conjoin(logic_extract(h,set_subset(b,a)),logic_extract(h,not(same)))));
 Theorem self=fc_rewrite(smaller,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,cards)),cardinality(a),false));
 Theorem no=refute_last(self,logic_from_truth(h,fc_law("membership-irreflexive",false,cardinality(a),Y)));
 no=logic_rewrite(no,proof_equation_symm(proof_instantiate(boolean.involution,same,Y)));
 fol_fold_end(&fold);return no;
}

/* Restrict an injection to the inverse image of a predicate. Its image is
 * exactly the predicate-selected original image, not merely a subset. */
static Theorem injective_filter_cardinality(void){
 Symbol f=X,predicate=Y,g=fun_injective(f),body=ctx_let(fun_apply(ctx_lift(f),context.Bvar0),fc_rebase(predicate)),
  a=set_select(fun_domain(f),body),b=set_select(fun_image(f),predicate),r=fun_restrict(f,a);
 FolFold card,select;fol_fold_begin(&card,require_cardinality(state));fol_fold_binder_begin(&select,require_select(state),2);
 Theorem function=logic_and_left(logic_assume(g)),subset=logic_from_truth(g,set_select_subset(fun_domain(f),body));
 Theorem dom=bool_implication_transitive(subset,fun_restrict_domain_exact(f,a)),inj=bool_implication_transitive(logic_assume(g),fun_restrict_injective(f,a));
 Theorem inclusions[2];
 for(unsigned reverse=0;reverse<2;++reverse){
  Symbol source=reverse?b:fun_image(r),target=reverse?fun_image(r):b,y=set_subset_witness(source,target),h=and(g,set_in(y,source)),e;
  Theorem origin,member,pred;
  if(reverse){
   Theorem selected=logic_rewrite(logic_extract(h,set_in(y,b)),set_select_membership(y,fun_image(f),predicate));
   pred=logic_and_right(selected);
   origin=fun_projection_witness(f,y,true,logic_and_left(selected),&e);member=logic_and_left(origin);
  }else{
   origin=fun_projection_witness(r,y,true,logic_extract(h,set_in(y,fun_image(r))),&e);
   Theorem split=logic_rewrite(logic_and_left(origin),fun_restrict_membership(f,a,e));member=logic_and_left(split);
   Theorem selected=select_member(logic_and_right(split),fun_domain(f),body,unary(boolean.P0,e));pred=logic_and_right(selected);
  }
  Symbol x=unary(boolean.P0,e);
  Theorem description=bool_implication_transitive(bool_implications_conjoin(logic_weaken(h,function),member),fun_edge_description(f,e));
  Theorem value=fc_eq_chain(logic_and_right(origin),fol_object_congruence(description,unary(boolean.P1,context.Bvar0)));
  value=matched(value,eq_value(y,fun_apply(f,x)));
  Theorem moved=fol_predicate_congruence(reverse?value:logic_eq_symmetry(value),predicate);
  pred=fc_rewrite(pred,moved);
  Theorem result;
  if(reverse){
   Theorem key=fun_projection_member(f,e,false,member);
   pred=matched(pred,get_thm(fol_evaluate(x,body))->f);
   Theorem selected=rewrite_back(bool_implications_conjoin(key,pred),select_equation(x,fun_domain(f),body));
   Theorem in_r=logic_rewrite_reverse(bool_implications_conjoin(member,selected),fun_restrict_membership(f,a,e));
   result=fun_projection_intro(r,y,e,true,in_r,logic_and_right(origin));
  }else{
   Theorem image=fun_projection_intro(f,y,e,true,member,logic_and_right(origin));
   result=rewrite_back(bool_implications_conjoin(image,pred),set_select_membership(y,fun_image(f),predicate));
  }
  inclusions[reverse]=set_subset_intro(source,target,logic_curry(result));
 }
 Theorem range=logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(fun_image(r),b));
 Theorem law=cardinal_bijection_cardinality(state,a,b,r);
 Theorem premises=bool_implications_conjoin(inj,bool_implications_conjoin(dom,range));
 premises=fol_align_conclusion_bounded(premises,get_thm(law)->x,NULL);
 Theorem proof=bool_implication_transitive(premises,law);
 fol_fold_end(&select);fol_fold_end(&card);return proof;
}
