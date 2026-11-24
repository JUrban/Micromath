static void set_parity_folds(FolFold folds[3]) {
  fol_fold_binder_begin(folds,require_natural_recursion(state),2);
  fol_fold_begin(folds+1,require_natural_parity(state));
  fol_fold_begin(folds+2,require_natural_successor(state));
}
static void set_parity_end(FolFold folds[3]) {for(int i=2;i>=0;--i)fol_fold_end(folds+i);}
/* Cardinality-to-parity transport; cardinal enumeration stays opaque here. */
static Theorem set_parity_empty(void) {
  Symbol op=require_set_parity(state),np=require_natural_parity(state),zero=boolean.False,c=cardinality(zero);
  FolFold folds[3];set_parity_folds(folds);
  Theorem card=cardinal_fact("cardinality-empty",zero,zero,eq_value(c,zero));
  card=eq_eliminate(proof_as_application(card,equality_axioms.Eq,c,zero));
  Theorem result=proof_trans(opened(op,zero,zero),proof_diagonal_congruence(np,card));
  Theorem parity=arithmetic_fact("nat-parity-zero",zero,zero,eq_value(unary(np,zero),zero));
  parity=eq_eliminate(proof_as_application(parity,equality_axioms.Eq,unary(np,zero),zero));
  result=eq_introduce(proof_trans(result,parity));set_parity_end(folds);return result;
}
static Theorem set_parity_rounded(void) {
  Symbol op=require_set_parity(state),np=require_natural_parity(state),round=conditional.RoundBool,n=unary(np,cardinality(X));FolFold folds[3];set_parity_folds(folds);
  Theorem result=arithmetic_fact("nat-parity-rounded",cardinality(X),Y,eq_value(unary(round,n),n)),back=proof_symm(opened(op,X,X));
  result=proof_trans(result,proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(round,back),back));set_parity_end(folds);return result;
}
static Theorem set_parity_invariant(void) {
  Symbol op=require_set_parity(state),np=require_natural_parity(state),g=term(require_equipotent(state),X,Y);FolFold folds[3];set_parity_folds(folds);
  Theorem law=cardinal_fact("cardinality-invariant",X,Y,term(boolean.Impl,g,eq_value(cardinality(X),cardinality(Y))));
  Theorem equal=apply(logic_from_truth(g,law),logic_assume(g));equal=fol_object_congruence(equal,unary(np,context.Bvar0));
  equal=logic_rewrite(equal,proof_congruence(equality_axioms.Eq,proof_symm(opened(op,X,X)),proof_symm(opened(op,Y,Y))));set_parity_end(folds);return equal;
}
static Theorem finite_parity_insert(void) {
  Symbol op=require_set_parity(state),np=require_natural_parity(state),n=cardinality(X),insert=set_union2(X,set_singleton(Y)),next=require_natural_successor(state),tn=require_to_nat(state);
  FolFold folds[3];set_parity_folds(folds);
  Symbol g=and(is_finite(X),not(set_in(Y,X))),goal=and(is_finite(insert),eq_value(cardinality(insert),succ(n)));
  Theorem law=cardinal_fact("finite-insert",X,Y,term(boolean.Impl,g,goal)),given=logic_assume(g);
  Theorem increased=logic_and_right(apply(logic_from_truth(g,law),given));
  Theorem fixed=arithmetic_fact("to-nat-identity",n,n,term(boolean.Impl,is_finite(X),eq_value(unary(tn,n),n)));
  fixed=apply(logic_from_truth(g,fixed),logic_and_left(given));
  Theorem nextEqual=fol_object_congruence(fixed,succ(context.Bvar0));
  Theorem nextDef=opened(next,n,n);
  nextEqual=logic_rewrite(matched(nextEqual,eq_value(get_thm(nextDef)->f,succ(n))),proof_congruence(equality_axioms.Eq,proof_symm(nextDef),proof_refl(succ(n))));
  increased=logic_eq_transitive(increased,logic_eq_symmetry(nextEqual));
  Theorem result=fol_object_congruence(increased,unary(np,context.Bvar0));
  Theorem step=logic_from_truth(g,arithmetic_fact("nat-parity-step",n,n,eq_value(unary(np,unary(next,n)),not(unary(np,n)))));
  result=logic_eq_transitive(result,step);
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_symm(opened(op,insert,insert)),proof_diagonal_congruence(boolean.Not,proof_symm(opened(op,X,X)))));
  set_parity_end(folds);return result;
}

static Theorem finite_parity_disjoint_union(void) {
  Symbol op=require_set_parity(state),np=require_natural_parity(state),add=require_integer_add(state),tn=require_to_nat(state),xor=require_xor(state),a=cardinality(X),b=cardinality(Y),joined=set_union2(X,Y),g=and(is_finite(X),and(is_finite(Y),set_disjoint(X,Y)));
  FolFold folds[3],extra[3];set_parity_folds(folds);fol_fold_begin(extra,np);fol_fold_begin(extra+1,xor);fol_fold_begin(extra+2,add);
  Theorem given=logic_assume(g),law=cardinal_fact("finite-disjoint-union",X,Y,term(boolean.Impl,g,and(is_finite(joined),eq_value(cardinality(joined),term(add,a,b)))));
  Theorem card=logic_and_right(apply(logic_from_truth(g,law),given)),result=fol_object_congruence(card,unary(np,context.Bvar0)),fixed[2];Symbol values[]={a,b};Theorem finite[]={logic_and_left(given),logic_and_left(logic_and_right(given))};
  for(unsigned k=0;k<2;++k){Theorem id=arithmetic_fact("to-nat-identity",values[k],values[k],term(boolean.Impl,get_thm(finite[k])->y,eq_value(unary(tn,values[k]),values[k])));fixed[k]=apply(logic_from_truth(g,id),finite[k]);}
  Theorem normalized=fol_object_congruence(fixed[0],term(add,context.Bvar0,ctx_lift(unary(tn,b))));normalized=logic_eq_transitive(normalized,fol_object_congruence(fixed[1],term(add,ctx_lift(a),context.Bvar0)));normalized=fol_object_congruence(normalized,unary(np,context.Bvar0));
  result=logic_eq_transitive(result,logic_eq_symmetry(normalized));
  Theorem sum=arithmetic_fact("nat-parity-add",a,b,eq_value(unary(np,term(add,unary(tn,a),unary(tn,b))),term(xor,unary(np,a),unary(np,b))));result=logic_eq_transitive(result,logic_from_truth(g,sum));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_symm(opened(op,joined,joined)),proof_congruence(xor,proof_symm(opened(op,X,X)),proof_symm(opened(op,Y,Y)))));
  fol_fold_end(extra+2);fol_fold_end(extra+1);fol_fold_end(extra);set_parity_end(folds);return result;
}

static Theorem symmetric_difference_membership(void) {
  Symbol sym=require_symmetric_difference(state),xor=require_xor(state),a=boolean.P0,b=boolean.P1,left=set_difference(a,b),right=set_difference(b,a),atoms[]={set_in(Y,a),set_in(Y,b)};
  Theorem def=opened(sym,a,b);def=proof_trans(def,fol_equal(get_thm(def)->f,set_union2(left,right)));
  Theorem result=proof_trans(proof_congruence(sets.In,proof_refl(Y),def),set_union2_membership(Y,left,right));
  result=proof_trans(result,proof_congruence(boolean.Or,set_difference_membership(Y,a,b),set_difference_membership(Y,b,a)));
  result=proof_trans(result,boolean_equation(get_thm(result)->f,term(xor,atoms[0],atoms[1]),2,atoms));return eq_introduce(result);
}
/* Shared finite-subset interface; the set difference itself stays opaque. */
static Theorem parity_finite_difference(Symbol a,Symbol b,Theorem finite) {
  Symbol g=get_thm(finite)->x,d=set_difference(a,b),premise=and(is_finite(a),set_subset(d,a));
  Theorem law=cardinal_fact("finite-subset",d,a,term(boolean.Impl,premise,is_finite(d)));
  return apply(logic_from_truth(g,law),bool_implications_conjoin(finite,logic_from_truth(g,set_difference_subset(a,b))));
}
static Theorem parity_union_at(Symbol a,Symbol b,Theorem fa,Theorem fb,Theorem disjoint) {
  Symbol op=require_set_parity(state),xor=require_xor(state),g=get_thm(fa)->x,premise=and(is_finite(a),and(is_finite(b),set_disjoint(a,b))),goal=eq_value(unary(op,set_union2(a,b)),term(xor,unary(op,a),unary(op,b)));
  Theorem law=cardinal_fact("finite-parity-disjoint-union",a,b,term(boolean.Impl,premise,goal));
  return apply(logic_from_truth(g,law),bool_implications_conjoin(fa,bool_implications_conjoin(fb,disjoint)));
}
/* Split the domain once, using the function library's choice orientation.
 * Finite induction and arithmetic are entirely owned by the shared parity law. */
static Theorem finite_involution_even(void) {
  Symbol f=X,d=fun_domain(f),a=fun_involution_half(f),b=set_difference(d,a),r=fun_restrict(f,a);
  Symbol op=require_set_parity(state),xor=require_xor(state),pa=unary(op,a),pb=unary(op,b);
  Symbol g=and(is_finite(d),and(fun_function(f),fun_involution_condition(f)));
  FolFold folds[3],extra[2];set_parity_folds(folds);fol_fold_begin(extra,op);fol_fold_begin(extra+1,xor);
  Theorem given=logic_assume(g),finite=logic_and_left(given);
  Theorem halves=bool_implication_transitive(logic_and_right(given),fun_involution_halves(f));
  Theorem equivalent=equipotent_intro(a,b,r,halves);
  Theorem law=cardinal_fact("set-parity-invariant",a,b,term(boolean.Impl,equipotent(a,b),eq_value(pa,pb)));
  Theorem same=apply(logic_from_truth(g,law),equivalent);
  ThmBody selected=*get_thm(theory_node(a).definition);
  Theorem subset=logic_from_truth(g,proof_equation(set_select_subset(d,selected.y)));
  Symbol pre=and(is_finite(d),set_subset(a,d));
  law=cardinal_fact("finite-subset",a,d,term(boolean.Impl,pre,is_finite(a)));
  Theorem fa=apply(logic_from_truth(g,law),bool_implications_conjoin(finite,subset));
  Theorem fb=parity_finite_difference(d,a,finite);
  Theorem apart=logic_from_truth(g,proof_equation(set_disjoint_difference(a,d)));
  Theorem parity=parity_union_at(a,b,fa,fb,apart);
  Theorem join=bool_implication_transitive(subset,set_lattice_selected(true,a,d));
  join=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(set_union_difference(a,d)))),join);
  Theorem change=fol_object_congruence(join,unary(op,context.Bvar0));
  parity=logic_eq_transitive(logic_eq_symmetry(change),parity);
  change=fol_object_congruence(logic_eq_symmetry(same),term(xor,ctx_lift(pa),context.Bvar0));
  parity=logic_eq_transitive(parity,change);
  Theorem cancel=boolean_equation(term(xor,pa,pa),boolean.False,1,&pa);
  parity=logic_eq_transitive(parity,logic_from_truth(g,proof_equation(eq_introduce(cancel))));
  fol_fold_end(extra+1);fol_fold_end(extra);set_parity_end(folds);return parity;
}

static Theorem finite_parity_symmetric_difference(void) {
  Symbol sym=require_symmetric_difference(state),op=require_set_parity(state),xor=require_xor(state),a=X,b=Y,da=set_difference(a,b),db=set_difference(b,a),join=set_union2(a,b),difference=set_union2(da,db),g=and(is_finite(a),is_finite(b));
  FolFold folds[3],extra[2];set_parity_folds(folds);fol_fold_begin(extra,xor);fol_fold_begin(extra+1,op);
  Theorem given=logic_assume(g),fa=logic_and_left(given),fb=logic_and_right(given),fda=parity_finite_difference(a,b,fa),fdb=parity_finite_difference(b,a,fb);
  Theorem apartA=logic_from_truth(g,set_disjoint_difference(a,b)),apartB=logic_from_truth(g,set_disjoint_difference(b,a));
  Theorem decomposition[2]={parity_union_at(a,db,fa,fdb,apartA),parity_union_at(b,da,fb,fda,apartB)};
  Theorem collapse[2]={set_union_difference(a,b),proof_trans(set_union_difference(b,a),set_lattice_commutative(true,b,a))};
  for(unsigned k=0;k<2;++k){Symbol rest=term(xor,unary(op,k?b:a),unary(op,k?da:db));decomposition[k]=logic_rewrite(decomposition[k],proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(op,collapse[k]),proof_refl(rest)));}
  /* Solve each decomposition for its difference parity, then cancel the
   * common union parity by the Boolean XOR identity. */
  Symbol pa=unary(op,a),pb=unary(op,b),pu=unary(op,join),pd[]={unary(op,da),unary(op,db)},opposite[]={pb,pa};Theorem isolated[2];
  for(unsigned k=0;k<2;++k){
    Theorem changed=fol_object_congruence(decomposition[1-k],term(xor,context.Bvar0,ctx_lift(opposite[k])));Symbol atoms[]={opposite[k],pd[k]};
    Theorem reduce=boolean_equation(term(xor,term(xor,atoms[0],atoms[1]),atoms[0]),atoms[1],2,atoms);
    changed=logic_eq_transitive(changed,logic_from_truth(g,proof_equation(eq_introduce(reduce))));isolated[k]=logic_eq_symmetry(changed);
  }
  Theorem reverse=logic_rewrite(apartB,set_disjoint_symmetric(b,da));Theorem restriction=set_disjoint_subset(da,b,db);
  Theorem apart=bool_implication_transitive(matched(bool_implications_conjoin(reverse,logic_from_truth(g,set_difference_subset(b,a))),get_thm(restriction)->x),restriction);
  Theorem parity=parity_union_at(da,db,fda,fdb,apart),change=logic_eq_congruence(xor,isolated[0],isolated[1]);parity=logic_eq_transitive(parity,change);
  Symbol atoms[]={pu,pa,pb};Theorem cancel=boolean_equation(term(xor,term(xor,pu,pb),term(xor,pu,pa)),term(xor,pa,pb),3,atoms);parity=logic_eq_transitive(parity,logic_from_truth(g,proof_equation(eq_introduce(cancel))));
  Theorem finite=cardinal_fact("finite-union",da,db,term(boolean.Impl,and(is_finite(da),is_finite(db)),is_finite(difference)));finite=apply(logic_from_truth(g,finite),bool_implications_conjoin(fda,fdb));
  Theorem definition=opened(sym,a,b);definition=proof_trans(definition,fol_equal(get_thm(definition)->f,difference));
  Theorem normal=proof_symm(definition);parity=logic_rewrite(parity,proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(op,normal),proof_refl(term(xor,pa,pb))));
  finite=logic_rewrite(finite,proof_diagonal_congruence(require_natural(state),proof_diagonal_congruence(require_cardinality(state),normal)));
  Theorem result=bool_implications_conjoin(finite,parity);fol_fold_end(extra+1);fol_fold_end(extra);set_parity_end(folds);return result;
}

static Theorem finite_parity_equality(void) {
  Symbol op=require_set_parity(state),sym=require_symmetric_difference(state),xor=require_xor(state),iff=require_iff(state),round=conditional.RoundBool,pa=unary(op,X),pb=unary(op,Y),pd=unary(op,term(sym,X,Y)),g=and(is_finite(X),is_finite(Y));
  FolFold folds[3],extra;set_parity_folds(folds);fol_fold_begin(&extra,op);
  Symbol setsAt[]={X,Y},values[]={pa,pb};Theorem rounded[2];
  for(unsigned k=0;k<2;++k){Theorem law=cardinal_fact("set-parity-rounded",setsAt[k],setsAt[k],eq_value(unary(round,values[k]),values[k]));law=eq_eliminate(proof_as_application(law,equality_axioms.Eq,unary(round,values[k]),values[k]));rounded[k]=proof_trans(proof_symm(ite_round_definition(values[k])),law);}
  Theorem exact=proof_congruence(equality_axioms.Eq,proof_symm(rounded[0]),proof_symm(rounded[1]));exact=proof_trans(exact,eq_round_iff(pa,pb));exact=proof_trans(exact,ite_round_boolean(iff,pa,pb));exact=proof_trans(exact,proof_congruence(iff,rounded[0],rounded[1]));exact=proof_trans(exact,opened(iff,pa,pb));
  Theorem law=cardinal_fact("finite-parity-symmetric-difference",X,Y,term(boolean.Impl,g,and(is_finite(term(sym,X,Y)),eq_value(pd,term(xor,pa,pb)))));
  Theorem changed=logic_eq_symmetry(logic_and_right(apply(logic_from_truth(g,law),logic_assume(g))));changed=logic_eq_congruence(boolean.Not,changed,changed);
  Theorem result=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(exact))),changed);
  fol_fold_end(&extra);set_parity_end(folds);return result;
}

static Theorem set_parity_singleton(void) {
  Symbol op=require_set_parity(state),zero=boolean.False,single=set_singleton(X),joined=set_union2(zero,single),g=boolean.True;
  FolFold folds[3],extra;set_parity_folds(folds);fol_fold_begin(&extra,op);
  Theorem finite=logic_from_truth(g,cardinal_fact("finite-empty",X,Y,is_finite(zero))),absent=proof_trans(proof_diagonal_congruence(boolean.Not,set_empty(X)),bool_evaluate(not(zero)));
  Theorem law=cardinal_fact("finite-parity-insert",zero,X,term(boolean.Impl,and(is_finite(zero),not(set_in(X,zero))),eq_value(unary(op,joined),not(unary(op,zero)))));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(finite,logic_from_truth(g,proof_symm(absent))));
  Theorem empty=cardinal_fact("set-parity-empty",X,Y,eq_value(unary(op,zero),zero));empty=eq_eliminate(proof_as_application(empty,equality_axioms.Eq,unary(op,zero),zero));
  Theorem rhs=proof_trans(proof_diagonal_congruence(boolean.Not,empty),bool_evaluate(not(zero)));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(op,set_union_empty(single)),rhs));
  result=logic_close(result);fol_fold_end(&extra);set_parity_end(folds);return result;
}
static Theorem set_parity_distinct_pair(void) {
  Symbol op=require_set_parity(state),single=set_singleton(X),joined=set_union2(single,set_singleton(Y)),g=not(eq_value(X,Y));
  FolFold folds[3],extra;set_parity_folds(folds);fol_fold_begin(&extra,op);
  Theorem finite=logic_from_truth(g,cardinal_fact("finite-singleton",X,Y,is_finite(single)));
  Theorem membership=proof_trans(set_singleton_membership(Y,X),eq_symmetric_values(Y,X));
  Theorem absent=logic_rewrite_reverse(logic_assume(g),proof_diagonal_congruence(boolean.Not,membership));
  Theorem law=cardinal_fact("finite-parity-insert",single,Y,term(boolean.Impl,and(is_finite(single),not(set_in(Y,single))),eq_value(unary(op,joined),not(unary(op,single)))));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(finite,absent));
  Theorem one=cardinal_fact("set-parity-singleton",X,Y,eq_value(unary(op,single),boolean.True));one=eq_eliminate(proof_as_application(one,equality_axioms.Eq,unary(op,single),boolean.True));
  Theorem rhs=proof_trans(proof_diagonal_congruence(boolean.Not,one),bool_evaluate(not(boolean.True)));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(op,set_union_singletons(X,Y)),rhs));
  fol_fold_end(&extra);set_parity_end(folds);return result;
}

/* One induction step for a selected finite prefix, without Boolean case splits. */
static Theorem finite_parity_conditional_insert(void) {
  Symbol op=require_set_parity(state),xor=require_xor(state),a=boolean.P0,x=boolean.P1,insert=set_union2(a,set_singleton(x)),p=unary(op,a),g=and(is_finite(a),not(set_in(x,a)));
  FolFold folds[3];set_parity_folds(folds);
  Theorem law=cardinal_fact("finite-parity-insert",a,x,term(boolean.Impl,g,eq_value(unary(op,insert),not(p)))),increase=apply(logic_from_truth(g,law),logic_assume(g));
  fol_prove_unary(op);FolFold named;fol_fold_begin(&named,op);
  Theorem propagation=fol_ite_argument(op,Y,insert,a,a,false);
  propagation=proof_trans(fol_equal(unary(op,ite(Y,insert,a)),get_thm(propagation)->out),propagation);
  propagation=proof_trans(propagation,fol_equal(get_thm(propagation)->f,ite(Y,unary(op,insert),p)));
  Theorem result=logic_from_truth(g,proof_equation(eq_introduce(propagation)));
  Theorem replace=fol_object_congruence(increase,ite(ctx_lift(Y),context.Bvar0,ctx_lift(p)));result=logic_eq_transitive(result,replace);
  Theorem shape=ite_boolean_selection(Y,not(p),p);Symbol atoms[]={ite_round(Y),p},target=term(xor,p,ite_round(Y));
  shape=proof_trans(shape,boolean_equation(get_thm(shape)->f,target,2,atoms));
  shape=proof_trans(shape,proof_congruence(xor,proof_refl(p),proof_symm(ite_round_definition(Y))));
  result=logic_eq_transitive(result,logic_from_truth(g,proof_equation(eq_introduce(shape))));fol_fold_end(&named);set_parity_end(folds);return result;
}

static Theorem sequence_changes_membership(void) {
  Symbol changes=require_sequence_changes(state),n=boolean.P0,f=boolean.P1,select=require_select(state);FolFold folds[3];set_parity_folds(folds);
  Theorem def=opened(changes,n,f);ThmBody selected=*get_thm(theory_node(get_thm(def)->f).definition);theory_require(selected.f==select,"sequence changes selection");
  Theorem member=proof_trans(proof_congruence(sets.In,proof_refl(Y),def),select_equation(Y,selected.x,selected.y));
  Symbol xor=require_xor(state),first=fun_apply(f,Y),second=fun_apply(f,unary(require_natural_successor(state),Y));
  Theorem rounds=proof_congruence(xor,ite_round_definition(first),ite_round_definition(second));
  rounds=proof_congruence(boolean.And,proof_refl(set_in(Y,unary(require_to_nat(state),n))),rounds);
  member=proof_trans(member,proof_trans(fol_equal(get_thm(member)->f,get_thm(rounds)->f),proof_symm(rounds)));
  Theorem result=eq_introduce(member);set_parity_end(folds);return result;
}

static Theorem sequence_changes_step(void) {
  Symbol changes=require_sequence_changes(state),select=require_select(state),tn=require_to_nat(state),next=succ(X),g=N(X);FolFold folds[3],selectFold;set_parity_folds(folds);fol_fold_binder_begin(&selectFold,select,2);
  Theorem given=logic_assume(g),number=apply(logic_from_truth(g,set_fact("nat-successor",X,X,term(boolean.Impl,g,N(next)))),given),fixed[2];Symbol values[]={X,next};Theorem numbers[]={given,number};
  for(unsigned k=0;k<2;++k)fixed[k]=apply(logic_from_truth(g,arithmetic_fact("to-nat-identity",values[k],values[k],term(boolean.Impl,N(values[k]),eq_value(unary(tn,values[k]),values[k])))),numbers[k]);
  Theorem defs[]={opened(changes,X,Y),opened(changes,next,Y)};ThmBody selected=*get_thm(theory_node(get_thm(defs[0])->f).definition);Symbol body=selected.y,rebound=ctx_comp(body,ctx_keep(context.Tail)),canonical[]={set_select(X,body),set_select(next,body)};Theorem normalized[2];
  for(unsigned k=0;k<2;++k){
    Theorem change=fol_object_congruence(fixed[k],set_select(context.Bvar0,rebound));
    change=matched(change,eq_value(get_thm(defs[k])->f,canonical[k]));
    normalized[k]=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(defs[k]))),change);
  }
  Theorem insertion=proof_congruence(select,opened(require_successor(state),X,X),proof_refl(body));
  insertion=proof_trans(insertion,set_select_insert(X,body,X));
  Theorem result=logic_eq_transitive(normalized[1],logic_from_truth(g,proof_equation(eq_introduce(insertion))));
  Symbol c=ctx_let(X,body),old=term(changes,X,Y);
  Theorem replace=fol_object_congruence(logic_eq_symmetry(normalized[0]),ite(ctx_lift(c),set_union2(context.Bvar0,set_singleton(ctx_lift(X))),context.Bvar0));
  result=logic_eq_transitive(result,replace);
  Theorem evaluation=fol_value(X,body);Symbol expected=term(require_xor(state),unary(conditional.RoundBool,fun_apply(Y,X)),unary(conditional.RoundBool,fun_apply(Y,unary(require_natural_successor(state),X))));
  Theorem rounds=proof_congruence(require_xor(state),ite_round_definition(fun_apply(Y,X)),ite_round_definition(fun_apply(Y,unary(require_natural_successor(state),X))));
  evaluation=proof_trans(evaluation,proof_trans(fol_equal(get_thm(evaluation)->f,get_thm(rounds)->f),proof_symm(rounds)));
  theory_require(get_thm(evaluation)->f==expected,"sequence change condition");
  Theorem finish=ite_rewrite(evaluation,proof_refl(set_union2(old,set_singleton(X))),proof_refl(old));
  result=logic_eq_transitive(result,logic_from_truth(g,proof_equation(eq_introduce(finish))));
  fol_fold_end(&selectFold);set_parity_end(folds);return result;
}

static Theorem sequence_changes_zero(void) {
  Symbol changes=require_sequence_changes(state),tn=require_to_nat(state),zero=boolean.False;FolFold folds[3];set_parity_folds(folds);
  Theorem def=opened(changes,zero,X);ThmBody selected=*get_thm(theory_node(get_thm(def)->f).definition);
  Theorem fixed=proof_trans(opened(tn,zero,zero),ite_diagonal(unary(require_natural(state),zero),zero));
  Theorem result=proof_trans(def,proof_congruence(require_select(state),fixed,proof_refl(selected.y)));
  result=proof_trans(result,set_select_empty(selected.y));set_parity_end(folds);return eq_introduce(result);
}
static Theorem sequence_changes_bounds(void) {
  Symbol changes=require_sequence_changes(state),tn=require_to_nat(state),selected=term(changes,X,Y),g=N(X);FolFold folds[3];set_parity_folds(folds);FolFold names[3];fol_fold_begin(names,require_natural(state));fol_fold_begin(names+1,tn);fol_fold_begin(names+2,require_cardinality(state));
  Theorem given=logic_assume(g),fixed=apply(logic_from_truth(g,arithmetic_fact("to-nat-identity",X,X,term(boolean.Impl,g,eq_value(unary(tn,X),X)))),given),def=opened(changes,X,Y);ThmBody body=*get_thm(theory_node(get_thm(def)->f).definition);
  Theorem subset=logic_from_truth(g,set_select_subset(body.x,body.y));subset=logic_rewrite(subset,proof_congruence(sets.Subset,proof_symm(def),proof_refl(body.x)));
  Theorem transport=fol_object_congruence(fixed,set_subset(ctx_lift(selected),context.Bvar0));subset=logic_eq_rewrite(matched(subset,set_subset(selected,unary(tn,X))),transport);
  Symbol normalized=unary(tn,X),property=eq_value(cardinality(normalized),normalized),target=eq_value(cardinality(X),X);
  Theorem card=logic_from_truth(g,cardinal_fact("natural-cardinality",X,X,property));
  Theorem conversion=fol_object_congruence(fixed,eq_value(cardinality(context.Bvar0),context.Bvar0));
  card=logic_eq_rewrite(card,matched(conversion,eq_value(property,target)));
  Theorem types=fol_object_congruence(logic_eq_symmetry(card),unary(require_natural(state),context.Bvar0));Theorem finite=logic_eq_rewrite(given,matched(types,eq_value(g,is_finite(X))));
  Theorem law=cardinal_fact("finite-subset",selected,X,term(boolean.Impl,and(is_finite(X),set_subset(selected,X)),is_finite(selected)));
  finite=apply(logic_from_truth(g,law),bool_implications_conjoin(finite,subset));
  Symbol member=set_in(X,selected),h=and(g,member);Theorem self=apply(logic_from_truth(h,proof_equation(set_subset_eliminate(X,selected,X))),logic_weaken(h,subset));self=logic_apply(self,logic_and_right(logic_assume(h)));
  Theorem no=logic_from_truth(h,set_fact("membership-irreflexive",X,X,not(set_in(X,X))));
  no=logic_curry(logic_contradiction(self,no,boolean.False));no=logic_rewrite(no,boolean_equation(term(boolean.Impl,member,boolean.False),not(member),1,&member));
  Theorem result=bool_implications_conjoin(finite,no);fol_fold_end(names+2);fol_fold_end(names+1);fol_fold_end(names);set_parity_end(folds);return result;
}

static Symbol sequence_apply(Symbol f,Symbol n) {return term(require_graph_apply(state),f,n);}
static Symbol sequence_value(Symbol f,Symbol n) {return unary(conditional.RoundBool,sequence_apply(f,n));}
static Symbol sequence_parity_property(Symbol n,Symbol f) {
  return eq_value(unary(require_set_parity(state),term(require_sequence_changes(state),n,f)),term(require_xor(state),sequence_value(f,boolean.False),sequence_value(f,n)));
}
/* Evaluation expands roundBool. Keep that bridge local, not in the matcher. */
static Theorem sequence_property_rounds(Symbol n,Symbol f) {
  Theorem right=proof_congruence(require_xor(state),ite_round_definition(sequence_apply(f,boolean.False)),ite_round_definition(sequence_apply(f,n)));
  return proof_congruence(equality_axioms.Eq,proof_refl(unary(require_set_parity(state),term(require_sequence_changes(state),n,f))),right);
}
PROFILE_STATIC_PROOF(sequence_parity_base, (Symbol f), (f)) {
  Symbol sp=require_set_parity(state),zero=boolean.False,changes=term(require_sequence_changes(state),zero,f),p=sequence_value(f,zero),xor=require_xor(state);
  Theorem empty=cardinal_fact("sequence-changes-zero",f,f,eq_value(changes,zero));empty=eq_eliminate(proof_as_application(empty,equality_axioms.Eq,changes,zero));
  Theorem parity=cardinal_fact("set-parity-empty",X,Y,eq_value(unary(sp,zero),zero));parity=eq_eliminate(proof_as_application(parity,equality_axioms.Eq,unary(sp,zero),zero));
  Theorem left=proof_trans(proof_diagonal_congruence(sp,empty),parity),right=boolean_equation(term(xor,p,p),zero,1,&p);
  return proof_equation(eq_introduce(proof_trans(left,proof_symm(right))));
}
PROFILE_STATIC_PROOF(sequence_parity_step, (Symbol n,Symbol f,Theorem number,Theorem ih), (n,f,number,ih)) {
  Symbol changes=require_sequence_changes(state),sp=require_set_parity(state),xor=require_xor(state),g=get_thm(number)->x,old=term(changes,n,f),next=unary(require_natural_successor(state),n),sn=succ(n),a=sequence_value(f,boolean.False),b=sequence_value(f,n),c=sequence_value(f,next),condition=term(xor,b,c),insert=set_union2(old,set_singleton(n)),selected=ite(condition,insert,old);
  Theorem bounds=apply(logic_from_truth(g,cardinal_fact("sequence-changes-bounds",n,f,term(boolean.Impl,N(n),and(is_finite(old),not(set_in(n,old)))))),number);
  Theorem step=apply(logic_from_truth(g,cardinal_fact("sequence-changes-step",n,f,term(boolean.Impl,N(n),eq_value(term(changes,sn,f),selected)))),number);
  step=fol_object_congruence(step,unary(sp,context.Bvar0));
  Theorem law=cardinal_fact("finite-parity-conditional-insert",term(boolean.Pair,old,n),condition,term(boolean.Impl,and(is_finite(old),not(set_in(n,old))),eq_value(unary(sp,selected),term(xor,unary(sp,old),unary(conditional.RoundBool,condition)))));
  step=logic_eq_transitive(step,apply(logic_from_truth(g,law),bounds));
  Theorem rounded=proof_trans(ite_round_definition(condition),proof_symm(logic_proposition(condition)));
  step=logic_rewrite(step,proof_congruence(equality_axioms.Eq,proof_refl(unary(sp,term(changes,sn,f))),proof_congruence(xor,proof_refl(unary(sp,old)),rounded)));
  Theorem substitution=logic_eq_congruence(xor,ih,logic_from_truth(g,proof_equation(eq_reflexive(condition))));step=logic_eq_transitive(step,substitution);
  Symbol atoms[]={a,b,c};Theorem cancel=boolean_equation(term(xor,term(xor,a,b),condition),term(xor,a,c),3,atoms);
  step=logic_eq_transitive(step,logic_from_truth(g,proof_equation(eq_introduce(cancel))));
  Theorem fixed=apply(logic_from_truth(g,arithmetic_fact("to-nat-identity",n,n,term(boolean.Impl,N(n),eq_value(unary(require_to_nat(state),n),n)))),number);
  Theorem successor=fol_object_congruence(fixed,succ(context.Bvar0));successor=logic_rewrite(successor,proof_congruence(equality_axioms.Eq,proof_symm(opened(require_natural_successor(state),n,n)),proof_refl(sn)));
  Theorem endpoint=fol_object_congruence(successor,sequence_value(ctx_lift(f),context.Bvar0));Theorem endpointRounds=proof_congruence(equality_axioms.Eq,ite_round_definition(sequence_apply(f,next)),ite_round_definition(sequence_apply(f,sn)));
  endpoint=logic_rewrite_reverse(matched(endpoint,get_thm(endpointRounds)->f),endpointRounds);
  Theorem last=logic_eq_congruence(xor,logic_from_truth(g,proof_equation(eq_reflexive(a))),endpoint);return logic_eq_transitive(step,last);
}
static void sequence_parity_folds(FolFold folds[10]) {
  set_parity_folds(folds);
  Symbol ops[]={require_sequence_changes(state),require_set_parity(state),require_xor(state),require_natural(state),require_to_nat(state),require_successor(state),require_graph_apply(state)};
  for(unsigned k=0;k<7;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(folds+3+k,ops[k]);}
}
static void sequence_parity_end(FolFold folds[10]) {
  for(int k=9;k>=0;--k)fol_fold_end(folds+k);
}
PROFILE_STATIC_PROOF(sequence_changes_parity, (void), ()) {
  FolFold folds[10];sequence_parity_folds(folds);
  proof_profile_enter("sequence parity induction preparation");
  Symbol predicate=sequence_parity_property(context.Bvar0,ctx_lift(Y)),ind=definition_require(state,&set_theory_challenge("nat-weak-induction")->recipe),raw=get_thm(opened(ind,predicate,predicate))->f;
  Theorem law=set_fact("nat-weak-induction",predicate,predicate,raw);ThmBody implication=*get_thm(theory_node(raw).definition),premise=*get_thm(theory_node(implication.x).definition);
  proof_profile_leave();
  proof_profile_enter("sequence parity base and binder setup");
  Theorem evaluated=predicate_evaluation(predicate,boolean.False),base=sequence_parity_base(Y);
  base=proof_trans(base,sequence_property_rounds(boolean.False,Y));base=proof_trans(base,fol_equal(get_thm(base)->f,get_thm(evaluated)->f));base=proof_trans(base,proof_symm(evaluated));
  Symbol n=fol_witness(premise.y,false),point=get_thm(fol_evaluate(n,fol_body(premise.y,false)))->f;ThmBody outer=*get_thm(theory_node(point).definition),inner=*get_thm(theory_node(outer.y).definition);Symbol g=and(outer.x,inner.x);
  Theorem ih=logic_extract(g,inner.x),rounds=sequence_property_rounds(n,Y);ih=logic_rewrite_reverse(matched(ih,get_thm(rounds)->f),rounds);
  proof_profile_leave();
  Theorem step=sequence_parity_step(n,Y,matched(logic_extract(g,outer.x),N(n)),ih);step=logic_rewrite(step,sequence_property_rounds(succ(n),Y));step=matched(step,inner.y);
  proof_profile_enter("sequence parity induction closure");
  Theorem all=fol_all_intro(premise.y,logic_from_truth(boolean.True,proof_equation(logic_curry(step))));
  Theorem result=apply(logic_from_truth(boolean.True,law),bool_implications_conjoin(logic_from_truth(boolean.True,base),all));result=fol_all_eliminate(result,X);
  result=logic_close(result);ThmBody answer=*get_thm(theory_node(get_thm(result)->f).definition);Theorem finish=sequence_property_rounds(X,Y);finish=proof_trans(fol_equal(answer.y,get_thm(finish)->f),proof_symm(finish));
  result=proof_trans(result,proof_congruence(boolean.Impl,proof_refl(answer.x),finish));
  proof_profile_leave();
  sequence_parity_end(folds);return result;
}

PROFILE_STATIC_PROOF(sequence_changes_closed, (void), ()) {
  FolFold folds[10];sequence_parity_folds(folds);
  Symbol a=sequence_value(Y,boolean.False),b=sequence_value(Y,X),xor=require_xor(state),natural=unary(require_natural(state),X),g=and(natural,eq_value(a,b));
  Theorem given=logic_assume(g),law=cardinal_fact("sequence-changes-parity",X,Y,term(boolean.Impl,natural,sequence_parity_property(X,Y)));
  Theorem parity=apply(logic_from_truth(g,law),logic_and_left(given));
  Theorem cancel=fol_object_congruence(logic_eq_symmetry(logic_and_right(given)),term(xor,ctx_lift(a),context.Bvar0));
  parity=logic_eq_transitive(parity,cancel);
  Theorem zero=boolean_equation(term(xor,a,a),boolean.False,1,&a);
  parity=logic_eq_transitive(parity,logic_from_truth(g,proof_equation(eq_introduce(zero))));
  sequence_parity_end(folds);return parity;
}

PROFILE_STATIC_PROOF(cycle_changes_membership, (void), ()) {
  FolFold folds[10];sequence_parity_folds(folds);
  Symbol cycle=require_cycle_changes(state),n=boolean.P0,f=boolean.P1,old=term(require_sequence_changes(state),n,f),xor=require_xor(state),c=term(xor,sequence_value(f,boolean.False),sequence_value(f,n)),joined=set_union2(old,set_singleton(n));
  Theorem def=opened(cycle,n,f),shape=proof_congruence(sets.In,proof_refl(Y),def);
  shape=proof_trans(shape,fol_equal(get_thm(shape)->f,set_in(Y,ite(c,joined,old))));
  shape=proof_trans(shape,proof_congruence(sets.In,proof_symm(ite_diagonal(c,Y)),proof_refl(ite(c,joined,old))));
  shape=proof_trans(shape,ite_congruence(sets.In,c,Y,Y,joined,old));
  Theorem members=proof_trans(set_union2_membership(Y,old,set_singleton(n)),proof_congruence(boolean.Or,proof_refl(set_in(Y,old)),set_singleton_membership(Y,n)));
  shape=proof_trans(shape,ite_rewrite(proof_refl(c),members,proof_refl(set_in(Y,old))));
  shape=proof_trans(shape,ite_boolean_selection(c,term(boolean.Or,set_in(Y,old),eq_value(Y,n)),set_in(Y,old)));
  Symbol atoms[]={set_in(Y,old),eq_value(Y,n),ite_round(c)},target=term(boolean.Or,atoms[0],term(boolean.And,atoms[1],atoms[2]));
  shape=proof_trans(shape,boolean_equation(get_thm(shape)->f,target,3,atoms));
  shape=proof_trans(shape,proof_congruence(boolean.Or,proof_refl(atoms[0]),proof_congruence(boolean.And,proof_refl(atoms[1]),proof_symm(logic_proposition(c)))));
  sequence_parity_end(folds);return eq_introduce(shape);
}
PROFILE_STATIC_PROOF(cycle_changes_parity, (void), ()) {
  FolFold folds[10];sequence_parity_folds(folds);
  Symbol g=unary(require_natural(state),X),op=require_set_parity(state),xor=require_xor(state),old=term(require_sequence_changes(state),X,Y),c=term(xor,sequence_value(Y,boolean.False),sequence_value(Y,X)),selected=ite(c,set_union2(old,set_singleton(X)),old);
  Theorem bounds=apply(logic_from_truth(g,cardinal_fact("sequence-changes-bounds",X,Y,term(boolean.Impl,g,and(is_finite(old),not(set_in(X,old)))))),logic_assume(g));
  Theorem law=cardinal_fact("finite-parity-conditional-insert",term(boolean.Pair,old,X),c,term(boolean.Impl,and(is_finite(old),not(set_in(X,old))),eq_value(unary(op,selected),term(xor,unary(op,old),unary(conditional.RoundBool,c)))));
  Theorem result=apply(logic_from_truth(g,law),bounds),parity=apply(logic_from_truth(g,cardinal_fact("sequence-changes-parity",X,Y,term(boolean.Impl,g,sequence_parity_property(X,Y)))),logic_assume(g));
  Theorem subst=fol_object_congruence(parity,term(xor,context.Bvar0,ctx_lift(unary(conditional.RoundBool,c))));
  result=logic_eq_transitive(result,subst);
  Theorem round=proof_trans(ite_round_definition(c),proof_symm(logic_proposition(c))),zero=proof_trans(proof_congruence(xor,proof_refl(c),round),boolean_equation(term(xor,c,c),boolean.False,1,&c));
  result=logic_eq_transitive(result,logic_from_truth(g,proof_equation(eq_introduce(zero))));
  Theorem def=opened(require_cycle_changes(state),X,Y);def=proof_trans(def,fol_equal(get_thm(def)->f,selected));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(op,proof_symm(def)),proof_refl(boolean.False)));
  sequence_parity_end(folds);return result;
}
