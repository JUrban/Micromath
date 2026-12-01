/* Finite translated intervals and cancellation, with no division operator. */
static Theorem addition_translation(const char *,Symbol,Symbol);
static Theorem add_cancel_value(Symbol m,Symbol x) {
  Symbol add=require_integer_add(state),minus=un(require_integer_neg(state),m);
  Theorem t=proof_symm(exact_arithmetic("int-add-assoc",term(boolean.Pair,minus,m),x));
  t=proof_trans(t,proof_congruence(add,exact_arithmetic("int-add-neg-left",m,m),proof_refl(x)));
  return proof_trans(t,exact_arithmetic("int-add-zero-left",x,x));
}
static Theorem addition_cancel_left(void) {
  prepare_arithmetic("int-add-assoc");prepare_arithmetic("int-add-neg-left");prepare_arithmetic("int-add-zero-left");
  Symbol add=require_integer_add(state),minus=require_integer_neg(state),x=un(boolean.P0,X),y=un(boolean.P1,X);
  proof_recipes_add_constructor(add);proof_recipes_add_constructor(minus);proof_recipes_add_constructor(to_int);
  Symbol guard=eq_value(term(add,Y,x),term(add,Y,y));
  Theorem t=argument_second(add,logic_assume(guard),un(minus,Y));
  return logic_rewrite(t,proof_congruence(equality_axioms.Eq,add_cancel_value(Y,x),add_cancel_value(Y,y)));
}
static Symbol interval_shift(Symbol m,Symbol n) {
  return set_image(n,term(require_integer_add(state),ctx_lift(m),context.Bvar0));
}
static Symbol interval_property(Symbol m,Symbol n) {
  Symbol sum=term(require_integer_add(state),m,n),shift=interval_shift(m,n);
  return and(un(nat,sum),and(eq_value(set_union2(m,shift),sum),set_disjoint(m,shift)));
}
static Theorem interval_match(Theorem t,Symbol goal) {return logic_rewrite(t,fol_equal(get_thm(t)->y,goal));}
static Theorem interval_law(Symbol guard,const char *name,Symbol a,Symbol b) {
  return logic_from_truth(guard,proof_template_instantiate(arith_law(name,X,Y),a,b));
}
static Theorem interval_apply(Theorem law,Theorem premise) {
  ThmBody h=app(get_thm(law)->y,boolean.Impl);return logic_apply(law,interval_match(premise,h.x));
}
static Theorem interval_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol m=X,add=require_integer_add(state),successor=require_successor(state);
  Symbol nm=un(nat,m),guard=and(get_thm(number)->x,nm),sum=term(add,m,n),sn=un(successor,n),ss=un(successor,sum);
  Symbol shift=interval_shift(m,n),shift_next=interval_shift(m,sn),insert=set_union2(shift,set_singleton(sum));
  Theorem ih=interval_apply(logic_weaken(guard,hypothesis),logic_extract(guard,nm));
  ih=interval_match(ih,interval_property(m,n));
  Theorem sum_nat=logic_and_left(ih),union_eq=logic_and_left(logic_and_right(ih)),disjoint=logic_and_right(logic_and_right(ih));
  Theorem ns=interval_apply(interval_law(guard,"int-succ-natural",n,n),logic_weaken(guard,number));
  Theorem recur=interval_law(guard,"int-add-succ-right",m,n);
  Theorem ss_eq=interval_apply(interval_law(guard,"int-succ-natural",sum,sum),sum_nat);
  Symbol next=require_integer_successor(state);
  ns=interval_match(ns,eq_value(un(next,n),sn));
  recur=interval_match(recur,eq_value(term(add,m,un(next,n)),un(next,sum)));
  ss_eq=interval_match(ss_eq,eq_value(un(next,sum),ss));
  Theorem sum_step=logic_eq_transitive(logic_eq_transitive(argument_second(add,logic_eq_symmetry(ns),m),recur),ss_eq);
  sum_step=interval_match(sum_step,eq_value(term(add,m,sn),ss));
  Theorem nat_next=logic_from_truth(guard,proof_equation(set_law("nat-successor",sum,sum)));
  nat_next=interval_apply(nat_next,sum_nat);
  Theorem natural=logic_eq_rewrite(nat_next,interval_match(fol_object_congruence(logic_eq_symmetry(sum_step),un(nat,context.Bvar0)),eq_value(un(nat,ss),un(nat,term(add,m,sn)))));
  Symbol body=term(add,ctx_lift(m),context.Bvar0);
  Theorem shift_eq=proof_congruence(sets.Image,opened(successor,n,n),proof_refl(body));
  shift_eq=proof_trans(shift_eq,set_image_insert(n,body,n));
  Theorem evaluated_shift=proof_congruence(sets.Union2,proof_refl(shift),proof_diagonal_congruence(sets.Singleton,fol_value(n,body)));
  shift_eq=proof_trans(proof_trans(shift_eq,fol_equal(get_thm(shift_eq)->f,get_thm(evaluated_shift)->out)),evaluated_shift);
  Theorem un_eq=proof_trans(proof_congruence(sets.Union2,proof_refl(m),shift_eq),set_union_insert(m,shift,sum));
  Theorem changed=fol_object_congruence(union_eq,set_union2(context.Bvar0,ctx_lift(set_singleton(sum))));
  changed=interval_match(changed,eq_value(set_union2(set_union2(m,shift),set_singleton(sum)),set_union2(sum,set_singleton(sum))));
  changed=logic_eq_transitive(logic_from_truth(guard,proof_equation(eq_introduce(un_eq))),changed);
  changed=logic_rewrite(changed,proof_congruence(equality_axioms.Eq,proof_refl(set_union2(m,shift_next)),proof_symm(opened(successor,sum,sum))));
  changed=logic_eq_transitive(changed,logic_eq_symmetry(sum_step));
  Theorem ddef=set_disjoint_definition(m,insert);Symbol all=get_thm(ddef)->f,w=fol_witness(all,false),local=and(guard,set_in(w,m));
  Theorem absent=set_disjoint_member(m,shift,w,logic_weaken(local,disjoint),logic_extract(local,set_in(w,m)));
  Symbol bad=and(local,eq_value(w,sum));
  Theorem inside=logic_eq_rewrite(logic_extract(bad,set_in(w,m)),logic_eq_argument(sets.In,logic_extract(bad,eq_value(w,sum)),m,false));
  inside=logic_or_intro(inside,set_in(sum,shift),false);
  inside=logic_rewrite_reverse(inside,set_union2_membership(sum,m,shift));
  inside=logic_eq_rewrite(inside,logic_eq_argument(sets.In,logic_weaken(bad,union_eq),sum,true));
  Theorem impossible=logic_from_truth(bad,proof_equation(set_law("membership-irreflexive",sum,sum)));
  Symbol atom=eq_value(w,sum);
  Theorem not_equal=logic_rewrite(logic_curry(logic_contradiction(inside,impossible,boolean.False)),boolean_equation(term(boolean.Impl,atom,boolean.False),neg(atom),1,&atom));
  Symbol atoms[]={set_in(w,shift),atom};
  Theorem both=bool_implications_conjoin(absent,not_equal);
  both=logic_rewrite(both,boolean_equation(and(neg(atoms[0]),neg(atoms[1])),neg(term(boolean.Or,atoms[0],atoms[1])),2,atoms));
  both=logic_rewrite_reverse(both,proof_diagonal_congruence(boolean.Not,set_insert_membership(w,shift,sum)));
  Theorem dj=logic_rewrite_reverse(fol_all_intro(all,logic_curry(both)),ddef);
  dj=logic_rewrite_reverse(dj,proof_congruence(sets.Disjoint,proof_refl(m),shift_eq));
  return logic_curry(bool_implications_conjoin(natural,bool_implications_conjoin(changed,dj)));
}
static Theorem natural_add_interval(void) {
  const char *deps[]={"int-natural","to-int-identity","int-add-zero-right","int-add-succ-right","int-succ-natural"};
  for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)prepare_arithmetic(deps[i]);
  prepare_set_theory("nat-successor");prepare_set_theory("membership-irreflexive");prepare_set_theory("nat-weak-induction");
  Symbol ops[]={nat,integer,to_int,require_integer_add(state),require_integer_successor(state),require_successor(state)};
  for(size_t i=0;i<sizeof(ops)/sizeof(*ops);++i)proof_recipes_add_constructor(ops[i]);
  Symbol add=require_integer_add(state),nm=un(nat,X),zero=boolean.False,sum=term(add,X,zero),body=term(add,ctx_lift(X),context.Bvar0);
  ArithmeticFolds scopes;arithmetic_folds_begin(&scopes,add);FolFold dj_fold;fol_fold_begin(&dj_fold,sets.Disjoint);
  Theorem integer_fact=interval_apply(interval_law(nm,"int-natural",X,X),logic_assume(nm));
  Theorem id=interval_apply(interval_law(nm,"to-int-identity",X,X),integer_fact);
  Theorem eq=logic_eq_transitive(interval_law(nm,"int-add-zero-right",X,X),id);
  Theorem natural=logic_eq_rewrite(logic_assume(nm),interval_match(fol_object_congruence(logic_eq_symmetry(eq),un(nat,context.Bvar0)),eq_value(un(nat,X),un(nat,sum))));
  Theorem shift_eq=set_image_empty(body),union_eq=proof_trans(proof_congruence(sets.Union2,proof_refl(X),shift_eq),set_union_empty_right(X));
  Theorem same=logic_eq_transitive(logic_from_truth(nm,proof_equation(eq_introduce(union_eq))),logic_eq_symmetry(eq));
  Theorem def=set_disjoint_definition(X,zero);Symbol all=get_thm(def)->f,w=fol_witness(all,false),local=and(nm,set_in(w,X));
  Theorem absent=logic_from_truth(local,boolean_tautology(neg(boolean.False),0,NULL));
  absent=logic_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,set_empty(w)));
  Theorem disjoint=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  disjoint=logic_rewrite_reverse(disjoint,proof_congruence(sets.Disjoint,proof_refl(X),shift_eq));
  Theorem base=proof_equation(bool_implications_conjoin(natural,bool_implications_conjoin(same,disjoint)));
  Symbol predicate=term(boolean.Impl,un(nat,ctx_lift(X)),interval_property(ctx_lift(X),context.Bvar0));
  Theorem quantified=natural_induction(predicate,base,interval_step,add);
  Symbol guard=and(un(nat,X),un(nat,Y));
  Theorem at=fol_all_eliminate(logic_from_truth(guard,quantified),Y);
  at=interval_apply(at,logic_extract(guard,un(nat,Y)));at=interval_apply(at,logic_extract(guard,un(nat,X)));
  fol_fold_end(&dj_fold);arithmetic_folds_end(&scopes);return at;
}


/* Natural translation can be established before integer order: both sums
 * advance by ordinal successor, whose membership comparison is already known. */
static Theorem interval_prefix_step(Symbol n,Symbol a,Theorem number,Theorem sum_number) {
  Symbol add=require_integer_add(state),g=get_thm(number)->x;
  Theorem ni=interval_apply(interval_law(g,"int-succ-natural",n,n),number);
  Theorem si=interval_apply(interval_law(g,"int-succ-natural",term(add,n,a),Y),sum_number);
  Theorem t=argument_first(add,logic_eq_symmetry(ni),a);
  t=logic_eq_transitive(t,guarded_exact(g,addition_translation("int-add-succ-left",n,a)));
  t=logic_eq_transitive(t,si);
  return t;
}
/* Saved interval results may expose the definition of intAdd. Refold that
 * exact application, rather than asking matching to open a folded operation. */
static Theorem interval_sum_number(Theorem fact,Symbol a,Symbol b) {
  Symbol add=require_integer_add(state),target=un(nat,term(add,a,b));
  if(get_thm(fact)->y==target)return fact;
  Theorem view=proof_diagonal_congruence(nat,opened(add,a,b));
  fact=logic_rewrite(fact,fol_equal(get_thm(fact)->y,get_thm(view)->f));
  return logic_rewrite_reverse(fact,view);
}
static Theorem interval_translation_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol a=boolean.P0,b=boolean.P1,params=and(un(nat,a),un(nat,b)),g=and(get_thm(number)->x,params),add=require_integer_add(state);
  Theorem nn=logic_weaken(g,number),na=logic_extract(g,un(nat,a)),nb=logic_extract(g,un(nat,b));
  Theorem sa=logic_and_left(interval_apply(interval_law(g,"natural-add-interval",n,a),bool_implications_conjoin(nn,na)));
  Theorem sb=logic_and_left(interval_apply(interval_law(g,"natural-add-interval",n,b),bool_implications_conjoin(nn,nb)));
  sa=interval_sum_number(sa,n,a);sb=interval_sum_number(sb,n,b);
  Theorem da=interval_prefix_step(n,a,nn,sa),db=interval_prefix_step(n,b,nn,sb);
  Theorem t=logic_eq_congruence(sets.In,da,db);
  Theorem oa=logic_and_left(logic_rewrite(sa,opened(nat,term(add,n,a),term(add,n,a))));
  Theorem ob=logic_and_left(logic_rewrite(sb,opened(nat,term(add,n,b),term(add,n,b))));
  Theorem comparison=logic_from_truth(g,proof_equation(set_law("ordinal-successor-comparison",term(add,n,a),term(add,n,b))));
  comparison=interval_apply(comparison,bool_implications_conjoin(oa,ob));
  t=logic_eq_transitive(t,comparison);
  Theorem ih=interval_apply(logic_weaken(g,hypothesis),logic_extract(g,params));
  return logic_curry(logic_eq_transitive(t,ih));
}
static Theorem natural_add_membership(void) {
  const char*deps[]={"natural-add-interval","int-add-zero-left","int-add-succ-left","int-succ-natural","int-natural","to-int-identity"};
  for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)prepare_arithmetic(deps[i]);
  prepare_set_theory("ordinal-successor-comparison");prepare_set_theory("nat-weak-induction");
  Symbol a=boolean.P0,b=boolean.P1,add=require_integer_add(state),params=and(un(nat,a),un(nat,b));
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,add);
  Theorem na=logic_extract(params,un(nat,a)),nb=logic_extract(params,un(nat,b));
  Theorem ia=interval_apply(interval_law(params,"int-natural",a,a),na),ib=interval_apply(interval_law(params,"int-natural",b,b),nb);
  Theorem da=logic_eq_transitive(interval_law(params,"int-add-zero-left",a,a),interval_apply(interval_law(params,"to-int-identity",a,a),ia));
  Theorem db=logic_eq_transitive(interval_law(params,"int-add-zero-left",b,b),interval_apply(interval_law(params,"to-int-identity",b,b),ib));
  Theorem base=logic_eq_congruence(sets.In,da,db);
  Symbol la=ctx_lift(a),lb=ctx_lift(b),k=context.Bvar0;
  Symbol predicate=term(boolean.Impl,and(un(nat,la),un(nat,lb)),eq_value(set_in(term(add,k,la),term(add,k,lb)),set_in(la,lb)));
  Theorem all=natural_induction(predicate,proof_equation(base),interval_translation_step,add);
  Symbol g=and(params,un(nat,Y));
  Theorem at=fol_all_eliminate(logic_from_truth(g,proof_equation(all)),Y);
  at=interval_apply(at,logic_extract(g,un(nat,Y)));
  at=interval_apply(at,logic_extract(g,params));
  arithmetic_folds_end(&folds);return at;
}

static Theorem interval_sum_view(Symbol expression,Symbol a,Symbol b) {
  Symbol add=require_integer_add(state),sum=term(add,a,b);
  if(expression==sum)return proof_refl(sum);
  Theorem d=opened(add,a,b);
  return proof_trans(fol_equal(expression,get_thm(d)->f),proof_symm(d));
}
/* Preserve the named sum even when an older saved interval formula exposed
 * its outer definition. Match only that known view, never the whole interval. */
static Theorem interval_union_equation(Theorem partition,Symbol a,Symbol b) {
  Theorem t=logic_and_left(logic_and_right(partition));
  ThmBody e=app(get_thm(t)->y,equality_axioms.Eq);
  Symbol add=require_integer_add(state),sum=term(add,a,b);
  if(e.y!=sum) {
    Theorem fold=interval_sum_view(e.y,a,b);
    t=logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_refl(e.x),fold));
  }
  return t;
}
/* The two interval decompositions give n in l+succ(n). Removing the
 * initial segment l leaves an image witness k with n=l+k. This uses no
 * signed subtraction or integer-order normalization. */
static Theorem natural_add_remainder(void) {
  prepare_arithmetic("natural-add-interval");prepare_arithmetic("int-add-comm");
  prepare_set_theory("nat-successor");prepare_set_theory("successor-membership");
  Symbol add=require_integer_add(state),succ=require_successor(state),sn=un(succ,X);
  Symbol g=and(and(un(nat,X),un(nat,Y)),neg(set_in(X,Y)));
  ArithmeticFolds folds;arithmetic_folds_begin(&folds,add);
  Theorem nx=logic_extract(g,un(nat,X)),ny=logic_extract(g,un(nat,Y));
  Theorem ns=interval_apply(logic_from_truth(g,proof_equation(set_law("nat-successor",X,Y))),nx);
  Theorem member=logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(X))),set_in(X,X),true);
  Theorem sm=proof_equation(set_law("successor-membership",X,X));
  ThmBody se=app(get_thm(sm)->f,equality_axioms.Eq);
  sm=eq_eliminate(proof_as_application(sm,equality_axioms.Eq,se.x,se.y));
  member=logic_rewrite_reverse(member,sm);
  Theorem partition=interval_apply(interval_law(g,"natural-add-interval",sn,Y),bool_implications_conjoin(ns,ny));
  Theorem same=interval_union_equation(partition,sn,Y);
  Symbol shift=interval_shift(sn,Y);
  member=logic_rewrite_reverse(logic_or_intro(member,set_in(X,shift),false),set_union2_membership(X,sn,shift));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,same,X,true));
  Theorem comm=interval_law(g,"int-add-comm",sn,Y);
  ThmBody ce=app(get_thm(comm)->y,equality_axioms.Eq);
  comm=logic_rewrite(comm,proof_congruence(equality_axioms.Eq,interval_sum_view(ce.x,sn,Y),interval_sum_view(ce.y,Y,sn)));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,comm,X,true));
  partition=interval_apply(interval_law(g,"natural-add-interval",Y,sn),bool_implications_conjoin(ny,ns));
  same=interval_union_equation(partition,Y,sn);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(same),X,true));
  shift=interval_shift(Y,sn);
  member=logic_rewrite(member,set_union2_membership(X,Y,shift));
  Symbol a=set_in(X,Y),b=set_in(X,shift),atoms[]={a,b};
  member=bool_implications_conjoin(member,logic_extract(g,neg(a)));
  Theorem eliminate=boolean_tautology(term(boolean.Impl,and(term(boolean.Or,a,b),neg(a)),b),2,atoms);
  member=interval_apply(logic_from_truth(g,eliminate),member);
  Symbol body=term(add,ctx_lift(Y),context.Bvar0);
  member=logic_rewrite(member,set_image_membership(X,sn,body));
  Symbol witness=fol_witness(get_thm(member)->y,true);
  Theorem picked=fol_exists_eliminate(member);
  Theorem equality=fol_align_conclusion(logic_and_right(picked),eq_value(X,term(add,Y,witness)));
  Symbol target=term(quantifiers.ExistsAnd,set_in(context.Bvar0,ctx_lift(sn)),eq_value(ctx_lift(X),term(add,ctx_lift(Y),context.Bvar0)));
  Theorem result=fol_exists_intro(target,witness,bool_implications_conjoin(logic_and_left(picked),equality));
  arithmetic_folds_end(&folds);return result;
}

/* Translation as a reusable set-sized bijection. This is the common interval
 * reindexing used by finite matchings and can also index translated lists. */
static Theorem shift_member_natural(Symbol n,Symbol x,Theorem nn,Theorem member) {
  Symbol h=get_thm(member)->x;
  return interval_apply(logic_from_truth(h,proof_equation(set_law("nat-member",n,x))),
    bool_implications_conjoin(logic_from_truth(h,logic_close(nn)),member));
}
static Theorem shift_integer_identity(Theorem nn,Symbol n) {
  Symbol h=get_thm(nn)->x;
  Theorem integer_fact=interval_apply(interval_law(h,"int-natural",n,n),nn);
  return interval_apply(interval_law(h,"to-int-identity",n,n),integer_fact);
}
static Theorem natural_shift_properties(void) {
  const char *deps[]={"to-nat-closed","int-natural","to-int-identity","int-add-cancel-left","natural-add-membership","natural-add-interval"};
  for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)prepare_arithmetic(deps[i]);
  prepare_set_theory("nat-member");
  Symbol n=un(to_nat,X),k=un(to_nat,Y),add=require_integer_add(state),body=term(add,ctx_lift(k),context.Bvar0);
  Symbol f=fun_graph(state,n,body),graph=require_function_graph(state),at=require_graph_apply(state);
  ArithmeticFolds scopes;arithmetic_folds_begin(&scopes,add);FolFold graph_fold,dj_fold;
  fol_fold_binder_begin(&graph_fold,graph,2);fol_fold_begin(&dj_fold,sets.Disjoint);
  Theorem nn=logic_from_truth(boolean.True,arith_law("to-nat-closed",X,X));
  Theorem nk=logic_from_truth(boolean.True,arith_law("to-nat-closed",Y,Y));
  nn=interval_match(nn,un(nat,n));nk=interval_match(nk,un(nat,k));
  Symbol predicate=fun_graph_injectivity_predicate(n,body),pair=fol_witness(predicate,false),a=un(boolean.P0,pair),b=un(boolean.P1,pair);
  Symbol members=and(set_in(a,n),set_in(b,n)),equal=eq_value(term(add,k,a),term(add,k,b)),h=and(members,equal);
  Theorem na=shift_member_natural(n,a,nn,logic_extract(h,set_in(a,n)));
  Theorem nb=shift_member_natural(n,b,nn,logic_extract(h,set_in(b,n)));
  Theorem canceled=interval_apply(interval_law(h,"int-add-cancel-left",term(boolean.Pair,a,b),k),logic_extract(h,equal));
  canceled=logic_eq_transitive(logic_eq_symmetry(shift_integer_identity(na,a)),canceled);
  canceled=logic_eq_transitive(canceled,shift_integer_identity(nb,b));
  Theorem injectivity=logic_close(fol_all_intro(predicate,logic_from_truth(boolean.True,proof_equation(logic_curry(canceled)))));
  Theorem inj=bool_apply_implication(fun_graph_injective(state,n,body),injectivity);
  Theorem domain=fun_graph_domain(state,n,body);
  Symbol image=set_image(n,body),sum=term(add,k,n),range=set_difference(sum,k);
  Theorem partition=interval_apply(interval_law(boolean.True,"natural-add-interval",k,n),bool_implications_conjoin(nk,nn));
  Theorem joined=interval_union_equation(partition,k,n),disjoint=logic_and_right(logic_and_right(partition));
  Theorem removed=interval_apply(logic_from_truth(boolean.True,proof_equation(set_disjoint_union_difference(k,image))),disjoint);
  Theorem change=fol_object_congruence(joined,set_difference(context.Bvar0,ctx_lift(k)));
  change=interval_match(change,eq_value(set_difference(set_union2(k,image),k),range));
  Theorem image_range=logic_eq_transitive(logic_eq_symmetry(removed),change);
  Theorem frange=logic_eq_transitive(logic_from_truth(boolean.True,fun_graph_range(state,n,body)),image_range);
  Symbol lb=context.Bvar0,la=un(boolean.P0,lb),lc=un(boolean.P1,lb),lf=ctx_lift(f);
  Symbol order=quant_all_implies(and(set_in(la,ctx_lift(n)),set_in(lc,ctx_lift(n))),
    eq_value(set_in(la,lc),set_in(term(at,lf,la),term(at,lf,lc))));
  pair=fol_witness(order,false);a=un(boolean.P0,pair);b=un(boolean.P1,pair);h=and(set_in(a,n),set_in(b,n));
  Theorem am=logic_and_left(logic_assume(h)),bm=logic_and_right(logic_assume(h));
  na=shift_member_natural(n,a,nn,am);nb=shift_member_natural(n,b,nn,bm);
  Theorem comparison=interval_apply(interval_law(h,"natural-add-membership",term(boolean.Pair,a,b),k),
    bool_implications_conjoin(bool_implications_conjoin(na,nb),logic_from_truth(h,logic_close(nk))));
  Theorem av=bool_implication_transitive(am,fun_graph_value(state,n,body,a));
  Theorem bv=bool_implication_transitive(bm,fun_graph_value(state,n,body,b));
  av=interval_match(av,eq_value(term(at,f,a),term(add,k,a)));
  bv=interval_match(bv,eq_value(term(at,f,b),term(add,k,b)));
  comparison=logic_eq_transitive(logic_eq_symmetry(comparison),logic_eq_symmetry(logic_eq_congruence(sets.In,av,bv)));
  Theorem ordered=fol_all_intro(order,logic_from_truth(boolean.True,proof_equation(comparison)));
  Theorem result=bool_implications_conjoin(logic_from_truth(boolean.True,inj),
    bool_implications_conjoin(logic_from_truth(boolean.True,domain),bool_implications_conjoin(frange,ordered)));
  fol_fold_end(&dj_fold);fol_fold_end(&graph_fold);arithmetic_folds_end(&scopes);
  return logic_close(result);
}
