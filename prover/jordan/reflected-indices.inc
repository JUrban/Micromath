/* Finite ordinal indices viewed through the established integer order. */
static Theorem index_integer_comparison(Symbol a,Symbol b,Theorem na,Theorem nb) {
  Theorem law=walk_arithmetic_truth("int-less-natural",a,b);ThmBody implication=topology_application(get_thm(law)->f,boolean.Impl);
  return logic_apply(logic_from_truth(get_thm(na)->x,law),topology_matched(bool_implications_conjoin(na,nb),implication.x));
}
static Theorem reflected_index_bounds(void) {
  const char *setsNeeded[]={"nat-successor","nat-member","successor-membership"};for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setsNeeded[i]));
  const char *ints[]={"int-less-natural","int-less-asymmetric","int-less-irreflexive","int-less-comparison"};for(unsigned i=0;i<4;++i)require_arithmetic_theorem(topology_state,arithmetic_challenge(ints[i]));
  (void)arithmetic_natural_difference_bounds(topology_state,X,Y);
  FolFold fold[5];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),sub=require_integer_sub(topology_state),less=require_integer_less(topology_state),to=require_to_int(topology_state),ops[]={nat,succ,sub,less,to};for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(fold+i,ops[i]);}
  Symbol n=X,k=Y,sn=unary(succ,n),g=term(boolean.And,unary(nat,n),set_in(k,sn)),d=term(sub,n,k);
  Theorem given=logic_assume(g),nn=logic_and_left(given),member=logic_and_right(given),ns=topology_walk_set_apply("nat-successor",n,n,nn);
  Theorem nk=topology_walk_set_apply("nat-member",sn,k,bool_implications_conjoin(ns,member));
  Theorem membership=topology_exact_truth(topology_walk_set_truth("successor-membership",n,k));
  Theorem cases=logic_rewrite(topology_matched(member,get_thm(membership)->out),membership);
  cases=topology_matched(cases,term(boolean.Or,set_in(k,n),eq_value(k,n)));
  Symbol firstGuard=term(boolean.And,g,set_in(k,n)),secondGuard=term(boolean.And,g,eq_value(k,n)),kn=term(less,k,n),nkLess=term(less,n,k);
  Theorem cmp=index_integer_comparison(k,n,logic_weaken(firstGuard,nk),logic_weaken(firstGuard,nn));
  Theorem smaller=logic_eq_rewrite(logic_and_right(logic_assume(firstGuard)),logic_eq_symmetry(cmp));
  Theorem asym=walk_arithmetic_truth("int-less-asymmetric",k,n);
  asym=topology_chain(asym,fol_equal(get_thm(asym)->f,unary(boolean.Not,term(boolean.And,kn,nkLess))));
  asym=topology_chain(asym,bool_not_and(kn,nkLess));asym=topology_chain(asym,proof_symm(topology_opened(boolean.Impl,kn,unary(boolean.Not,nkLess))));
  Theorem first=logic_apply(logic_from_truth(firstGuard,asym),smaller);
  Theorem same=logic_and_right(logic_assume(secondGuard)),transport=topology_guarded_argument(less,logic_eq_symmetry(same),n,true);
  transport=logic_eq_argument(boolean.Not,transport,boolean.False,false);
  Theorem second=logic_eq_rewrite(logic_from_truth(secondGuard,walk_arithmetic_truth("int-less-irreflexive",n,n)),transport);
  Theorem weak=logic_or_cases(cases,first,second);
  Theorem bounds=arithmetic_natural_difference_bounds(topology_state,n,k);
  bounds=bool_implication_transitive(topology_matched(bool_implications_conjoin(nn,bool_implications_conjoin(nk,weak)),get_thm(bounds)->x),bounds);
  Theorem nd=logic_and_left(bounds),upper=logic_and_right(bounds);
  Symbol dn=term(less,d,n),equal=eq_value(unary(to,d),unary(to,n)),bad=term(less,n,d),tail=term(boolean.Or,equal,bad),target=set_in(d,sn);
  Theorem alternatives=logic_from_truth(g,walk_arithmetic_truth("int-less-comparison",d,n));alternatives=topology_matched(alternatives,term(boolean.Or,dn,tail));
  Symbol h=term(boolean.And,g,dn);Theorem dnMember=logic_eq_rewrite(logic_and_right(logic_assume(h)),index_integer_comparison(d,n,logic_weaken(h,nd),logic_weaken(h,nn)));
  Theorem inclusion=logic_rewrite_reverse(logic_or_intro(dnMember,eq_value(d,n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",n,d)));
  Symbol rest=term(boolean.And,g,tail),yes=term(boolean.And,rest,equal),no=term(boolean.And,rest,bad);
  Theorem normalized=logic_and_right(logic_assume(yes));
  normalized=topology_equal_chain(logic_eq_symmetry(walk_integer_fixed(d,logic_weaken(yes,nd))),normalized);normalized=topology_equal_chain(normalized,walk_integer_fixed(n,logic_weaken(yes,nn)));
  Theorem equalMember=logic_rewrite_reverse(logic_or_intro(normalized,set_in(d,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,d)));
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(no)),topology_matched(logic_weaken(no,upper),unary(boolean.Not,bad)),target);
  Theorem inside=logic_or_cases(alternatives,inclusion,logic_or_cases(logic_and_right(logic_assume(rest)),equalMember,impossible));
  Theorem answer=walk_finish("reflected-index-bounds",bool_implications_conjoin(nd,inside));
  for(int i=4;i>=0;--i)fol_fold_end(fold+i);
  return answer;
}
static Theorem reflected_index_involution(void) {
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  (void)arithmetic_reflection_twice(topology_state,X,Y);
  FolFold fold[3];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),sub=require_integer_sub(topology_state),ops[]={nat,succ,sub};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(fold+i,ops[i]);}
  Symbol g=term(boolean.And,unary(nat,X),set_in(Y,unary(succ,X)));
  Theorem given=logic_assume(g),ns=topology_walk_set_apply("nat-successor",X,X,logic_and_left(given));
  Theorem nk=topology_walk_set_apply("nat-member",unary(succ,X),Y,bool_implications_conjoin(ns,logic_and_right(given)));
  Theorem answer=topology_equal_chain(topology_exact_under(g,arithmetic_reflection_twice(topology_state,X,Y)),walk_integer_fixed(Y,nk));
  answer=walk_finish("reflected-index-involution",answer);
  for(int i=2;i>=0;--i)fol_fold_end(fold+i);
  return answer;
}
static Theorem reflected_index_adjacency(void) {
  require_topology_theorem(topology_state,jordan_challenge("reflected-index-bounds"));require_topology_theorem(topology_state,jordan_challenge("reflected-index-involution"));
  (void)arithmetic_reflection_step(topology_state,X,Y);
  FolFold fold[5];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),sub=require_integer_sub(topology_state),next=require_natural_successor(topology_state),add=require_integer_add(topology_state),ops[]={nat,succ,sub,next,add};for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(fold+i,ops[i]);}
  Symbol n=X,k=Y,kn=unary(next,k),j=term(sub,n,kn),g=term(boolean.And,unary(nat,n),set_in(k,n));
  Theorem given=logic_assume(g),nn=logic_and_left(given),member=logic_and_right(given),nk=topology_walk_set_apply("nat-member",n,k,given);
  Theorem bound=topology_walk_next_member(n,k,nn,member),nSucc=topology_walk_next_as_successor(n,nn);
  bound=logic_eq_rewrite(bound,topology_guarded_argument(sets.In,nSucc,kn,true));
  Theorem assumptions=bool_implications_conjoin(nn,bound),bounds=topology_implication("reflected-index-bounds",n,kn,assumptions),nj=logic_and_left(bounds);
  Theorem involution=topology_implication("reflected-index-involution",n,kn,assumptions);
  Theorem membership=topology_exact_truth(topology_walk_set_truth("successor-membership",n,j));
  Theorem cases=logic_rewrite(topology_matched(logic_and_right(bounds),get_thm(membership)->out),membership);
  cases=topology_matched(cases,term(boolean.Or,set_in(j,n),eq_value(j,n)));
  Symbol yes=term(boolean.And,g,set_in(j,n)),no=term(boolean.And,g,eq_value(j,n));
  Theorem same=logic_and_right(logic_assume(no)),zero=topology_guarded_argument(sub,same,n,true);
  Theorem self=topology_chain(arithmetic_difference_as_sum(topology_state,n,n),topology_exact_truth(walk_arithmetic_truth("int-add-neg",n,n)));
  zero=topology_equal_chain(zero,topology_exact_under(no,self));
  zero=topology_equal_chain(logic_eq_symmetry(logic_weaken(no,involution)),zero);
  Theorem kSame=logic_from_truth(no,proof_equation(eq_reflexive(k)));
  Theorem own=logic_rewrite_reverse(logic_or_intro(kSame,set_in(k,k),true),topology_exact_truth(topology_walk_set_truth("successor-membership",k,k)));
  Theorem kSucc=topology_walk_next_as_successor(k,logic_weaken(no,nk));
  own=logic_eq_rewrite(own,topology_guarded_argument(sets.In,logic_eq_symmetry(kSucc),k,true));
  own=logic_eq_rewrite(own,topology_guarded_argument(sets.In,zero,k,true));own=logic_rewrite(own,set_empty(k));
  Theorem impossible=logic_contradiction(own,logic_from_truth(no,bool_evaluate(unary(boolean.Not,boolean.False))),set_in(j,n));
  Theorem index=logic_or_cases(cases,logic_and_right(logic_assume(yes)),impossible);
  Theorem kPlus=topology_equal_chain(topology_walk_next_as_successor(k,nk),arithmetic_natural_successor_add(topology_state,nk));
  Theorem step=topology_equal_chain(topology_walk_next_as_successor(j,nj),arithmetic_natural_successor_add(topology_state,nj));
  Theorem reflected=topology_guarded_argument(sub,kPlus,n,true);reflected=topology_guarded_argument(add,reflected,boolean.True,false);
  step=topology_equal_chain(step,reflected);step=topology_equal_chain(step,topology_exact_under(g,arithmetic_reflection_step(topology_state,n,k)));
  Theorem answer=walk_finish("reflected-index-adjacency",bool_implications_conjoin(nj,bool_implications_conjoin(index,step)));
  for(int i=4;i>=0;--i)fol_fold_end(fold+i);
  return answer;
}
