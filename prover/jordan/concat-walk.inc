/* Shared graph interfaces, independent of endpoint matching and geometry. */
static void concat_walk_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold more[6]) {
  walk_scopes(folds,coordinates,axis,walk);
  Symbol ops[]={require_concat_walk(topology_state),require_to_nat(topology_state),require_natural(topology_state),require_integer_add(topology_state),require_integer_sub(topology_state),require_successor(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
}
static void concat_walk_scopes_end(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold more[6]) {
  for(int i=5;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinates,axis,walk);
}
static Theorem concat_walk_graph(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  FolFold raw;fol_unfold_begin(&raw,require_concat_walk(topology_state));
  Theorem def=topology_opened(require_concat_walk(topology_state),X,Y);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Symbol to=require_to_nat(topology_state),a=unary(to,topology_walk_count(X)),b=unary(to,topology_walk_count(Y)),count=term(require_integer_add(topology_state),a,b);
  Theorem an=logic_from_truth(boolean.True,walk_arithmetic_truth("to-nat-closed",topology_walk_count(X),X)),bn=logic_from_truth(boolean.True,walk_arithmetic_truth("to-nat-closed",topology_walk_count(Y),Y));
  Theorem natural=logic_and_left(sum_natural_interval(a,b,bool_implications_conjoin(an,bn)));
  Theorem length=topology_chain(proof_diagonal_congruence(require_walk_count(topology_state),def),topology_exact_truth(logic_close(topology_walk_graph_count(count,graph.y,natural))));
  Theorem projection=def;
  Theorem function=topology_chain(fun_graph_function(topology_state,graph.x,graph.y),proof_diagonal_congruence(require_function(topology_state),proof_symm(projection)));
  Theorem domain=topology_chain(proof_diagonal_congruence(require_function_domain(topology_state),projection),topology_exact_truth(fun_graph_domain(topology_state,graph.x,graph.y)));
  Theorem result=logic_close(bool_implications_conjoin(topology_exact_under(boolean.True,length),bool_implications_conjoin(logic_from_truth(boolean.True,function),topology_exact_under(boolean.True,domain))));
  fol_fold_end(&raw);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem concat_walk_length_natural(void) {
  require_topology_theorem(topology_state,jordan_challenge("concat-walk-graph"));require_arithmetic_theorem(topology_state,arithmetic_challenge("natural-add-interval"));require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-closed"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol to=require_to_nat(topology_state),n=unary(to,topology_walk_count(X)),m=unary(to,topology_walk_count(Y));
  Theorem first=logic_from_truth(boolean.True,walk_arithmetic_truth("to-nat-closed",topology_walk_count(X),X)),second=logic_from_truth(boolean.True,walk_arithmetic_truth("to-nat-closed",topology_walk_count(Y),Y));
  Theorem law=walk_arithmetic_truth("natural-add-interval",n,m);ThmBody implication=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem sum=logic_and_left(logic_apply(logic_from_truth(boolean.True,law),topology_matched(bool_implications_conjoin(first,second),implication.x)));
  Theorem length=logic_and_left(logic_from_truth(boolean.True,topology_truth("concat-walk-graph",X,Y)));
  Theorem transport=fol_predicate_congruence(logic_eq_symmetry(length),unary(require_natural(topology_state),context.Bvar0));
  Theorem result=logic_close(logic_eq_rewrite(topology_matched(sum,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport));
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem concat_walk_value(void) {
  (void)fun_graph_value(topology_state,X,Y,X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol first=unary(boolean.P0,X),second=unary(boolean.P1,X),apply=require_graph_apply(topology_state),op=require_concat_walk(topology_state),to=require_to_nat(topology_state),total=term(require_integer_add(topology_state),unary(to,topology_walk_count(first)),unary(to,topology_walk_count(second)));
  Theorem def=topology_opened(op,first,second);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Symbol g=set_in(Y,unary(require_natural_successor(topology_state),total));
  Theorem result=bool_implication_transitive(topology_matched(logic_assume(g),set_in(Y,graph.x)),fun_graph_value(topology_state,graph.x,graph.y,Y));
  result=topology_equal_chain(result,topology_exact_under(g,fol_value(Y,graph.y)));
  Theorem projection=def;
  Theorem opening=topology_chain(proof_congruence(apply,projection,proof_refl(Y)),topology_opened(apply,get_thm(def)->f,Y));
  result=topology_equal_chain(topology_exact_under(g,opening),result);result=walk_finish("concat-walk-value",result);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static void concat_count_facts(Symbol first,Symbol second,Symbol guard,Theorem *nn,Theorem *nm,Theorem *sum) {
  Symbol rawN=topology_walk_count(first),rawM=topology_walk_count(second),n=unary(require_to_nat(topology_state),rawN),m=unary(require_to_nat(topology_state),rawM);
  *nn=logic_from_truth(guard,walk_arithmetic_truth("to-nat-closed",rawN,rawN));
  *nm=logic_from_truth(guard,walk_arithmetic_truth("to-nat-closed",rawM,rawM));
  *sum=logic_and_left(sum_natural_interval(n,m,bool_implications_conjoin(*nn,*nm)));
}
static Theorem concat_walk_selected_value(bool suffix) {
  require_topology_theorem(topology_state,jordan_challenge("concat-walk-value"));require_topology_theorem(topology_state,jordan_challenge("concat-walk-length-natural"));
  require_topology_theorem(topology_state,jordan_challenge(suffix?"sum-index-shift":"sum-index-left"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol first=unary(boolean.P0,X),second=unary(boolean.P1,X),to=require_to_nat(topology_state),rawM=topology_walk_count(second),n=unary(to,topology_walk_count(first)),m=unary(to,rawM),add=require_integer_add(topology_state),sub=require_integer_sub(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),total=term(add,n,m),index=suffix?term(add,n,Y):Y;
  Symbol g=set_in(Y,suffix?unary(next,rawM):n);Theorem given=logic_assume(g),nn,nm,ns;concat_count_facts(first,second,g,&nn,&nm,&ns);
  Theorem indexMember=given;
  if(suffix)indexMember=logic_rewrite(given,proof_congruence(sets.In,proof_refl(Y),topology_opened(next,rawM,rawM)));
  Theorem fact=topology_implication(suffix?"sum-index-shift":"sum-index-left",term(boolean.Pair,n,m),Y,bool_implications_conjoin(bool_implications_conjoin(nn,nm),indexMember));
  Theorem inside=suffix?logic_and_left(fact):fact;
  inside=logic_eq_rewrite(inside,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(total,ns)),index,true));
  Theorem result=topology_implication("concat-walk-value",X,index,inside);
  Symbol condition=set_in(index,n),left=term(apply,first,index),right=term(apply,second,term(sub,index,n));
  Theorem selection=bool_implication_transitive(suffix?logic_and_left(logic_and_right(fact)):given,topology_paste_selection(condition,left,right,!suffix));
  result=topology_equal_chain(result,selection);
  if(suffix)result=topology_equal_chain(result,topology_guarded_argument(apply,logic_and_right(logic_and_right(fact)),second,true));
  result=walk_finish(suffix?"concat-walk-right-value":"concat-walk-left-value",result);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem concat_walk_left_value(void){return concat_walk_selected_value(false);}
static Theorem concat_walk_right_value(void){return concat_walk_selected_value(true);}
static Theorem concat_walk_end(void) {
  require_topology_theorem(topology_state,jordan_challenge("concat-walk-right-value"));require_topology_theorem(topology_state,jordan_challenge("concat-walk-graph"));require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],endfold;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol op=require_concat_walk(topology_state),end=require_walk_end(topology_state),to=require_to_nat(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),joined=term(op,X,Y),rawM=topology_walk_count(Y),n=unary(to,topology_walk_count(X)),m=unary(to,rawM),total=term(require_integer_add(topology_state),n,m);
  proof_recipes_add_constructor(end);fol_fold_begin(&endfold,end);
  Theorem nn,nm,ns;concat_count_facts(X,Y,boolean.True,&nn,&nm,&ns);
  Theorem member=topology_walk_successor_member(m,m,nm,logic_or_intro(logic_from_truth(boolean.True,proof_equation(eq_reflexive(m))),set_in(m,m),true));
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,topology_walk_next_as_successor(m,nm),m,true));
  member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(m),topology_opened(next,rawM,rawM)));
  Theorem value=topology_implication("concat-walk-right-value",term(boolean.Pair,X,Y),m,member),length=logic_and_left(logic_from_truth(boolean.True,topology_truth("concat-walk-graph",X,Y)));
  Theorem normalized=topology_equal_chain(fol_object_congruence(length,unary(to,context.Bvar0)),topology_walk_fixed_natural(total,ns));
  Theorem result=topology_equal_chain(topology_exact_under(boolean.True,topology_opened(end,joined,joined)),topology_guarded_argument(apply,normalized,(joined),true));
  result=topology_equal_chain(result,value);result=topology_equal_chain(result,topology_exact_under(boolean.True,proof_symm(topology_opened(end,Y,Y))));
  result=logic_close(result);fol_fold_end(&endfold);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

/* Include the shared vertex in the prefix law, using the endpoint equation. */
static Theorem concat_walk_prefix_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("concat-walk-left-value"));require_topology_theorem(topology_state,jordan_challenge("concat-walk-right-value"));require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-zero-right"));require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[2];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol op=require_concat_walk(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),succ=require_successor(topology_state),to=require_to_nat(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),ops[]={end,succ};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol first=unary(boolean.P0,X),second=unary(boolean.P1,X),joined=term(op,first,second),graph=(joined),rawN=topology_walk_count(first),rawM=topology_walk_count(second),n=unary(to,rawN),m=unary(to,rawM),zero=boolean.False;
  Symbol g=term(boolean.And,eq_value(unary(end,first),unary(start,second)),set_in(Y,unary(next,rawN)));
  Theorem given=logic_assume(g),join=logic_and_left(given),nn,nm,ns;concat_count_facts(first,second,g,&nn,&nm,&ns);
  Theorem member=logic_rewrite(logic_and_right(given),proof_congruence(sets.In,proof_refl(Y),topology_opened(next,rawN,rawN)));
  Theorem cases=logic_rewrite(member,topology_exact_truth(topology_walk_set_truth("successor-membership",n,Y)));cases=topology_matched(cases,term(boolean.Or,set_in(Y,n),eq_value(Y,n)));Theorem branches[2];
  Symbol h=term(boolean.And,g,set_in(Y,n));branches[0]=topology_implication("concat-walk-left-value",X,Y,logic_and_right(logic_assume(h)));
  h=term(boolean.And,g,eq_value(Y,n));Theorem same=logic_and_right(logic_assume(h)),bound=topology_natural_zero_successor(m,logic_weaken(h,nm));
  bound=logic_rewrite_reverse(bound,proof_congruence(sets.In,proof_refl(zero),topology_opened(next,rawM,rawM)));
  Theorem value=topology_implication("concat-walk-right-value",X,zero,bound);
  Theorem index=topology_equal_chain(logic_from_truth(h,walk_arithmetic_truth("int-add-zero-right",n,n)),walk_integer_fixed(n,logic_weaken(h,nn)));
  value=topology_equal_chain(logic_eq_symmetry(topology_guarded_argument(apply,index,graph,true)),value);
  value=topology_equal_chain(topology_guarded_argument(apply,same,graph,true),value);
  value=topology_equal_chain(value,topology_exact_under(h,proof_symm(topology_opened(start,second,second))));value=topology_equal_chain(value,logic_eq_symmetry(logic_weaken(h,join)));
  value=topology_equal_chain(value,topology_exact_under(h,topology_opened(end,first,first)));branches[1]=topology_equal_chain(value,topology_guarded_argument(apply,logic_eq_symmetry(same),(first),true));
  Symbol conclusion=eq_value(term(apply,graph,Y),term(apply,(first),Y));
  for(unsigned i=0;i<2;++i)branches[i]=topology_matched(branches[i],conclusion);
  Theorem result=walk_finish("concat-walk-prefix-value",logic_or_cases(cases,branches[0],branches[1]));
  for(int i=1;i>=0;--i)fol_fold_end(extra+i);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
static Theorem concat_walk_start(void) {
  require_topology_theorem(topology_state,jordan_challenge("concat-walk-prefix-value"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],endfold;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol op=require_concat_walk(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),next=require_natural_successor(topology_state),rawN=topology_walk_count(X),n=unary(require_to_nat(topology_state),rawN),g=eq_value(unary(end,X),unary(start,Y));
  proof_recipes_add_constructor(end);fol_fold_begin(&endfold,end);
  Theorem nn,nm,ns;concat_count_facts(X,Y,g,&nn,&nm,&ns);
  Theorem member=topology_natural_zero_successor(n,nn);member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(boolean.False),topology_opened(next,rawN,rawN)));
  Theorem value=topology_implication("concat-walk-prefix-value",term(boolean.Pair,X,Y),boolean.False,bool_implications_conjoin(logic_assume(g),member));
  Theorem result=topology_equal_chain(topology_exact_under(g,topology_opened(start,term(op,X,Y),term(op,X,Y))),value);result=topology_equal_chain(result,topology_exact_under(g,proof_symm(topology_opened(start,X,X))));
  result=walk_finish("concat-walk-start",result);fol_fold_end(&endfold);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
