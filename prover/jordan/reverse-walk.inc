/* Match the statement while the graph constructor remains folded, but allow
 * its enclosing reversal definition to expose the pair projections. A proof
 * may already have simplified p0(reverseWalk X) or p1(reverseWalk X); leaving
 * reversal folded here makes that harmless simplification order-dependent. */
static Theorem reverse_walk_finish(const char *name,Theorem result) {
  FolFold open;fol_unfold_begin(&open,require_reverse_walk(topology_state));
  Theorem out=walk_finish(name,result);fol_fold_end(&open);return out;
}
/* Generic vertex transport: graph facts do not depend on plane geometry. */
static Theorem reverse_walk_graph(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],mapfold,subfold;walk_scopes(folds,coordinates,axis,walk);
  Symbol map=require_reverse_walk(topology_state);proof_recipes_add_constructor(map);fol_fold_begin(&mapfold,map);
  Symbol sub=require_integer_sub(topology_state);proof_recipes_add_constructor(sub);fol_fold_begin(&subfold,sub);
  FolFold raw;fol_unfold_begin(&raw,require_reverse_walk(topology_state));
  Theorem def=topology_opened(map,X,X);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Symbol count=topology_walk_count(X);
  Theorem natural=logic_from_truth(boolean.True,topology_walk_count_natural(X));
  Theorem length=topology_chain(proof_diagonal_congruence(require_walk_count(topology_state),def),topology_exact_truth(logic_close(topology_walk_graph_count(count,graph.y,natural))));
  Theorem projection=def;
  Theorem function=topology_chain(fun_graph_function(topology_state,graph.x,graph.y),proof_diagonal_congruence(require_function(topology_state),proof_symm(projection)));
  Theorem domain=topology_exact_truth(fun_graph_domain(topology_state,graph.x,graph.y));
  domain=topology_chain(proof_diagonal_congruence(require_function_domain(topology_state),projection),domain);
  Theorem result=logic_close(bool_implications_conjoin(topology_exact_under(boolean.True,length),bool_implications_conjoin(logic_from_truth(boolean.True,function),topology_exact_under(boolean.True,domain))));
  result=reverse_walk_finish("reverse-walk-graph",result);
  fol_fold_end(&raw);fol_fold_end(&subfold);fol_fold_end(&mapfold);walk_end_scopes(folds,coordinates,axis,walk);return result;
}
static Theorem reverse_walk_value(void) {
  /* Prepare the shared graph recipe before installing geometric folds. */
  (void)fun_graph_value(topology_state,X,Y,X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],mapfold,subfold;walk_scopes(folds,coordinates,axis,walk);
  Symbol map=require_reverse_walk(topology_state);proof_recipes_add_constructor(map);fol_fold_begin(&mapfold,map);
  Symbol sub=require_integer_sub(topology_state);proof_recipes_add_constructor(sub);fol_fold_begin(&subfold,sub);
  Symbol w=X,apply=require_graph_apply(topology_state);
  Theorem def=topology_opened(map,w,w);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Symbol g=set_in(Y,unary(require_natural_successor(topology_state),topology_walk_count(w)));
  Theorem member=topology_matched(logic_assume(g),set_in(Y,graph.x));
  Theorem result=bool_implication_transitive(member,fun_graph_value(topology_state,graph.x,graph.y,Y));
  result=topology_equal_chain(result,topology_exact_under(g,fol_value(Y,graph.y)));
  Theorem projection=def;
  Theorem opening=topology_chain(proof_congruence(apply,projection,proof_refl(Y)),topology_opened(apply,get_thm(def)->f,Y));
  result=topology_equal_chain(topology_exact_under(g,opening),result);
  result=reverse_walk_finish("reverse-walk-value",result);
  fol_fold_end(&subfold);fol_fold_end(&mapfold);walk_end_scopes(folds,coordinates,axis,walk);return result;
}

/* These arithmetic facts are generic; no graph or plane definitions enter. */
static Theorem walk_arithmetic_truth(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem law=proof_equation(proof_instantiate(require_arithmetic_theorem(topology_state,c),x,y));
  return topology_chain(law,topology_opened(definition_require(topology_state,&c->recipe),x,y));
}
static Theorem walk_integer_fixed(Symbol n,Theorem natural) {
  Symbol integer=require_integer(topology_state),to=require_to_int(topology_state),g=get_thm(natural)->x;
  Theorem def=topology_opened(integer,n,n);ThmBody cases=topology_application(get_thm(def)->f,boolean.Or);
  Theorem typed=logic_rewrite_reverse(logic_or_intro(natural,cases.y,false),def);
  Theorem chosen=bool_implication_transitive(typed,topology_paste_selection(unary(integer,n),n,boolean.False,true));
  return topology_equal_chain(topology_exact_under(g,topology_opened(to,n,n)),chosen);
}
static Theorem reverse_walk_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("reverse-walk-graph"));require_topology_theorem(topology_state,jordan_challenge("reverse-walk-value"));
  const char *arithmetic[]={"int-neg-zero","int-add-zero-right","int-add-neg"};
  for(unsigned i=0;i<3;++i)require_arithmetic_theorem(topology_state,arithmetic_challenge(arithmetic[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[8];walk_scopes(folds,coordinates,axis,walk);
  Symbol op=require_reverse_walk(topology_state),end=require_walk_end(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),to=require_to_nat(topology_state),sub=require_integer_sub(topology_state),add=require_integer_add(topology_state),neg=require_integer_neg(topology_state),ops[]={op,end,nat,succ,to,sub,add,neg};
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol n=topology_walk_count(X),graph=(X),reversed=unary(op,X),g=unary(nat,n),apply=require_graph_apply(topology_state),next=unary(require_natural_successor(topology_state),n),domain=unary(succ,n);
  Theorem natural=logic_assume(g),length=logic_and_left(logic_from_truth(g,topology_truth("reverse-walk-graph",X,X))),fixed=topology_walk_fixed_natural(n,natural),nextEq=topology_walk_next_as_successor(n,natural);
  Theorem members[2];members[0]=topology_natural_zero_successor(n,natural);
  Theorem reflexive=logic_from_truth(g,proof_equation(eq_reflexive(n)));
  members[1]=logic_rewrite_reverse(logic_or_intro(reflexive,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  members[1]=logic_eq_rewrite(members[1],topology_guarded_argument(sets.In,logic_eq_symmetry(fixed),domain,false));
  Theorem subtractZero=arithmetic_difference_as_sum(topology_state,n,boolean.False);
  subtractZero=topology_chain(subtractZero,proof_congruence(add,proof_refl(n),topology_exact_truth(walk_arithmetic_truth("int-neg-zero",X,X))));
  subtractZero=topology_chain(subtractZero,topology_exact_truth(walk_arithmetic_truth("int-add-zero-right",n,n)));
  Theorem reflected[2];reflected[0]=topology_equal_chain(topology_exact_under(g,subtractZero),walk_integer_fixed(n,natural));
  reflected[0]=topology_equal_chain(reflected[0],logic_eq_symmetry(fixed));
  reflected[1]=topology_guarded_argument(sub,fixed,n,true);
  Theorem self=topology_chain(arithmetic_difference_as_sum(topology_state,n,n),topology_exact_truth(walk_arithmetic_truth("int-add-neg",n,n)));
  reflected[1]=topology_equal_chain(reflected[1],topology_exact_under(g,self));
  Symbol indices[]={boolean.False,unary(to,n)},endpoints[]={require_walk_start(topology_state),end};Theorem results[2];
  for(unsigned i=0;i<2;++i){
    members[i]=logic_eq_rewrite(members[i],topology_guarded_argument(sets.In,logic_eq_symmetry(nextEq),indices[i],true));
    Theorem value=topology_implication("reverse-walk-value",X,indices[i],topology_matched(members[i],set_in(indices[i],next)));
    Theorem opening=topology_exact_under(g,topology_opened(endpoints[i],reversed,reversed));
    if(i){Theorem count=fol_object_congruence(length,unary(to,context.Bvar0));opening=topology_equal_chain(opening,topology_guarded_argument(apply,count,(reversed),true));}
    results[i]=topology_equal_chain(opening,value);
    results[i]=topology_equal_chain(results[i],topology_guarded_argument(apply,reflected[i],graph,true));
    results[i]=topology_equal_chain(results[i],topology_exact_under(g,proof_symm(topology_opened(endpoints[1-i],X,X))));
  }
  Theorem answer=reverse_walk_finish("reverse-walk-endpoints",bool_implications_conjoin(results[0],results[1]));
  for(int i=7;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinates,axis,walk);return answer;
}
