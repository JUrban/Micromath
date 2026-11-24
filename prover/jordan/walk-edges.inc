/* Universal edge predicates share the graph/index work across refinements. */
static void walk_edge_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold extra[3]) {
  walk_scopes(folds,coordinates,axis,walk);
  Symbol ops[]={require_walk_edges(topology_state),require_append_walk(topology_state),require_walk_end(topology_state)};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);if(!i)fol_fold_binder_begin(extra+i,ops[i],2);else fol_fold_begin(extra+i,ops[i]);}
}
static void walk_edge_end(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold extra[3]) {
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  walk_end_scopes(folds,coordinates,axis,walk);
}
static Theorem zero_walk_edges(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],extra[3];walk_edge_scopes(folds,coordinates,axis,walk,extra);
  Symbol w=unary(require_zero_walk(topology_state),X);Theorem def=topology_opened(require_walk_edges(topology_state),w,Y);
  Symbol every=get_thm(def)->f,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);
  Symbol g=term(boolean.And,boolean.True,at.x);
  Theorem count=proof_diagonal_congruence(require_walk_count(topology_state),topology_opened(require_zero_walk(topology_state),X,X));
  count=topology_chain(count,topology_walk_singleton_count(unary(require_to_cpx(topology_state),X)));
  Theorem membership=logic_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(k),count));
  Theorem falsehood=logic_rewrite(topology_matched(membership,set_in(k,boolean.False)),set_empty(k));
  Theorem denied=logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
  Theorem result=fol_all_intro(every,logic_curry(logic_contradiction(falsehood,denied,at.y)));
  result=topology_chain(logic_close(result),proof_symm(def));walk_edge_end(folds,coordinates,axis,walk,extra);return result;
}
static Theorem append_walk_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("append-walk-old-value"));require_topology_theorem(topology_state,jordan_challenge("append-walk-end"));
  const char *deps[]={"successor-membership","nat-member","ordinal-successor-comparison"};for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(deps[i]));
  Symbol w=unary(boolean.P0,X),v=unary(boolean.P1,X),n=topology_walk_count(w);Theorem nextNatural=topology_walk_natural_next(n);
  FolFold folds[12],coordinates[8],axis[3],walk[6],extra[3];walk_edge_scopes(folds,coordinates,axis,walk,extra);
  Symbol edges=require_walk_edges(topology_state),valid=require_rectilinear_walk(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),resultWalk=term(require_append_walk(topology_state),w,v);
  Symbol old=(w),graph=(resultWalk),m=unary(next,n),end=unary(require_walk_end(topology_state),w),value=unary(require_to_cpx(topology_state),v);
  Symbol last=unary(definition_symbol(topology_state,"ite.RoundBool"),ctx_let(term(boolean.Pair,end,value),Y));
  Symbol g=term(boolean.And,unary(valid,w),term(boolean.And,term(edges,w,Y),last));
  Theorem given=logic_assume(g),assumption=logic_and_left(given),parts=fol_rewrite(assumption,topology_walk_structure(w)),natural=logic_and_left(parts);
  Theorem oldEdges=logic_rewrite(logic_and_left(logic_and_right(given)),topology_opened(edges,w,Y));
  Theorem target=topology_opened(edges,resultWalk,Y);Symbol every=get_thm(target)->f,k=fol_witness(every,false),kn=unary(next,k);
  ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem count=topology_walk_append_count(w,v,assumption);
  Theorem membership=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,logic_weaken(h,count),k,true),NULL);
  Theorem nk=logic_eq_rewrite(topology_matched(membership,set_in(k,m)),topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(h,natural)),k,true));
  Theorem splitShape=topology_exact_truth(topology_walk_set_truth("successor-membership",n,k)),split=logic_rewrite(topology_matched(nk,get_thm(splitShape)->out),splitShape);
  Symbol conditions[]={set_in(k,n),eq_value(k,n)};Theorem answers[2];
  for(unsigned i=0;i<2;++i) {
    Symbol b=term(boolean.And,h,conditions[i]);Theorem chosen=logic_and_right(logic_assume(b)),natn=logic_weaken(b,natural),a=logic_weaken(b,assumption),first,lastValue,property;
    if(!i) {
      Theorem member=topology_walk_successor_member(n,k,natn,logic_or_intro(chosen,eq_value(k,n),false));
      first=topology_implication("append-walk-old-value",w,term(boolean.Pair,v,k),bool_implications_conjoin(a,member));
      member=topology_walk_next_member(n,k,natn,chosen);
      lastValue=topology_implication("append-walk-old-value",w,term(boolean.Pair,v,kn),bool_implications_conjoin(a,member));
      property=logic_apply(fol_all_eliminate(logic_weaken(b,oldEdges),k),chosen);
    } else {
      Theorem nn=topology_walk_successor_member(n,n,natn,logic_or_intro(logic_from_truth(b,proof_equation(eq_reflexive(n))),set_in(n,n),true));
      first=topology_implication("append-walk-old-value",w,term(boolean.Pair,v,n),bool_implications_conjoin(a,nn));
      first=topology_equal_chain(topology_guarded_argument(apply,chosen,graph,true),first);
      Theorem oldEnd=topology_equal_chain(topology_exact_under(b,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,natn),old,true));
      first=topology_equal_chain(first,logic_eq_symmetry(oldEnd));
      Theorem endShape=topology_equal_chain(topology_exact_under(b,topology_opened(require_walk_end(topology_state),resultWalk,resultWalk)),topology_guarded_argument(apply,topology_guarded_argument(require_to_nat(topology_state),logic_weaken(b,count),Y,false),graph,true));
      Theorem endValue=topology_equal_chain(endShape,topology_guarded_argument(apply,topology_walk_fixed_natural(m,logic_from_truth(b,nextNatural)),graph,true));
      lastValue=topology_equal_chain(topology_guarded_argument(apply,fol_object_congruence(chosen,unary(next,context.Bvar0)),graph,true),logic_eq_symmetry(endValue));
      lastValue=topology_equal_chain(lastValue,topology_implication("append-walk-end",w,v,a));
      Theorem evaluate=topology_chain(ite_round_definition(ctx_let(term(boolean.Pair,end,value),Y)),fol_evaluate(term(boolean.Pair,end,value),Y));
      property=logic_rewrite(logic_weaken(b,logic_and_right(logic_and_right(given))),evaluate);
    }
    Symbol firstValue=topology_application(get_thm(first)->y,equality_axioms.Eq).y;
    Theorem pair=topology_equal_chain(topology_guarded_argument(boolean.Pair,first,term(apply,graph,kn),false),topology_guarded_argument(boolean.Pair,lastValue,firstValue,true));
    Theorem transport=fol_predicate_congruence(logic_eq_symmetry(pair),Y);
    answers[i]=topology_matched(logic_eq_rewrite(topology_matched(property,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport),at.y);
  }
  Theorem all=fol_all_intro(every,logic_curry(logic_or_cases(split,answers[0],answers[1])));
  Theorem result=logic_rewrite_reverse(topology_matched(all,get_thm(target)->f),target);
  walk_edge_end(folds,coordinates,axis,walk,extra);return result;
}
