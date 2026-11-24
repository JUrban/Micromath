static Theorem coordinate_apply(Theorem rule,Theorem premise) {
  return fol_apply_bounded(rule,premise,NULL);
}
/* Order along the vertex graph, independent of a chosen construction witness. */
static Theorem coordinate_walk_step(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol w=unary(boolean.P0,X),s=unary(boolean.P1,X),g=term(boolean.And,term(require_coordinate_walk(topology_state),w,s),set_in(Y,topology_walk_count(w))),apply=require_graph_apply(topology_state),graph=(w);
  Theorem given=logic_assume(g),parts=fol_rewrite(logic_and_left(given),topology_opened(require_coordinate_walk(topology_state),w,s));
  Theorem oldEdges=logic_and_right(logic_and_right(logic_and_right(parts)));
  Symbol predicate=term(require_next_coordinate(topology_state),context.Bvar0,ctx_lift(s));
  Theorem all=fol_rewrite(topology_matched(oldEdges,term(require_walk_edges(topology_state),w,predicate)),topology_opened(require_walk_edges(topology_state),w,predicate));
  Theorem adjacent=coordinate_apply(fol_all_eliminate(all,Y),logic_and_right(given));
  Symbol pair=term(boolean.Pair,term(apply,graph,Y),term(apply,graph,unary(require_natural_successor(topology_state),Y)));
  Theorem next=topology_opened(require_next_coordinate(topology_state),pair,s);
  parts=fol_rewrite(topology_matched(adjacent,get_thm(next)->out),next);
  Theorem result=logic_and_left(logic_and_right(logic_and_right(parts)));
  result=walk_finish("coordinate-walk-step",result);topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
static Symbol coordinate_monotone_property(Symbol index,Symbol w) {
  Symbol graph=w,succ=require_successor(topology_state),apply=require_graph_apply(topology_state),le=require_real_le(topology_state);
  Symbol all=quant_all_implies(set_in(context.Bvar0,unary(succ,ctx_lift(index))),term(le,term(apply,ctx_lift(graph),context.Bvar0),ctx_lift(term(apply,graph,index))));
  return term(boolean.Impl,set_in(index,unary(succ,topology_walk_count(w))),all);
}
static Theorem coordinate_walk_monotone(void) {
  require_topology_theorem(topology_state,jordan_challenge("coordinate-walk-step"));
  const char *deps[]={"nat-weak-induction","successor-membership","nat-member","ordinal-successor-comparison"};for(unsigned i=0;i<4;++i)require_set_theory_theorem(topology_state,set_theory_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  Symbol w=unary(boolean.P0,X),s=unary(boolean.P1,X),n=topology_walk_count(w);Theorem nextNatural=topology_walk_natural_next(n);
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5],more[2];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol succ=require_successor(topology_state),nat=require_natural(topology_state),ops[]={succ,nat};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol apply=require_graph_apply(topology_state),graph=(w),le=require_real_le(topology_state),lt=require_real_less(topology_state),outer=term(require_coordinate_walk(topology_state),w,s),zero=boolean.False;
  Theorem cw=logic_assume(outer),parts=fol_rewrite(cw,topology_opened(require_coordinate_walk(topology_state),w,s)),valid=logic_and_left(parts),natn=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
  Symbol predicate=coordinate_monotone_property(context.Bvar0,ctx_lift(w));Theorem law=topology_walk_set_truth("nat-weak-induction",predicate,predicate);ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And);
  Symbol base=coordinate_monotone_property(zero,w);ThmBody baseShape=topology_application(base,boolean.Impl);Symbol i=fol_witness(baseShape.y,false),h=term(boolean.And,outer,baseShape.x),g=term(boolean.And,h,set_in(i,unary(succ,zero)));
  Theorem shape=topology_exact_truth(topology_walk_set_truth("successor-membership",zero,i));Symbol same=eq_value(i,zero);
  shape=topology_chain(shape,proof_congruence(boolean.Or,set_empty(i),proof_refl(same)));shape=topology_chain(shape,boolean_equation(get_thm(shape)->f,same,1,&same));
  Theorem equal=fol_rewrite(logic_and_right(logic_assume(g)),shape),valueEqual=topology_guarded_argument(apply,equal,graph,true);
  Theorem transport=topology_guarded_argument(le,logic_eq_symmetry(valueEqual),term(apply,graph,zero),false);
  Theorem reflexive=logic_from_truth(g,le_reflexive(term(apply,graph,zero)));
  Theorem at=logic_eq_rewrite(topology_matched(reflexive,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem baseProof=logic_curry(fol_all_intro(baseShape.y,logic_curry(at)));
  Theorem evaluate=topology_chain(ite_round_definition(ctx_let(zero,predicate)),fol_evaluate(zero,predicate));
  baseProof=fol_rewrite_reverse(topology_matched(baseProof,get_thm(evaluate)->f),evaluate);
  Symbol stepAll=premise.y,j=fol_witness(stepAll,false),sn=unary(succ,n),sj=unary(succ,j);ThmBody step=topology_application(get_thm(fol_evaluate(j,fol_body(stepAll,false)))->f,boolean.Impl),stepBody=topology_application(step.y,boolean.Impl),newShape=topology_application(stepBody.y,boolean.Impl);
  h=term(boolean.And,outer,step.x);Symbol ihguard=term(boolean.And,h,stepBody.x);g=term(boolean.And,ihguard,newShape.x);
  Theorem natj=logic_extract(g,step.x),ordj=logic_and_left(fol_rewrite(natj,topology_opened(nat,j,j))),ordn=logic_and_left(fol_rewrite(logic_weaken(g,natn),topology_opened(nat,n,n)));
  Theorem comparison=topology_walk_set_apply("ordinal-successor-comparison",j,n,bool_implications_conjoin(ordj,ordn));
  Theorem jn=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(g)),set_in(sj,sn)),comparison);
  Theorem oldBound=fol_rewrite_reverse(logic_or_intro(jn,eq_value(j,n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",n,j)));
  Theorem oldAll=coordinate_apply(logic_weaken(g,logic_and_right(logic_assume(ihguard))),oldBound);
  Theorem strict=topology_implication("coordinate-walk-step",X,j,bool_implications_conjoin(logic_weaken(g,cw),jn));
  Theorem nextEqual=topology_walk_next_as_successor(j,natj),rightValue=topology_guarded_argument(apply,nextEqual,graph,true);
  transport=topology_guarded_argument(lt,rightValue,term(apply,graph,j),true);
  strict=logic_eq_rewrite(topology_matched(strict,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem weak=topology_strict_to_weak(term(apply,graph,j),term(apply,graph,sj),strict);
  i=fol_witness(newShape.y,false);Symbol local=term(boolean.And,g,set_in(i,unary(succ,sj)));
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(local)),topology_exact_truth(topology_walk_set_truth("successor-membership",sj,i)));
  Symbol yes=term(boolean.And,local,set_in(i,sj)),no=term(boolean.And,local,eq_value(i,sj));
  Theorem previous=coordinate_apply(fol_all_eliminate(logic_weaken(yes,oldAll),i),logic_and_right(logic_assume(yes)));
  Theorem first=topology_transitive(term(apply,graph,i),term(apply,graph,j),term(apply,graph,sj),previous,logic_weaken(yes,weak));
  valueEqual=topology_guarded_argument(apply,logic_and_right(logic_assume(no)),graph,true);
  transport=topology_guarded_argument(le,logic_eq_symmetry(valueEqual),term(apply,graph,sj),false);
  Theorem second=logic_eq_rewrite(topology_matched(logic_from_truth(no,le_reflexive(term(apply,graph,sj))),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem each=fol_all_intro(newShape.y,logic_curry(logic_or_cases(cases,first,second)));
  Theorem steps=fol_all_intro(stepAll,logic_curry(logic_curry(logic_curry(each))));
  Theorem induction=coordinate_apply(logic_from_truth(outer,law),topology_matched(bool_implications_conjoin(baseProof,steps),statement.x));
  Symbol index=unary(boolean.P0,Y),last=unary(boolean.P1,Y),finalGuard=term(boolean.And,outer,term(boolean.And,set_in(last,sn),set_in(index,unary(succ,last))));
  Theorem finalGiven=logic_assume(finalGuard),bounds=logic_and_right(finalGiven);
  Theorem natSuccessor=logic_eq_rewrite(logic_from_truth(finalGuard,nextNatural),fol_predicate_congruence(topology_walk_next_as_successor(n,logic_weaken(finalGuard,natn)),unary(nat,context.Bvar0)));
  Theorem naturalLast=topology_walk_set_apply("nat-member",sn,last,bool_implications_conjoin(natSuccessor,logic_and_left(bounds)));
  Theorem result=coordinate_apply(fol_all_eliminate(logic_weaken(finalGuard,induction),last),naturalLast);
  result=coordinate_apply(result,logic_and_left(bounds));result=coordinate_apply(fol_all_eliminate(result,index),logic_and_right(bounds));
  result=walk_finish("coordinate-walk-monotone",result);
  for(int k=1;k>=0;--k)fol_fold_end(more+k);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
static Theorem walk_vertex_range(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3];walk_edge_scopes(folds,coordinates,axis,walk,edges);
  Symbol n=topology_walk_count(X),graph=(X),g=term(boolean.And,unary(require_rectilinear_walk(topology_state),X),set_in(Y,unary(require_successor(topology_state),n)));
  Theorem given=logic_assume(g),parts=fol_rewrite(logic_and_left(given),topology_walk_structure(X)),natural=logic_and_left(parts),rest=logic_and_right(parts),function=logic_and_left(rest),domain=logic_and_left(logic_and_right(rest));
  domain=topology_equal_chain(domain,topology_walk_next_as_successor(n,natural));
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(domain),Y,true);
  Theorem member=logic_eq_rewrite(topology_matched(logic_and_right(given),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  FolFold raw;fol_unfold_begin(&raw,require_graph_apply(topology_state));
  Theorem result=bool_implication_transitive(bool_implications_conjoin(topology_matched(function,fun_function(graph)),topology_matched(member,set_in(Y,fun_domain(graph)))),fun_apply_range(graph,Y));
  Theorem value=topology_opened(require_graph_apply(topology_state),graph,Y),shape=proof_congruence(sets.In,value,proof_refl(fun_image(graph)));
  result=fol_rewrite_reverse(topology_matched(result,get_thm(shape)->f),shape);
  result=walk_finish("walk-vertex-range",result);fol_fold_end(&raw);walk_edge_end(folds,coordinates,axis,walk,edges);return result;
}
static Theorem natural_zero_successor_schema(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-nonzero"));require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-zero-order"));
  Symbol nat=require_natural(topology_state),g=unary(nat,n),sn=unary(require_successor(topology_state),n);
  Theorem natural=logic_assume(g),next=logic_from_truth(g,topology_walk_natural_next(n));
  next=fol_eq_rewrite_bounded(next,topology_guarded_argument(nat,topology_walk_next_as_successor(n,natural),Y,false),NULL);
  Theorem ordinal=logic_and_left(fol_rewrite(next,topology_opened(nat,sn,sn))),comparison=topology_walk_set_apply("ordinal-zero-order",sn,sn,ordinal);
  Theorem nonzero=logic_from_truth(g,topology_walk_set_truth("successor-nonzero",n,n)),transport=logic_eq_symmetry(comparison);
  return logic_eq_rewrite(topology_matched(nonzero,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
}
Theorem topology_natural_zero_successor(Symbol n,Theorem natural) {
  const ProofRecipe r={.library=true,.name="geometry zero in natural successor.v2",.arity=1,.derive=natural_zero_successor_schema};
  Theorem law=proof_recipe_apply(&r,n,Y,Y);
  return bool_implication_transitive(topology_matched(natural,get_thm(law)->x),law);
}
static Theorem coordinate_walk_vertex_bounds(void) {
  require_topology_theorem(topology_state,jordan_challenge("coordinate-walk-monotone"));require_topology_theorem(topology_state,jordan_challenge("walk-vertex-range"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));require_real_theorem(topology_state,real_challenge("real-set-membership"));
  Symbol w=unary(boolean.P0,X),s=unary(boolean.P1,X),n=topology_walk_count(w);Theorem nextNatural=topology_walk_natural_next(n);
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5],more[2];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),ops[]={nat,succ};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol graph=(w),apply=require_graph_apply(topology_state),le=require_real_le(topology_state),value=term(apply,graph,Y),sn=unary(succ,n),g=term(boolean.And,term(require_coordinate_walk(topology_state),w,s),set_in(Y,sn));
  Theorem given=logic_assume(g),cw=logic_and_left(given),bound=logic_and_right(given),parts=fol_rewrite(cw,topology_opened(require_coordinate_walk(topology_state),w,s)),valid=logic_and_left(parts),rest=logic_and_right(parts),typed=logic_and_left(rest),range=logic_and_left(logic_and_right(rest));
  Theorem natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
  Theorem natSucc=logic_eq_rewrite(logic_from_truth(g,nextNatural),fol_predicate_congruence(topology_walk_next_as_successor(n,natural),unary(nat,context.Bvar0)));
  Theorem natIndex=topology_walk_set_apply("nat-member",sn,Y,bool_implications_conjoin(natSucc,bound));
  Theorem zeroMember=topology_natural_zero_successor(Y,natIndex);
  Theorem low=topology_implication("coordinate-walk-monotone",X,term(boolean.Pair,boolean.False,Y),bool_implications_conjoin(cw,bool_implications_conjoin(bound,zeroMember)));
  Theorem self=logic_from_truth(g,proof_equation(eq_reflexive(n))),nmember=fol_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  Theorem high=topology_implication("coordinate-walk-monotone",X,term(boolean.Pair,Y,n),bool_implications_conjoin(cw,bool_implications_conjoin(nmember,bound)));
  Theorem start=topology_exact_under(g,topology_opened(require_walk_start(topology_state),w,w)),end=topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,natural),graph,true));
  Theorem transport=topology_guarded_argument(le,logic_eq_symmetry(start),value,false);low=logic_eq_rewrite(topology_matched(low,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  transport=topology_guarded_argument(le,logic_eq_symmetry(end),value,true);high=logic_eq_rewrite(topology_matched(high,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem member=topology_implication("walk-vertex-range",w,Y,bool_implications_conjoin(valid,bound));
  member=topology_subset_member(value,fun_image(graph),s,topology_matched(range,set_subset(fun_image(graph),s)),topology_matched(member,set_in(value,fun_image(graph))));
  member=topology_subset_member(value,s,require_real_set(topology_state),typed,member);
  Theorem real=fol_rewrite(member,real_eq("real-set-membership",value,value));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(real,bool_implications_conjoin(low,high)),topology_interval_member(value,unary(require_walk_start(topology_state),w),unary(require_walk_end(topology_state),w)));
  result=walk_finish("coordinate-walk-vertex-bounds",result);
  for(int i=1;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
static Theorem coordinate_walk_range_bounds(void) {
  require_topology_theorem(topology_state,jordan_challenge("coordinate-walk-vertex-bounds"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5],more[2];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol ops[]={require_natural(topology_state),require_successor(topology_state)};for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol graph=(X),n=topology_walk_count(X),image=fun_image(graph),interval=term(require_real_interval(topology_state),unary(require_walk_start(topology_state),X),unary(require_walk_end(topology_state),X)),g=term(require_coordinate_walk(topology_state),X,Y);
  Theorem cw=logic_assume(g),valid=logic_and_left(fol_rewrite(cw,topology_opened(require_coordinate_walk(topology_state),X,Y))),parts=fol_rewrite(valid,topology_walk_structure(X)),natural=logic_and_left(parts),rest=logic_and_right(parts),function=logic_and_left(rest),domain=logic_and_left(logic_and_right(rest));
  domain=topology_equal_chain(domain,topology_walk_next_as_successor(n,natural));
  Symbol z=set_subset_witness(image,interval),h=term(boolean.And,g,set_in(z,image)),edge;
  Theorem projection=fun_projection_witness(graph,z,true,logic_and_right(logic_assume(h)),&edge),member=logic_and_left(projection);Symbol index=unary(boolean.P0,edge);
  Theorem bound=fun_projection_member(graph,edge,false,member),transport=topology_guarded_argument(sets.In,logic_weaken(h,domain),index,true);
  bound=logic_eq_rewrite(topology_matched(bound,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem inside=topology_implication("coordinate-walk-vertex-bounds",term(boolean.Pair,X,Y),index,bool_implications_conjoin(logic_weaken(h,cw),bound));
  Theorem described=bool_implication_transitive(bool_implications_conjoin(topology_matched(logic_weaken(h,function),fun_function(graph)),member),fun_edge_description(graph,edge));
  Theorem value=fol_object_congruence(described,unary(boolean.P1,context.Bvar0));
  Theorem same=topology_equal_chain(logic_and_right(projection),value);
  same=topology_equal_chain(same,topology_exact_under(h,proof_symm(topology_opened(require_graph_apply(topology_state),graph,index))));
  transport=topology_guarded_argument(sets.In,logic_eq_symmetry(same),interval,false);
  Theorem inInterval=logic_eq_rewrite(topology_matched(inside,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=set_subset_intro(image,interval,logic_curry(inInterval));result=walk_finish("coordinate-walk-range-bounds",result);
  for(int i=1;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}

/* Keep the graph and its construction hidden: only the vertex bounds enter
 * this interval-containment argument, so it also covers non-adjacent vertices. */
static Theorem coordinate_walk_spans(void) {
  require_topology_theorem(topology_state,jordan_challenge("coordinate-walk-vertex-bounds"));
  require_topology_theorem(topology_state,jordan_challenge("interval-between-members"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol w=unary(boolean.P0,X),s=unary(boolean.P1,X),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),domain=unary(require_successor(topology_state),topology_walk_count(w)),apply=require_graph_apply(topology_state),graph=(w);
  Symbol g=term(boolean.And,term(require_coordinate_walk(topology_state),w,s),term(boolean.And,set_in(i,domain),set_in(j,domain)));
  Theorem given=logic_assume(g),cw=logic_and_left(given),bounds=logic_and_right(given);
  Theorem left=topology_implication("coordinate-walk-vertex-bounds",X,i,bool_implications_conjoin(cw,logic_and_left(bounds)));
  Theorem right=topology_implication("coordinate-walk-vertex-bounds",X,j,bool_implications_conjoin(cw,logic_and_right(bounds)));
  Theorem result=topology_implication("interval-between-members",term(boolean.Pair,term(apply,graph,i),term(apply,graph,j)),term(boolean.Pair,unary(require_walk_start(topology_state),w),unary(require_walk_end(topology_state),w)),bool_implications_conjoin(left,right));
  result=walk_finish("coordinate-walk-spans",result);topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
