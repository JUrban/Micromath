/* A bounded induction witness has grid edges, but no prescribed length. */
static Symbol grid_refinement_at(Symbol index,Symbol w,Symbol grid) {
  Symbol start=require_walk_start(topology_state),end=require_walk_end(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),apply=require_graph_apply(topology_state),trace=unary(require_walk_trace(topology_state),w);
  Symbol first=unary(start,w),last=term(apply,w,index),b=context.Bvar0;
  Symbol ends=term(boolean.And,eq_value(unary(start,b),ctx_lift(first)),eq_value(unary(end,b),ctx_lift(last)));
  Symbol predicate=term(edge,b,ctx_lift(ctx_lift(grid)));
  Symbol exists=quant_exists_and(term(require_walk_in(topology_state),b,ctx_lift(trace)),term(boolean.And,ends,term(edges,b,predicate)));
  return term(boolean.Impl,set_in(index,unary(require_successor(topology_state),topology_walk_count(w))),exists);
}
static Theorem finite_walk_grid_refinement(void) {
  const char *deps[]={"finite-axis-grid-refinement","concat-walk-in","concat-walk-edges","concat-walk-start","concat-walk-end","zero-walk-valid","zero-walk-endpoints","zero-walk-trace","zero-walk-edges","walk-start-in-trace","walk-edge-in-trace","walk-subset"};
  for(unsigned i=0;i<12;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setsDeps[]={"nat-weak-induction","successor-membership","nat-member","ordinal-successor-comparison"};for(unsigned i=0;i<4;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setsDeps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[6];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol edges=require_walk_edges(topology_state),inside=require_walk_in(topology_state),vertex=require_grid_vertex(topology_state),edge=require_grid_edge(topology_state),toC=require_to_cpx(topology_state),ops[]={edges,inside,vertex,edge,toC,require_walk_end(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);if(!i)fol_fold_binder_begin(extra+i,ops[i],2);else fol_fold_begin(extra+i,ops[i]);}
  Symbol n=topology_walk_count(X),graph=(X),start=require_walk_start(topology_state),end=require_walk_end(topology_state),apply=require_graph_apply(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),nat=require_natural(topology_state),valid=require_rectilinear_walk(topology_state),trace=unary(require_walk_trace(topology_state),X),first=unary(start,X),zero=boolean.False;
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-walk-grid-refinement")->recipe);ThmBody challengeArrow=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol outer=challengeArrow.x;
  Theorem given=logic_assume(outer),finite=logic_and_left(given),rest=logic_and_right(given),realSets=logic_and_left(rest),walkParts=logic_and_right(rest),oldValid=logic_and_left(walkParts),vertices=logic_and_right(walkParts);
  Theorem details=fol_rewrite(topology_matched(oldValid,unary(valid,X)),topology_walk_structure(X)),natn=topology_matched(logic_and_left(details),unary(nat,n)),aligned=logic_and_right(logic_and_right(logic_and_right(logic_and_right(details))));
  Symbol predicate=grid_refinement_at(context.Bvar0,ctx_lift(X),ctx_lift(Y));Theorem law=topology_walk_set_truth("nat-weak-induction",predicate,predicate);ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And);
  Symbol base=grid_refinement_at(zero,X,Y);ThmBody baseShape=topology_application(base,boolean.Impl);Symbol g=term(boolean.And,outer,baseShape.x),w=unary(require_zero_walk(topology_state),first);
  Theorem bound=logic_eq_rewrite(logic_and_right(logic_assume(g)),topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,logic_weaken(g,natn))),zero,true));
  Theorem vertexLaw=fol_all_eliminate(logic_weaken(g,vertices),zero),point=logic_apply(vertexLaw,topology_matched(bound,topology_application(get_thm(vertexLaw)->y,boolean.Impl).x));
  ThmBody pv=topology_application(get_thm(point)->y,vertex),av=topology_application(pv.x,apply);
  Theorem valueShape=proof_congruence(apply,fol_equal(av.x,graph),fol_equal(av.y,zero));
  point=logic_rewrite(point,proof_congruence(vertex,valueShape,fol_equal(pv.y,Y)));
  Theorem startDef=topology_opened(start,X,X);point=logic_rewrite_reverse(point,proof_congruence(vertex,startDef,proof_refl(Y)));
  Theorem typed=logic_and_left(logic_rewrite(point,topology_opened(vertex,first,Y))),fixed=complex_fixed(first,typed);
  Theorem traceEq=logic_from_truth(g,topology_truth("zero-walk-trace",first,first));traceEq=topology_equal_chain(traceEq,fol_object_congruence(fixed,set_singleton(context.Bvar0)));
  Symbol z=set_subset_witness(set_singleton(first),trace),h=term(boolean.And,g,set_in(z,set_singleton(first)));
  Theorem equal=logic_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,first));
  Theorem member=logic_eq_rewrite(logic_from_truth(h,topology_truth("walk-start-in-trace",X,X)),topology_guarded_argument(sets.In,logic_eq_symmetry(equal),trace,false));
  Theorem included=set_subset_intro(set_singleton(first),trace,logic_curry(member));included=logic_eq_rewrite(included,topology_guarded_argument(sets.Subset,logic_eq_symmetry(traceEq),trace,false));
  Theorem inDef=topology_opened(inside,w,trace),in=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_from_truth(g,topology_truth("zero-walk-valid",first,first)),included),get_thm(inDef)->f),inDef);
  Theorem ends=logic_from_truth(g,topology_truth("zero-walk-endpoints",first,first)),begin=topology_equal_chain(logic_and_left(ends),fixed),last=topology_equal_chain(topology_equal_chain(logic_and_right(ends),fixed),topology_exact_under(g,startDef));
  Symbol gridPredicate=term(edge,context.Bvar0,ctx_lift(Y));Theorem allEdges=logic_from_truth(g,topology_truth("zero-walk-edges",first,gridPredicate));
  Symbol baseExpected=get_thm(fol_evaluate(w,fol_body(baseShape.y,true)))->f;
  ThmBody baseRest=topology_application(topology_application(baseExpected,boolean.And).y,boolean.And),baseEnds=topology_application(baseRest.x,boolean.And),baseLast=topology_application(baseEnds.y,equality_axioms.Eq),baseValue=topology_application(baseLast.y,apply);
  Theorem baseValueShape=proof_congruence(apply,fol_equal(baseValue.x,graph),fol_equal(baseValue.y,zero));
  last=topology_equal_chain(last,topology_exact_under(g,proof_symm(baseValueShape)));
  in=topology_matched(in,topology_application(baseExpected,boolean.And).x);
  begin=topology_matched(begin,baseEnds.x);last=topology_matched(last,baseEnds.y);allEdges=topology_matched(allEdges,baseRest.y);
  Theorem baseProof=logic_curry(fol_exists_intro(baseShape.y,w,bool_implications_conjoin(in,bool_implications_conjoin(bool_implications_conjoin(begin,last),allEdges))));
  Theorem evaluate=topology_chain(ite_round_definition(ctx_let(zero,predicate)),fol_evaluate(zero,predicate));baseProof=logic_rewrite_reverse(topology_matched(baseProof,get_thm(evaluate)->f),evaluate);
  Symbol stepAll=premise.y,j=fol_witness(stepAll,false),sj=unary(succ,j),sn=unary(succ,n),jn=unary(next,j);ThmBody step=topology_application(get_thm(fol_evaluate(j,fol_body(stepAll,false)))->f,boolean.Impl),stepBody=topology_application(step.y,boolean.Impl),newShape=topology_application(stepBody.y,boolean.Impl);
  h=term(boolean.And,outer,step.x);Symbol ihguard=term(boolean.And,h,stepBody.x);g=term(boolean.And,ihguard,newShape.x);
  Theorem natj=topology_matched(logic_extract(g,step.x),unary(nat,j)),ordj=logic_and_left(logic_rewrite(natj,topology_opened(nat,j,j))),ordn=logic_and_left(logic_rewrite(logic_weaken(g,natn),topology_opened(nat,n,n)));
  Theorem comparison=topology_walk_set_apply("ordinal-successor-comparison",j,n,bool_implications_conjoin(ordj,ordn));
  Theorem jm=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(g)),set_in(sj,sn)),comparison);
  Theorem oldBound=logic_rewrite_reverse(logic_or_intro(jm,eq_value(j,n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",n,j)));
  Theorem oldExists=fol_apply_bounded(logic_weaken(g,logic_and_right(logic_assume(ihguard))),oldBound,NULL);Symbol previous=fol_witness(get_thm(oldExists)->y,true);Theorem previousFacts=fol_exists_eliminate(oldExists);
  Theorem number=logic_weaken(g,natn),bounds[]={topology_walk_successor_member(n,j,number,logic_or_intro(jm,eq_value(j,n),false)),topology_walk_next_member(n,j,number,jm)},gridPoints[2];Symbol indices[]={j,jn};
  for(unsigned i=0;i<2;++i){Theorem at=fol_all_eliminate(logic_weaken(g,vertices),indices[i]);gridPoints[i]=logic_apply(at,topology_matched(bounds[i],topology_application(get_thm(at)->y,boolean.Impl).x));}
  Theorem edgeLaw=fol_all_eliminate(logic_weaken(g,aligned),j);
  Symbol edgeBound=topology_application(get_thm(edgeLaw)->y,boolean.Impl).x;
  Theorem alignment=logic_apply(edgeLaw,topology_matched(jm,edgeBound));
  Symbol p=term(apply,graph,j),q=term(apply,graph,jn),pair=term(boolean.Pair,p,q),edgeTrace=term(require_axis_trace(topology_state),p,q);
  Theorem assumptions=bool_implications_conjoin(logic_weaken(g,finite),bool_implications_conjoin(logic_weaken(g,realSets),bool_implications_conjoin(bool_implications_conjoin(gridPoints[0],gridPoints[1]),alignment)));
  Theorem refinement=topology_implication("finite-axis-grid-refinement",pair,Y,assumptions);Symbol piece=fol_witness(get_thm(refinement)->y,true);Theorem pieceFacts=fol_exists_eliminate(refinement);
  Theorem pieceIn=logic_and_left(pieceFacts),pieceRest=logic_and_right(pieceFacts),pieceEnds=logic_and_left(pieceRest),pieceEdges=logic_and_right(pieceRest),prevIn=logic_and_left(previousFacts),prevRest=logic_and_right(previousFacts),prevEnds=logic_and_left(prevRest),prevEdges=logic_and_right(prevRest);
  Theorem normalizedBound=logic_eq_rewrite(jm,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,number)),j,true));
  Theorem edgeIncluded=topology_implication("walk-edge-in-trace",X,j,normalizedBound);
  pieceIn=topology_implication("walk-subset",piece,term(boolean.Pair,edgeTrace,trace),bool_implications_conjoin(pieceIn,edgeIncluded));
  Theorem join=topology_equal_chain(topology_matched(logic_and_right(prevEnds),eq_value(unary(end,previous),p)),logic_eq_symmetry(topology_matched(logic_and_left(pieceEnds),eq_value(unary(start,piece),p))));
  Symbol joined=term(require_concat_walk(topology_state),previous,piece),joinedPair=term(boolean.Pair,previous,piece);
  in=topology_implication("concat-walk-in",joinedPair,trace,bool_implications_conjoin(bool_implications_conjoin(prevIn,pieceIn),join));
  Theorem sourceInside[]={prevIn,pieceIn},lengthNatural[2];Symbol sourceWalks[]={previous,piece};
  for(unsigned i=0;i<2;++i){Theorem detail=logic_and_left(logic_rewrite(topology_matched(sourceInside[i],term(inside,sourceWalks[i],trace)),topology_opened(inside,sourceWalks[i],trace)));detail=fol_rewrite(detail,topology_walk_structure(sourceWalks[i]));lengthNatural[i]=logic_and_left(detail);}
  assumptions=bool_implications_conjoin(bool_implications_conjoin(lengthNatural[0],lengthNatural[1]),bool_implications_conjoin(join,bool_implications_conjoin(prevEdges,pieceEdges)));
  allEdges=topology_implication("concat-walk-edges",joinedPair,gridPredicate,assumptions);
  begin=topology_equal_chain(topology_implication("concat-walk-start",previous,piece,join),logic_and_left(prevEnds));
  last=topology_equal_chain(logic_from_truth(g,topology_truth("concat-walk-end",previous,piece)),logic_and_right(pieceEnds));
  last=topology_equal_chain(last,topology_guarded_argument(apply,topology_walk_next_as_successor(j,natj),graph,true));
  Theorem atNext=fol_exists_intro(newShape.y,joined,bool_implications_conjoin(in,bool_implications_conjoin(bool_implications_conjoin(begin,last),allEdges)));
  Theorem steps=fol_all_intro(stepAll,logic_curry(logic_curry(logic_curry(atNext))));
  Theorem induction=logic_apply(logic_from_truth(outer,law),topology_matched(bool_implications_conjoin(baseProof,steps),statement.x));
  Theorem atLast=logic_apply(fol_all_eliminate(induction,n),natn),self=logic_from_truth(outer,proof_equation(eq_reflexive(n)));
  Theorem lastBound=logic_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));atLast=fol_apply_bounded(atLast,lastBound,NULL);
  Symbol final=fol_witness(get_thm(atLast)->y,true);Theorem finalFacts=fol_exists_eliminate(atLast),finalRest=logic_and_right(finalFacts),finalEnds=logic_and_left(finalRest);
  Theorem endEq=topology_equal_chain(topology_exact_under(outer,topology_opened(end,X,X)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,natn),graph,true));
  last=topology_equal_chain(logic_and_right(finalEnds),logic_eq_symmetry(endEq));
  Theorem facts=bool_implications_conjoin(logic_and_left(finalFacts),bool_implications_conjoin(bool_implications_conjoin(logic_and_left(finalEnds),last),logic_and_right(finalRest)));
  Theorem answer=fol_exists_intro(challengeArrow.y,final,facts);answer=walk_finish("finite-walk-grid-refinement",answer);
  for(int i=5;i>=0;--i)fol_fold_end(extra+i);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return answer;
}
