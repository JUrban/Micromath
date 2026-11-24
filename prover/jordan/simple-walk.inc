/* Candidate walks retain endpoints, ambient trace, and an arbitrary edge law. */
static Symbol walk_reduction_predicate(Symbol old,Symbol edgePredicate) {
  Symbol b=context.Bvar0,start=require_walk_start(topology_state),end=require_walk_end(topology_state);
  Symbol ends=term(boolean.And,eq_value(unary(start,b),ctx_lift(unary(start,old))),eq_value(unary(end,b),ctx_lift(unary(end,old))));
  Symbol edges=term(require_walk_edges(topology_state),b,ctx_comp(edgePredicate,ctx_keep(context.Tail)));
  return term(boolean.And,term(require_walk_in(topology_state),b,ctx_lift(unary(require_walk_trace(topology_state),old))),term(boolean.And,ends,edges));
}
static Theorem walk_simple_reduction(void) {
  require_topology_theorem(topology_state,jordan_challenge("erase-walk-loop"));require_topology_theorem(topology_state,jordan_challenge("erase-walk-loop-edges"));
  require_set_theory_theorem(topology_state,set_theory_challenge("membership-minimum"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,extra[5];slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol edges=require_walk_edges(topology_state),inside=require_walk_in(topology_state),end=require_walk_end(topology_state),simple=require_vertex_simple_walk(topology_state),minimum=require_membership_minimum(topology_state),ops[]={edges,inside,end,simple,minimum};
  for(unsigned q=0;q<5;++q){proof_recipes_add_constructor(ops[q]);if(q==0)fol_fold_binder_begin(extra+q,ops[q],2);else if(q==4)fol_fold_binder_begin(extra+q,ops[q],1);else fol_fold_begin(extra+q,ops[q]);}
  Symbol valid=require_rectilinear_walk(topology_state),trace=require_walk_trace(topology_state),start=require_walk_start(topology_state),g=term(boolean.And,unary(valid,X),term(edges,X,Y)),candidate=walk_reduction_predicate(X,Y),b=context.Bvar0;
  Theorem given=logic_assume(g),oldValid=logic_and_left(given),oldEdges=logic_and_right(given);
  Theorem inDef=topology_opened(inside,X,unary(trace,X)),self=logic_from_truth(g,set_subset_reflexive(unary(trace,X))),in=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(oldValid,self),get_thm(inDef)->f),inDef);
  Theorem sameStart=logic_from_truth(g,proof_equation(eq_reflexive(unary(start,X)))),sameEnd=logic_from_truth(g,proof_equation(eq_reflexive(unary(end,X))));
  Theorem initial=bool_implications_conjoin(in,bool_implications_conjoin(bool_implications_conjoin(sameStart,sameEnd),oldEdges));
  /* Minimize the edge count among witnesses, not a set of all walks. */
  Symbol predicate=quant_exists_and(ctx_comp(candidate,ctx_keep(context.Tail)),eq_value(topology_walk_count(b),ctx_lift(b))),n=topology_walk_count(X),atn=get_thm(fol_evaluate(n,predicate))->f;
  Theorem witness=fol_exists_intro(atn,X,bool_implications_conjoin(initial,logic_from_truth(g,proof_equation(eq_reflexive(n)))));
  Theorem existence=fol_exists_intro(quant_exists(predicate),n,witness),parts=topology_walk_set_apply("membership-minimum",predicate,predicate,existence);
  Symbol length=unary(minimum,predicate);Theorem selected=logic_rewrite(logic_and_left(parts),topology_chain(ite_round_definition(ctx_let(length,predicate)),fol_evaluate(length,predicate)));
  Symbol w=fol_witness(get_thm(selected)->y,true);selected=fol_exists_eliminate(selected);Theorem chosen=logic_and_left(selected),count=logic_and_right(selected);
  Symbol atw=get_thm(fol_evaluate(w,candidate))->f;chosen=topology_matched(chosen,atw);
  Theorem win=logic_and_left(chosen),wrest=logic_and_right(chosen),ends=logic_and_left(wrest),wedges=logic_and_right(wrest),wvalid=logic_and_left(logic_rewrite(topology_matched(win,term(inside,w,unary(trace,X))),topology_opened(inside,w,unary(trace,X))));
  Theorem detail=fol_rewrite(topology_matched(wvalid,unary(valid,w)),topology_walk_structure(w)),natural=logic_and_left(detail);
  /* No ordered pair of equal vertices can survive minimality. */
  Theorem simpleDef=topology_opened(simple,w,w);Symbol every=topology_application(get_thm(simpleDef)->f,boolean.And).y,pair=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(pair,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),equality=topology_application(at.y,boolean.Not).x,local=term(boolean.And,h,equality);
  Theorem bounds=logic_and_right(logic_assume(h)),jbound=logic_weaken(local,logic_and_left(bounds)),ibound=logic_weaken(local,logic_and_right(bounds)),same=logic_and_right(logic_assume(local));
  Theorem assumptions=bool_implications_conjoin(logic_weaken(local,wvalid),bool_implications_conjoin(jbound,bool_implications_conjoin(ibound,same)));
  Theorem deleted=topology_implication("erase-walk-loop",w,pair,assumptions);Symbol reduced=term(require_erase_walk_loop(topology_state),w,pair),rn=topology_walk_count(reduced);
  Theorem smallIn=logic_and_left(deleted),tail=logic_and_right(deleted),first=logic_and_left(tail);tail=logic_and_right(tail);Theorem last=logic_and_left(tail),shorter=logic_and_right(tail);
  Theorem smallParts=logic_rewrite(topology_matched(smallIn,term(inside,reduced,unary(trace,w))),topology_opened(inside,reduced,unary(trace,w))),oldParts=logic_rewrite(topology_matched(logic_weaken(local,win),term(inside,w,unary(trace,X))),topology_opened(inside,w,unary(trace,X)));
  Theorem law=set_subset_transitive(unary(trace,reduced),unary(trace,w),unary(trace,X)),contained=bool_implication_transitive(topology_matched(bool_implications_conjoin(logic_and_right(smallParts),logic_and_right(oldParts)),get_thm(law)->x),law),smallDef=topology_opened(inside,reduced,unary(trace,X));
  Theorem newIn=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(smallParts),contained),get_thm(smallDef)->f),smallDef);
  first=topology_equal_chain(first,logic_weaken(local,logic_and_left(ends)));last=topology_equal_chain(last,logic_weaken(local,logic_and_right(ends)));
  Theorem edgeAssumptions=bool_implications_conjoin(logic_weaken(local,natural),bool_implications_conjoin(jbound,bool_implications_conjoin(ibound,bool_implications_conjoin(same,logic_weaken(local,wedges)))));
  Theorem newEdges=topology_implication("erase-walk-loop-edges",term(boolean.Pair,w,pair),Y,edgeAssumptions);
  Theorem newCandidate=bool_implications_conjoin(newIn,bool_implications_conjoin(bool_implications_conjoin(first,last),newEdges));
  Symbol atrn=get_thm(fol_evaluate(rn,predicate))->f;Theorem existsShorter=fol_exists_intro(atrn,reduced,bool_implications_conjoin(newCandidate,logic_from_truth(local,proof_equation(eq_reflexive(rn)))));
  Theorem transport=topology_guarded_argument(sets.In,logic_weaken(local,count),rn,true);shorter=logic_eq_rewrite(topology_matched(shorter,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem noShorter=logic_apply(fol_all_eliminate(logic_weaken(local,logic_and_right(parts)),rn),shorter);
  noShorter=topology_matched(noShorter,unary(boolean.Not,atrn));
  Theorem contradiction=logic_contradiction(existsShorter,noShorter,boolean.False),denied=topology_negate_after_contradiction(contradiction);
  Theorem all=fol_all_intro(every,logic_curry(topology_matched(denied,at.y))),simpleFact=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(wvalid,all),get_thm(simpleDef)->f),simpleDef);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("walk-simple-reduction")->recipe),goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(goal,w,bool_implications_conjoin(win,bool_implications_conjoin(ends,bool_implications_conjoin(wedges,simpleFact))));result=walk_finish("walk-simple-reduction",result);
  for(int q=4;q>=0;--q)fol_fold_end(extra+q);
  slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}

/* Refine first, then delete loops without losing the selected grid. */
static Theorem walk_simple_grid_refinement(void) {
  require_topology_theorem(topology_state,jordan_challenge("walk-grid-refinement"));require_topology_theorem(topology_state,jordan_challenge("walk-simple-reduction"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,extra[7];slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol edges=require_walk_edges(topology_state),inside=require_walk_in(topology_state),end=require_walk_end(topology_state),simple=require_vertex_simple_walk(topology_state),gridOp=require_coordinate_grid(topology_state),edge=require_grid_edge(topology_state),range=require_function_image(topology_state),ops[]={edges,inside,end,simple,gridOp,edge,range};
  for(unsigned q=0;q<7;++q){proof_recipes_add_constructor(ops[q]);if(!q)fol_fold_binder_begin(extra+q,ops[q],2);else fol_fold_begin(extra+q,ops[q]);}
  Symbol valid=require_rectilinear_walk(topology_state),trace=require_walk_trace(topology_state),g=unary(valid,X),grid=unary(gridOp,unary(range,(X))),predicate=term(edge,context.Bvar0,ctx_lift(grid));
  Theorem refined=topology_implication("walk-grid-refinement",X,X,logic_assume(g));Symbol w=fol_witness(get_thm(refined)->y,true);refined=fol_exists_eliminate(refined);
  Theorem win=logic_and_left(refined),rest=logic_and_right(refined),ends=logic_and_left(rest),wedges=logic_and_right(rest),winDef=topology_opened(inside,w,unary(trace,X)),wparts=logic_rewrite(topology_matched(win,term(inside,w,unary(trace,X))),winDef),wvalid=logic_and_left(wparts);
  Theorem reduced=topology_implication("walk-simple-reduction",w,predicate,bool_implications_conjoin(wvalid,wedges));Symbol r=fol_witness(get_thm(reduced)->y,true);reduced=fol_exists_eliminate(reduced);
  Theorem rin=logic_and_left(reduced),rtail=logic_and_right(reduced),rends=logic_and_left(rtail);rtail=logic_and_right(rtail);Theorem redges=logic_and_left(rtail),rsimple=logic_and_right(rtail);
  Theorem rparts=logic_rewrite(topology_matched(rin,term(inside,r,unary(trace,w))),topology_opened(inside,r,unary(trace,w))),law=set_subset_transitive(unary(trace,r),unary(trace,w),unary(trace,X)),sub=bool_implication_transitive(topology_matched(bool_implications_conjoin(logic_and_right(rparts),logic_and_right(wparts)),get_thm(law)->x),law),def=topology_opened(inside,r,unary(trace,X));
  Theorem contained=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(rparts),sub),get_thm(def)->f),def),first=topology_equal_chain(logic_and_left(rends),logic_and_left(ends)),last=topology_equal_chain(logic_and_right(rends),logic_and_right(ends));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("walk-simple-grid-refinement")->recipe),goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(goal,r,bool_implications_conjoin(contained,bool_implications_conjoin(bool_implications_conjoin(first,last),bool_implications_conjoin(redges,rsimple))));result=walk_finish("walk-simple-grid-refinement",result);
  for(int q=6;q>=0;--q)fol_fold_end(extra+q);
  slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}

static Theorem walk_family_simple_grid_refinement(void) {
  require_topology_theorem(topology_state,jordan_challenge("walk-family-grid-refinement"));require_topology_theorem(topology_state,jordan_challenge("walk-simple-reduction"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],slice,extra[8];slice_walk_scopes(folds,coordinates,axis,walk,more,&slice);
  Symbol edges=require_walk_edges(topology_state),inside=require_walk_in(topology_state),end=require_walk_end(topology_state),simple=require_vertex_simple_walk(topology_state),gridOp=require_coordinate_grid(topology_state),edge=require_grid_edge(topology_state),range=require_function_image(topology_state),familyOp=require_walk_family_vertices(topology_state),ops[]={edges,inside,end,simple,gridOp,edge,range,familyOp};
  for(unsigned q=0;q<8;++q){proof_recipes_add_constructor(ops[q]);if(!q)fol_fold_binder_begin(extra+q,ops[q],2);else fol_fold_begin(extra+q,ops[q]);}
  Symbol trace=require_walk_trace(topology_state),challenge=definition_require(topology_state,&jordan_challenge("walk-family-simple-grid-refinement")->recipe);
  ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol guard=goal.x,every=goal.y,old=fol_witness(every,false);
  ThmBody instance=topology_application(get_thm(fol_evaluate(old,fol_body(every,false)))->f,boolean.Impl);
  Symbol g=term(boolean.And,guard,instance.x),grid=unary(gridOp,unary(familyOp,X)),predicate=term(edge,context.Bvar0,ctx_lift(grid));
  Theorem all=topology_implication("walk-family-grid-refinement",X,X,logic_assume(guard));
  Theorem refined=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,all),old),logic_and_right(logic_assume(g)),NULL);Symbol w=fol_witness(get_thm(refined)->y,true);refined=fol_exists_eliminate(refined);
  Theorem win=logic_and_left(refined),rest=logic_and_right(refined),ends=logic_and_left(rest),wedges=logic_and_right(rest),winDef=topology_opened(inside,w,unary(trace,old)),wparts=logic_rewrite(topology_matched(win,term(inside,w,unary(trace,old))),winDef),wvalid=logic_and_left(wparts);
  Theorem reduced=topology_implication("walk-simple-reduction",w,predicate,bool_implications_conjoin(wvalid,wedges));Symbol r=fol_witness(get_thm(reduced)->y,true);reduced=fol_exists_eliminate(reduced);
  Theorem rin=logic_and_left(reduced),rtail=logic_and_right(reduced),rends=logic_and_left(rtail);rtail=logic_and_right(rtail);Theorem redges=logic_and_left(rtail),rsimple=logic_and_right(rtail);
  Theorem rparts=logic_rewrite(topology_matched(rin,term(inside,r,unary(trace,w))),topology_opened(inside,r,unary(trace,w))),law=set_subset_transitive(unary(trace,r),unary(trace,w),unary(trace,old)),sub=bool_implication_transitive(topology_matched(bool_implications_conjoin(logic_and_right(rparts),logic_and_right(wparts)),get_thm(law)->x),law),def=topology_opened(inside,r,unary(trace,old));
  Theorem contained=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(rparts),sub),get_thm(def)->f),def),first=topology_equal_chain(logic_and_left(rends),logic_and_left(ends)),last=topology_equal_chain(logic_and_right(rends),logic_and_right(ends));
  Theorem result=fol_exists_intro(instance.y,r,bool_implications_conjoin(contained,bool_implications_conjoin(bool_implications_conjoin(first,last),bool_implications_conjoin(redges,rsimple))));
  result=fol_all_intro(every,logic_curry(result));result=walk_finish("walk-family-simple-grid-refinement",result);
  for(int q=7;q>=0;--q)fol_fold_end(extra+q);
  slice_walk_end_scopes(folds,coordinates,axis,walk,more,&slice);return result;
}

/* Unlike concat-walk-simple, no disjointness of the source walks is needed.
 * Concatenate once and reuse the generic minimum-length loop deletion law. */
static Theorem walk_simple_splice(void) {
  const char *deps[]={"concat-walk-valid","concat-walk-edges","concat-walk-start","concat-walk-end","concat-walk-trace","walk-simple-reduction"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[4];
  concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol edges=require_walk_edges(topology_state),inside=require_walk_in(topology_state),end=require_walk_end(topology_state),simple=require_vertex_simple_walk(topology_state);
  FolOperator operators[]={{edges,2,2},{inside,0,2},{end,0,1},{simple,0,1}};
  fol_operators_begin(extra,4,operators);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),w=term(require_concat_walk(topology_state),a,b);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("walk-simple-splice")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g=law.x;
  Theorem given=logic_assume(g),valids=logic_and_left(given),rest=logic_and_right(given),join=logic_and_left(rest),edgeFacts=logic_and_right(rest);
  Theorem assumptions=bool_implications_conjoin(valids,join);
  Theorem wvalid=topology_implication("concat-walk-valid",a,b,assumptions);
  Theorem naturals[2];Symbol source[]={a,b};
  Theorem typed[]={logic_and_left(valids),logic_and_right(valids)};
  for(unsigned i=0;i<2;++i)naturals[i]=logic_and_left(fol_rewrite(typed[i],topology_walk_structure(source[i])));
  Theorem wedges=topology_implication("concat-walk-edges",X,Y,bool_implications_conjoin(bool_implications_conjoin(naturals[0],naturals[1]),bool_implications_conjoin(join,edgeFacts)));
  Theorem reduced=topology_implication("walk-simple-reduction",w,Y,bool_implications_conjoin(wvalid,wedges));
  Symbol r=fol_witness(get_thm(reduced)->y,true);reduced=fol_exists_eliminate(reduced);
  Theorem rin=logic_and_left(reduced),tail=logic_and_right(reduced),ends=logic_and_left(tail),properties=logic_and_right(tail);
  Theorem traceEq=topology_implication("concat-walk-trace",a,b,assumptions);
  rin=fol_eq_rewrite_bounded(rin,topology_guarded_argument(inside,traceEq,r,true),NULL);
  Theorem first=topology_equal_chain(logic_and_left(ends),topology_implication("concat-walk-start",a,b,join));
  Theorem last=topology_equal_chain(logic_and_right(ends),logic_from_truth(g,topology_truth("concat-walk-end",a,b)));
  Theorem result=fol_exists_intro(law.y,r,bool_implications_conjoin(rin,bool_implications_conjoin(bool_implications_conjoin(first,last),properties)));
  result=walk_finish("walk-simple-splice",result);
  fol_operators_end(extra,4);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);
  return result;
}
