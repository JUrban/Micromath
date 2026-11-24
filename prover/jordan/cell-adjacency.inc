/* Geometric adjacency is independent of the chosen interior representatives. */
static Theorem adjacent_cell_points_joined(void) {
  const char *deps[]={"horizontal-cell-points-joined","vertical-cell-points-joined","path-joined-symmetric"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[8];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol adjacent=require_grid_cell_adjacent(topology_state),point=require_grid_cell_point(topology_state),joined=require_path_joined(topology_state),same=require_same_grid_edge(topology_state),trace=require_polygon_trace(topology_state),comp=require_plane_complement(topology_state),polygon=require_grid_polygon(topology_state),omit=require_polygon_omits_edge(topology_state),ops[]={adjacent,point,joined,same,trace,comp,polygon,omit};
  fol_prove_unary(point);for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol g=term(adjacent,X,Y),outside=unary(comp,unary(trace,unary(boolean.P1,Y))),desired=term(joined,term(boolean.Pair,unary(point,boolean.P0),unary(point,boolean.P1)),outside);
  Theorem alternatives=logic_rewrite(logic_assume(g),topology_opened(adjacent,X,Y));ThmBody choices=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol cases[]={choices.x,choices.y};Theorem directions[2];
  for(unsigned v=0;v<2;++v){
    Symbol h=term(boolean.And,g,cases[v]),descriptor=fol_witness(cases[v],true);
    Theorem facts=fol_exists_eliminate(logic_and_right(logic_assume(h))),condition=logic_and_left(facts),identification=logic_and_right(facts);
    Theorem crossing=topology_implication(v?"vertical-cell-points-joined":"horizontal-cell-points-joined",descriptor,Y,condition);
    ThmBody match=topology_application(get_thm(identification)->y,same);
    Theorem orders=logic_rewrite(identification,topology_opened(same,match.x,match.y));ThmBody order=topology_application(get_thm(orders)->y,boolean.Or);Symbol ordersList[]={order.x,order.y};Theorem orientations[2];
    for(unsigned r=0;r<2;++r){
      Symbol local=term(boolean.And,h,ordersList[r]);Theorem equations=logic_and_right(logic_assume(local)),eqs[]={logic_and_left(equations),logic_and_right(equations)};
      Theorem labels[2];for(unsigned i=0;i<2;++i)labels[i]=fol_object_congruence(eqs[i],unary(point,context.Bvar0));
      Theorem pair=logic_eq_congruence(boolean.Pair,labels[0],labels[1]);
      Theorem connection=logic_weaken(local,crossing);
      if(r){ThmBody call=topology_application(get_thm(connection)->y,joined);connection=topology_implication("path-joined-symmetric",call.x,outside,connection);}
      Theorem change=topology_guarded_argument(joined,logic_eq_symmetry(pair),outside,false);
      connection=logic_eq_rewrite(topology_matched(connection,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
      orientations[r]=topology_matched(connection,desired);
    }
    directions[v]=logic_or_cases(orders,orientations[0],orientations[1]);
  }
  Theorem result=logic_or_cases(alternatives,directions[0],directions[1]);
  result=walk_finish("adjacent-cell-points-joined",result);for(int i=7;i>=0;--i)fol_fold_end(named+i);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem finite_cell_component_chain(void) {
  require_topology_theorem(topology_state,jordan_challenge("adjacent-cell-points-joined"));
  require_topology_theorem(topology_state,jordan_challenge("finite-path-component-chain"));
  (void)fun_graph_value(topology_state,X,Y,X);
  Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),component=require_path_component(topology_state),graphOp=require_function_graph(topology_state),joined=require_path_joined(topology_state),point=require_grid_cell_point(topology_state),adjacent=require_grid_cell_adjacent(topology_state),comp=require_plane_complement(topology_state),trace=require_polygon_trace(topology_state);
  Symbol ops[]={nat,succ,next,apply,component,joined,point,adjacent,comp,trace};FolFold folds[10],graphFold;
  fol_prove_unary(point);for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  fol_fold_binder_begin(&graphFold,graphOp,2);
  Symbol n=boolean.P0,f=boolean.P1,domain=unary(succ,n),body=unary(point,term(apply,ctx_lift(f),context.Bvar0)),graph=term(graphOp,domain,body),outside=unary(comp,unary(trace,unary(boolean.P1,Y)));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-cell-component-chain")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),natural=logic_and_left(given),edges=logic_and_right(given);
  Symbol chainOp=definition_require(topology_state,&jordan_challenge("finite-path-component-chain")->recipe),sequence=term(boolean.Pair,n,graph);ThmBody rule=topology_application(get_thm(topology_opened(chainOp,sequence,outside))->f,boolean.Impl),premise=topology_application(rule.x,boolean.And);
  Symbol all=premise.y,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),nk=unary(next,k);
  Theorem member=topology_matched(logic_and_right(logic_assume(h)),set_in(k,n)),nn=logic_weaken(h,natural);
  Theorem oldBound,nextBound;topology_finite_index_bounds(n,k,nn,member,&oldBound,&nextBound);
  Theorem step=fol_all_eliminate(logic_weaken(h,edges),k);step=logic_apply(step,topology_matched(member,topology_application(get_thm(step)->y,boolean.Impl).x));
  step=topology_implication("adjacent-cell-points-joined",term(boolean.Pair,term(apply,f,k),term(apply,f,nk)),Y,step);
  Theorem left=topology_finite_label_value(domain,body,k,oldBound),right=topology_finite_label_value(domain,body,nk,topology_matched(nextBound,set_in(nk,domain)));
  Theorem pair=logic_eq_congruence(boolean.Pair,left,right),change=topology_guarded_argument(joined,logic_eq_symmetry(pair),outside,false);
  step=logic_eq_rewrite(topology_matched(step,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(step,at.y)));
  Theorem endpoints=topology_implication("finite-path-component-chain",sequence,outside,topology_matched(bool_implications_conjoin(natural,every),rule.x));
  Theorem zero=topology_natural_zero_successor(n,topology_matched(natural,unary(nat,n))),self=logic_from_truth(g,proof_equation(eq_reflexive(n)));
  Theorem last=logic_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  left=topology_guarded_argument(component,topology_finite_label_value(domain,body,boolean.False,zero),outside,false);
  right=topology_guarded_argument(component,topology_finite_label_value(domain,body,n,last),outside,false);
  Theorem result=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(left),endpoints),right);
  result=walk_finish("finite-cell-component-chain",result);fol_fold_end(&graphFold);for(int i=9;i>=0;--i)fol_fold_end(folds+i);return result;
}
