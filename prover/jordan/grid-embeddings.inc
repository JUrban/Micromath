/* Local coordinate embeddings, independent of the walk construction. */
static Theorem coordinate_grid_edge(bool vertical) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-members"));
  const char *deps[]={"cpx-pair-valid","cpx-set-membership","cpx-pair-real","cpx-pair-imag"};for(unsigned i=0;i<4;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  FolFold opens[4],folds[3],extra[4];grid_scopes(opens,folds);
  Symbol pair=require_complex_pair(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),real=require_real(topology_state),ops[]={pair,re,im,real};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),fixed=unary(boolean.P0,Y),grid=unary(boolean.P1,Y),varyingSet=unary(vertical?boolean.P1:boolean.P0,grid),fixedSet=unary(vertical?boolean.P0:boolean.P1,grid),neighbor=require_grid_neighbor(topology_state),edge=require_grid_edge(topology_state);
  Symbol endpoints=term(boolean.Pair,a,b),g=term(boolean.And,term(neighbor,endpoints,varyingSet),term(boolean.And,unary(real,fixed),set_in(fixed,fixedSet)));
  Theorem given=logic_assume(g),adjacent=logic_and_left(given),rest=logic_and_right(given),fixedReal=logic_and_left(rest),fixedMember=logic_and_right(rest);
  Theorem members=topology_implication("grid-neighbor-members",endpoints,varyingSet,adjacent),types=logic_and_left(members);
  Symbol values[]={a,b},points[2];Theorem complex[2],stationary[2],varying[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=vertical?fixed:values[i],y=vertical?values[i]:fixed;points[i]=term(pair,x,y);
    complex[i]=logic_from_truth(g,topology_chain(complex_truth(topology_state,"cpx-pair-valid",x,y),proof_symm(complex_equation(topology_state,"cpx-set-membership",points[i],points[i]))));
    stationary[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,vertical?"cpx-pair-real":"cpx-pair-imag",x,y)),real_fixed(fixed,fixedReal));
    varying[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,vertical?"cpx-pair-imag":"cpx-pair-real",x,y)),real_fixed(values[i],i?logic_and_right(types):logic_and_left(types)));
  }
  Theorem same=topology_equal_chain(stationary[0],logic_eq_symmetry(stationary[1]));
  Symbol secondCoordinate=unary(vertical?im:re,points[1]);
  Theorem located=logic_eq_rewrite(fixedMember,topology_guarded_argument(sets.In,logic_eq_symmetry(stationary[0]),fixedSet,false));
  Theorem pairEqual=topology_equal_chain(topology_guarded_argument(boolean.Pair,varying[0],secondCoordinate,false),topology_guarded_argument(boolean.Pair,varying[1],a,true));
  Theorem transport=topology_guarded_argument(neighbor,logic_eq_symmetry(pairEqual),varyingSet,false);
  adjacent=logic_eq_rewrite(adjacent,transport);
  Theorem branch=bool_implications_conjoin(same,bool_implications_conjoin(located,adjacent));
  Theorem def=topology_opened(edge,term(boolean.Pair,points[0],points[1]),grid);ThmBody whole=topology_application(get_thm(def)->f,boolean.And),alternatives=topology_application(whole.y,boolean.Or);
  Theorem directions=logic_or_intro(topology_matched(branch,vertical?alternatives.x:alternatives.y),vertical?alternatives.y:alternatives.x,!vertical);
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(bool_implications_conjoin(complex[0],complex[1]),directions),get_thm(def)->f),def);
  result=walk_finish(vertical?"vertical-grid-edge":"horizontal-grid-edge",result);
  for(int i=3;i>=0;--i)fol_fold_end(extra+i);
  grid_end(opens,folds);return result;
}
static Theorem horizontal_grid_edge(void){return coordinate_grid_edge(false);}
static Theorem vertical_grid_edge(void){return coordinate_grid_edge(true);}

static Theorem coordinate_grid_walk_edges(bool vertical) {
  require_topology_theorem(topology_state,jordan_challenge("map-walk-edges"));
  const char *localName=vertical?"vertical-grid-edge":"horizontal-grid-edge";require_topology_theorem(topology_state,jordan_challenge(localName));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],extra[5],more[4];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edgefolds,extra);
  Symbol map=require_map_walk(topology_state),neighbor=require_grid_neighbor(topology_state),edge=require_grid_edge(topology_state),real=require_real(topology_state),ops[]={map,neighbor,edge,real};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);if(!i)fol_fold_binder_begin(more+i,ops[i],2);else fol_fold_begin(more+i,ops[i]);}
  Symbol w=unary(boolean.P0,X),varying=unary(boolean.P1,X),fixed=unary(boolean.P0,Y),stationary=unary(boolean.P1,Y),grid=term(boolean.Pair,vertical?stationary:varying,vertical?varying:stationary);
  Symbol g=term(boolean.And,term(require_coordinate_walk(topology_state),w,varying),term(boolean.And,unary(real,fixed),set_in(fixed,stationary)));
  Theorem given=logic_assume(g),cw=logic_and_left(given),fixedFacts=logic_and_right(given),parts=logic_rewrite(cw,topology_opened(require_coordinate_walk(topology_state),w,varying));
  Theorem valid=logic_and_left(parts),natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(w))),oldEdges=logic_and_right(logic_and_right(logic_and_right(parts)));
  Symbol embedding=vertical?require_vertical_walk(topology_state):require_horizontal_walk(topology_state),edges=require_walk_edges(topology_state),predicate=term(edge,context.Bvar0,ctx_lift(grid));Theorem definition=topology_opened(embedding,w,fixed);ThmBody mapping=topology_application(get_thm(definition)->f,map);
  Theorem law=topology_truth("map-walk-edges",term(boolean.Pair,w,mapping.y),predicate);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(arrow.x,boolean.And),source=topology_application(premise.y,edges);
  Theorem sourceDef=topology_opened(edges,source.x,source.y);Symbol every=get_thm(sourceDef)->f,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  ThmBody old=topology_application(get_thm(oldEdges)->y,edges);Theorem all=logic_rewrite(logic_weaken(h,oldEdges),topology_opened(edges,old.x,old.y));
  Theorem adjacent=logic_apply(fol_all_eliminate(all,k),logic_and_right(logic_assume(h)));
  Symbol apply=require_graph_apply(topology_state),graph=(w),a=term(apply,graph,k),b=term(apply,graph,unary(require_natural_successor(topology_state),k)),pair=term(boolean.Pair,a,b);
  Theorem neighborDef=topology_opened(neighbor,pair,varying);ThmBody choices=topology_application(get_thm(neighborDef)->f,boolean.Or);
  adjacent=logic_rewrite_reverse(logic_or_intro(topology_matched(adjacent,choices.x),choices.y,false),neighborDef);
  Theorem property=topology_implication(localName,pair,term(boolean.Pair,fixed,grid),bool_implications_conjoin(adjacent,logic_weaken(h,fixedFacts)));
  Theorem sourceEdges=logic_rewrite_reverse(fol_all_intro(every,logic_curry(topology_matched(property,at.y))),sourceDef);
  Theorem result=logic_apply(logic_from_truth(g,law),topology_matched(bool_implications_conjoin(natural,sourceEdges),arrow.x));
  result=logic_rewrite_reverse(result,proof_congruence(edges,definition,proof_refl(predicate)));
  result=walk_finish(vertical?"vertical-grid-walk-edges":"horizontal-grid-walk-edges",result);
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edgefolds,extra);return result;
}
static Theorem horizontal_grid_walk_edges(void){return coordinate_grid_walk_edges(false);}
static Theorem vertical_grid_walk_edges(void){return coordinate_grid_walk_edges(true);}

static Theorem coordinate_embedding_endpoints(bool vertical) {
  require_topology_theorem(topology_state,jordan_challenge("map-walk-endpoints"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],more[2];walk_edge_scopes(folds,coordinates,axis,walk,edgefolds);
  Symbol map=require_map_walk(topology_state),nat=require_natural(topology_state);proof_recipes_add_constructor(map);fol_fold_binder_begin(more,map,2);proof_recipes_add_constructor(nat);fol_fold_begin(more+1,nat);
  Symbol op=vertical?require_vertical_walk(topology_state):require_horizontal_walk(topology_state),g=unary(nat,topology_walk_count(X));
  Theorem definition=topology_opened(op,X,Y);ThmBody mapping=topology_application(get_thm(definition)->f,map);
  Theorem law=topology_implication("map-walk-endpoints",X,mapping.y,logic_assume(g));
  Symbol endpoints[]={require_walk_start(topology_state),require_walk_end(topology_state)};Theorem answers[2];
  for(unsigned i=0;i<2;++i){
    answers[i]=topology_equal_chain(topology_exact_under(g,proof_diagonal_congruence(endpoints[i],definition)),i?logic_and_right(law):logic_and_left(law));
    answers[i]=topology_equal_chain(answers[i],topology_exact_under(g,fol_value(unary(endpoints[i],X),mapping.y)));
  }
  Theorem result=walk_finish(vertical?"vertical-walk-endpoints":"horizontal-walk-endpoints",bool_implications_conjoin(answers[0],answers[1]));
  fol_fold_end(more+1);fol_fold_end(more);walk_edge_end(folds,coordinates,axis,walk,edgefolds);return result;
}
static Theorem horizontal_walk_endpoints(void){return coordinate_embedding_endpoints(false);}
static Theorem vertical_walk_endpoints(void){return coordinate_embedding_endpoints(true);}
