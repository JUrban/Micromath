/* The combinatorial interface distinguishes edges up to endpoint reversal. */
static void edge_interior_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold grid[5],FolFold named[2]) {
  grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol ops[]={require_grid_edge_interior(topology_state),require_same_grid_edge(topology_state)};fol_prove_unary(ops[0]);
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
}
static void edge_interior_end(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold grid[5],FolFold named[2]) {
  fol_fold_end(named+1);fol_fold_end(named);grid_geometry_end(folds,coordinates,axis,grid);
}
static Theorem edge_interior_member_schema(Symbol edge,Symbol point,Symbol unused) {
  (void)unused;Theorem def=topology_opened(require_grid_edge_interior(topology_state),edge,edge);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(point),def),set_select_membership(point,sel.x,sel.y));
  return topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(point,sel.x)),fol_evaluate(point,sel.y)));
}
static Theorem edge_interior_member(Symbol edge,Symbol point) {
  static const ProofRecipe r={.library=true,.name="topology edge interior membership.v2",.arity=2,.equation=true,.derive=edge_interior_member_schema};
  return proof_recipe_apply(&r,edge,point,Y);
}
static Theorem edge_interior_membership(void) {
  FolFold folds[12],coordinates[8],axis[3],grid[5],named[2];edge_interior_scopes(folds,coordinates,axis,grid,named);
  Theorem result=eq_introduce(edge_interior_member(X,Y));edge_interior_end(folds,coordinates,axis,grid,named);return result;
}
static Theorem grid_edge_interior_vertex(void) {
  require_topology_theorem(topology_state,jordan_challenge("edge-interior-membership"));require_topology_theorem(topology_state,jordan_challenge("grid-edge-vertex-endpoint"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],named[2];edge_interior_scopes(folds,coordinates,axis,grid,named);
  Symbol e=boolean.P0,p=boolean.P1,g=term(boolean.And,term(require_grid_edge(topology_state),e,Y),term(require_grid_vertex(topology_state),p,Y)),member=set_in(p,unary(require_grid_edge_interior(topology_state),e)),h=term(boolean.And,g,member);
  Theorem given=logic_and_left(logic_assume(h)),parts=logic_rewrite(logic_and_right(logic_assume(h)),edge_interior_member(e,p));
  Theorem endpoint=topology_implication("grid-edge-vertex-endpoint",X,Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_right(given),logic_and_left(parts))));
  endpoint=logic_rewrite_reverse(endpoint,set_upair_membership(p,unary(boolean.P0,e),unary(boolean.P1,e)));
  Theorem result=topology_negate_after_contradiction(logic_contradiction(endpoint,logic_and_right(parts),boolean.False));
  edge_interior_end(folds,coordinates,axis,grid,named);return result;
}
static Theorem grid_edge_interior_disjoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("edge-interior-membership"));require_topology_theorem(topology_state,jordan_challenge("grid-edges-distinct-intersection"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],named[2];edge_interior_scopes(folds,coordinates,axis,grid,named);
  Symbol a=boolean.P0,b=boolean.P1,same=require_same_grid_edge(topology_state),edge=require_grid_edge(topology_state),left=term(require_axis_trace(topology_state),unary(boolean.P0,a),unary(boolean.P1,a)),right=unary(require_grid_edge_interior(topology_state),b),trace=term(require_axis_trace(topology_state),unary(boolean.P0,b),unary(boolean.P1,b)),ends=term(sets.Upair,unary(boolean.P0,b),unary(boolean.P1,b));
  Symbol g=term(boolean.And,term(boolean.And,term(edge,a,Y),term(edge,b,Y)),unary(boolean.Not,term(same,a,b)));
  Theorem given=logic_assume(g),notSame=logic_rewrite(logic_and_right(given),proof_diagonal_congruence(boolean.Not,topology_opened(same,a,b)));ThmBody alternatives=topology_application(get_thm(topology_opened(same,a,b))->f,boolean.Or);Symbol atoms[]={alternatives.x,alternatives.y};
  notSame=logic_rewrite(notSame,boolean_equation(get_thm(notSame)->y,term(boolean.And,unary(boolean.Not,atoms[0]),unary(boolean.Not,atoms[1])),2,atoms));
  Theorem intersection=topology_implication("grid-edges-distinct-intersection",X,Y,bool_implications_conjoin(logic_and_left(given),notSame));
  Theorem def=set_disjoint_definition(left,right);Symbol every=get_thm(def)->f,p=fol_witness(every,false),h=term(boolean.And,g,set_in(p,left)),k=term(boolean.And,h,set_in(p,right));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(k)),edge_interior_member(b,p));
  Theorem both=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(k,set_in(p,left)),logic_and_left(parts)),set_intersection_membership(p,left,trace));
  Theorem endpoint=topology_subset_member(p,set_intersect2(left,trace),ends,topology_matched(logic_weaken(k,intersection),set_subset(set_intersect2(left,trace),ends)),both);
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(endpoint,logic_and_right(parts),boolean.False));
  Theorem result=logic_rewrite_reverse(fol_all_intro(every,logic_curry(absent)),def);
  edge_interior_end(folds,coordinates,axis,grid,named);return result;
}

static Theorem grid_polygon_omitted_edge(void) {
  const char *deps[]={"grid-edge-interior-vertex","grid-edge-interior-disjoint","disjoint-complement-subset","walk-trace-containment","grid-edge-vertices","axis-trace-complex"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[5];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol interior=require_grid_edge_interior(topology_state),same=require_same_grid_edge(topology_state),omit=require_polygon_omits_edge(topology_state),comp=require_plane_complement(topology_state),vertex=require_grid_vertex(topology_state),ops[]={interior,same,omit,comp,vertex};
  fol_prove_unary(interior);fol_prove_unary(comp);
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol e=unary(boolean.P0,Y),mesh=unary(boolean.P1,Y),polygon=require_grid_polygon(topology_state),edge=require_grid_edge(topology_state),g=term(boolean.And,term(polygon,X,mesh),term(boolean.And,term(edge,e,mesh),term(omit,X,e))),outside=unary(comp,unary(interior,e)),start=require_walk_start(topology_state),end=require_walk_end(topology_state),trace=require_walk_trace(topology_state),axisTrace=require_axis_trace(topology_state),edges=require_walk_edges(topology_state),f=X;
  Theorem given=logic_assume(g),rest=logic_and_right(given),edgeGiven=logic_and_left(rest),poly=logic_rewrite(logic_and_left(given),topology_opened(polygon,X,mesh)),nn=topology_polygon_natural(logic_and_left(poly)),edgeParts=logic_and_right(poly),closing=logic_and_left(logic_and_right(edgeParts));
  Theorem omitted=logic_rewrite(logic_and_right(rest),topology_opened(omit,X,e));
  Symbol closingPair=term(boolean.Pair,end,start),closingTrace=term(axisTrace,end,start);
  Theorem vertices=topology_implication("grid-edge-vertices",closingPair,mesh,closing),startVertex=logic_and_right(vertices);
  Theorem startAbsent=topology_implication("grid-edge-interior-vertex",term(boolean.Pair,e,start),mesh,bool_implications_conjoin(edgeGiven,startVertex));
  Theorem startSpec=logic_rewrite(topology_matched(startVertex,term(vertex,start,mesh)),topology_opened(vertex,start,mesh));
  Theorem first=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(startSpec),startAbsent),plane_complement_member(start,unary(interior,e)));
  Symbol gridPredicate=term(edge,context.Bvar0,ctx_lift(mesh)),omitPredicate=unary(boolean.Not,term(same,context.Bvar0,ctx_lift(e))),containPredicate=set_subset(term(axisTrace,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(outside));
  Theorem gridAll=logic_rewrite(topology_matched(logic_and_left(edgeParts),term(edges,X,gridPredicate)),topology_opened(edges,X,gridPredicate)),omitAll=logic_rewrite(topology_matched(logic_and_left(omitted),term(edges,X,omitPredicate)),topology_opened(edges,X,omitPredicate)),definition=topology_opened(edges,X,containPredicate);
  Symbol every=get_thm(definition)->f,i=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(i,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem bound=logic_and_right(logic_assume(h)),gridAt=logic_apply(fol_all_eliminate(logic_weaken(h,gridAll),i),bound),omitAt=logic_apply(fol_all_eliminate(logic_weaken(h,omitAll),i),bound);
  Symbol a=term(require_graph_apply(topology_state),f,i),b=term(require_graph_apply(topology_state),f,unary(require_natural_successor(topology_state),i)),piece=term(axisTrace,a,b),pair=term(boolean.Pair,a,b);
  Theorem disjoint=topology_implication("grid-edge-interior-disjoint",term(boolean.Pair,pair,e),mesh,bool_implications_conjoin(bool_implications_conjoin(gridAt,logic_weaken(h,edgeGiven)),omitAt));
  Theorem typed=logic_from_truth(h,topology_truth("axis-trace-complex",a,b));
  Theorem contained=topology_implication("disjoint-complement-subset",piece,unary(interior,e),bool_implications_conjoin(typed,disjoint));
  Theorem containedEdges=logic_rewrite_reverse(fol_all_intro(every,logic_curry(contained)),definition);
  Theorem walkInside=topology_implication("walk-trace-containment",X,outside,bool_implications_conjoin(nn,bool_implications_conjoin(first,containedEdges)));
  Theorem closingDisjoint=topology_implication("grid-edge-interior-disjoint",term(boolean.Pair,closingPair,e),mesh,bool_implications_conjoin(bool_implications_conjoin(closing,edgeGiven),logic_and_right(omitted)));
  Theorem closingInside=topology_implication("disjoint-complement-subset",closingTrace,unary(interior,e),bool_implications_conjoin(logic_from_truth(g,topology_truth("axis-trace-complex",end,start)),closingDisjoint));
  Theorem law=set_union_subset(trace,closingTrace,outside),result=bool_implication_transitive(topology_matched(bool_implications_conjoin(walkInside,closingInside),get_thm(law)->x),law);
  Theorem traceDef=topology_opened(require_polygon_trace(topology_state),X,X),change=proof_congruence(sets.Subset,proof_symm(traceDef),proof_refl(outside));
  result=logic_rewrite(topology_matched(result,get_thm(change)->out),change);
  for(int j=4;j>=0;--j)fol_fold_end(named+j);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
static Theorem omitted_edge_polygon_complement(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-omitted-edge"));require_topology_theorem(topology_state,jordan_challenge("axis-trace-complex"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],named[2],more[4];edge_interior_scopes(folds,coordinates,axis,grid,named);
  Symbol polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),omit=require_polygon_omits_edge(topology_state),comp=require_plane_complement(topology_state),ops[]={polygon,trace,omit,comp};
  fol_prove_unary(trace);fol_prove_unary(comp);for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol e=unary(boolean.P0,Y),mesh=unary(boolean.P1,Y),interior=unary(require_grid_edge_interior(topology_state),e),boundary=unary(trace,X),outside=unary(comp,boundary),g=term(boolean.And,term(polygon,X,mesh),term(boolean.And,term(require_grid_edge(topology_state),e,mesh),term(omit,X,e)));
  Theorem inclusion=topology_implication("grid-polygon-omitted-edge",X,Y,logic_assume(g));Symbol p=set_subset_witness(interior,outside),h=term(boolean.And,g,set_in(p,interior)),k=term(boolean.And,h,set_in(p,boundary));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),edge_interior_member(e,p));Symbol a=unary(boolean.P0,e),b=unary(boolean.P1,e),segment=term(require_axis_trace(topology_state),a,b);
  Theorem typed=topology_subset_member(p,segment,require_complex_set(topology_state),logic_from_truth(h,topology_truth("axis-trace-complex",a,b)),logic_and_left(parts));
  Theorem contrary=topology_subset_member(p,boundary,unary(comp,interior),topology_matched(logic_weaken(k,inclusion),set_subset(boundary,unary(comp,interior))),logic_and_right(logic_assume(k)));
  contrary=logic_and_right(logic_rewrite(contrary,plane_complement_member(p,interior)));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(logic_extract(k,set_in(p,interior)),contrary,boolean.False));
  Theorem result=set_subset_intro(interior,outside,logic_curry(logic_rewrite_reverse(bool_implications_conjoin(typed,absent),plane_complement_member(p,boundary))));
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  edge_interior_end(folds,coordinates,axis,grid,named);return result;
}

static Theorem grid_cells_unused_edge_component(void) {
  require_topology_theorem(topology_state,jordan_challenge("omitted-edge-polygon-complement"));
  require_topology_theorem(topology_state,jordan_challenge("grid-cells-common-boundary-component"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],named[2],extra[6];edge_interior_scopes(folds,coordinates,axis,grid,named);
  Symbol polygon=require_grid_polygon(topology_state),trace=require_polygon_trace(topology_state),omit=require_polygon_omits_edge(topology_state),comp=require_plane_complement(topology_state),closed=require_closed_rectangle(topology_state),component=require_path_component(topology_state),ops[]={polygon,trace,omit,comp,closed,component};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol w=boolean.P1,mesh=unary(boolean.P0,Y),data=unary(boolean.P1,Y),e=unary(boolean.P0,data),p=unary(boolean.P1,data),inside=unary(require_grid_edge_interior(topology_state),e),outside=unary(comp,unary(trace,w));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-cells-unused-edge-component")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),shapes=logic_and_left(given),rest=logic_and_right(given),unused=logic_and_left(rest),point=logic_and_right(rest);
  Theorem inclusion=topology_implication("omitted-edge-polygon-complement",w,term(boolean.Pair,e,mesh),bool_implications_conjoin(logic_and_right(shapes),unused));
  Theorem member=topology_subset_member(p,inside,outside,topology_matched(inclusion,set_subset(inside,outside)),logic_and_right(point));
  Theorem result=topology_implication("grid-cells-common-boundary-component",X,term(boolean.Pair,mesh,p),bool_implications_conjoin(shapes,bool_implications_conjoin(logic_and_left(point),member)));
  for(int i=5;i>=0;--i)fol_fold_end(extra+i);
  edge_interior_end(folds,coordinates,axis,grid,named);return result;
}
