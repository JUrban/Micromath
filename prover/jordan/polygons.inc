/* Grid polygons retain their simple open vertex graph and close separately. */
void topology_polygon_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold more[6],FolFold extra[11]) {
  fol_prove_unary(require_walk_start(topology_state));fol_prove_unary(require_walk_end(topology_state));
  fol_prove_unary(require_walk_trace(topology_state));fol_prove_unary(require_polygon_trace(topology_state));
  concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol ops[]={require_grid_polygon(topology_state),require_walk_arc(topology_state),require_plane_arc(topology_state),require_simple_closed_curve(topology_state),require_curve_image(topology_state),require_walk_edges(topology_state),require_grid_edge(topology_state),require_walk_end(topology_state),require_polygon_trace(topology_state),require_vertex_simple_walk(topology_state),require_intersection(topology_state)};
  for(unsigned i=0;i<11;++i){proof_recipes_add_constructor(ops[i]);if(i==5)fol_fold_binder_begin(extra+i,ops[i],2);else fol_fold_begin(extra+i,ops[i]);}
}
void topology_polygon_end_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold more[6],FolFold extra[11]) {
  for(int i=10;i>=0;--i)fol_fold_end(extra+i);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);
}
Theorem topology_polygon_natural(Theorem simple) {
  Symbol valid=require_rectilinear_walk(topology_state);
  Theorem parts=logic_rewrite(topology_matched(simple,unary(require_vertex_simple_walk(topology_state),X)),topology_opened(require_vertex_simple_walk(topology_state),X,X));
  Theorem detail=fol_rewrite(topology_matched(logic_and_left(parts),unary(valid,X)),topology_walk_structure(X));
  return topology_matched(logic_and_left(detail),unary(require_natural(topology_state),topology_walk_count(X)));
}
Theorem topology_polygon_last_value(Theorem natural) {
  Symbol apply=require_graph_apply(topology_state),end=require_walk_end(topology_state),raw=term(apply,X,unary(require_to_nat(topology_state),topology_walk_count(X)));
  Theorem def=topology_opened(end,X,X),first=topology_chain(def,fol_equal(get_thm(def)->f,raw));
  return topology_equal_chain(topology_exact_under(get_thm(natural)->x,first),topology_guarded_argument(apply,topology_walk_fixed_natural(topology_walk_count(X),natural),X,true));
}
static Theorem grid_polygon_intersection(void) {
  require_topology_theorem(topology_state,jordan_challenge("simple-grid-closing-intersection"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol polygon=require_grid_polygon(topology_state),g=term(polygon,X,Y),start=require_walk_start(topology_state),edge=require_grid_edge(topology_state),axisTrace=require_axis_trace(topology_state),trace=require_walk_trace(topology_state),inter=require_intersection(topology_state);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(polygon,X,Y)),simple=logic_and_left(parts),rest=logic_and_right(parts),edges=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem endpoint=topology_polygon_last_value(topology_polygon_natural(simple)),closing=logic_and_left(rest);
  Theorem change=fol_predicate_congruence(endpoint,term(edge,term(boolean.Pair,context.Bvar0,ctx_lift(start)),ctx_lift(Y)));
  closing=logic_eq_rewrite(topology_matched(closing,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem premise=bool_implications_conjoin(simple,bool_implications_conjoin(edges,bool_implications_conjoin(closing,logic_and_right(rest))));
  Theorem included=topology_implication("simple-grid-closing-intersection",X,Y,premise);
  Symbol body=set_subset(term(inter,ctx_lift(trace),term(axisTrace,context.Bvar0,ctx_lift(start))),term(sets.Upair,context.Bvar0,ctx_lift(start)));
  change=logic_eq_symmetry(fol_predicate_congruence(endpoint,body));
  Theorem result=logic_eq_rewrite(topology_matched(included,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  result=walk_finish("grid-polygon-intersection",result);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
static Theorem grid_polygon_curve(void) {
  const char *deps[]={"grid-polygon-intersection","simple-grid-walk-arc","grid-edge-arc","arc-cycle","concat-image"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  path_context_prepare();
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  FolFold startView;fol_unfold_begin(&startView,require_walk_start(topology_state));
  Symbol polygon=require_grid_polygon(topology_state),g=term(polygon,X,Y),n=topology_walk_count(X),start=require_walk_start(topology_state),end=require_walk_end(topology_state),walkArc=require_walk_arc(topology_state),image=require_curve_image(topology_state),apply=require_graph_apply(topology_state),trace=require_walk_trace(topology_state),axisTrace=require_axis_trace(topology_state),inter=require_intersection(topology_state);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(polygon,X,Y)),simple=logic_and_left(parts),rest=logic_and_right(parts),edges=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem closing=logic_and_left(rest),oneN=topology_matched(logic_and_right(rest),set_in(boolean.True,n));
  Symbol zeroGuard=term(boolean.And,g,eq_value(n,boolean.False));
  Theorem zero=logic_and_right(logic_assume(zeroGuard)),empty=logic_eq_rewrite(logic_weaken(zeroGuard,oneN),topology_guarded_argument(sets.In,zero,boolean.True,true));
  Theorem nonzero=topology_negate_after_contradiction(logic_rewrite(topology_matched(empty,set_in(boolean.True,boolean.False)),set_empty(boolean.True)));
  Theorem exists=topology_implication("simple-grid-walk-arc",X,Y,bool_implications_conjoin(simple,bool_implications_conjoin(edges,nonzero)));Symbol curve=fol_witness(get_thm(exists)->y,true);
  Theorem exact=fol_exists_eliminate(exists),arcParts=logic_rewrite(topology_matched(exact,term(walkArc,curve,X)),topology_opened(walkArc,curve,X)),curveEnds=logic_and_left(logic_and_right(arcParts)),curveImage=logic_and_right(logic_and_right(arcParts));
  Symbol last=term(require_axis_curve(topology_state),end,start),lastTrace=term(axisTrace,end,start);
  Theorem edgeParts=topology_implication("grid-edge-arc",term(boolean.Pair,end,start),Y,closing),edgeEnds=logic_and_left(logic_and_right(edgeParts)),edgeImage=logic_and_right(logic_and_right(edgeParts));
  Theorem join=topology_equal_chain(logic_and_right(curveEnds),logic_eq_symmetry(logic_and_left(edgeEnds))),close=topology_equal_chain(logic_and_left(curveEnds),logic_eq_symmetry(logic_and_right(edgeEnds)));
  Symbol curveFirst=term(apply,curve,boolean.False),curveLast=term(apply,curve,boolean.True),traceIntersection=term(inter,trace,lastTrace),endPair=term(sets.Upair,curveLast,curveFirst);
  Theorem images=topology_equal_chain(topology_guarded_argument(inter,curveImage,unary(image,last),false),topology_guarded_argument(inter,edgeImage,trace,true));
  Theorem points=fol_object_congruence(logic_and_right(curveEnds),term(sets.Upair,context.Bvar0,ctx_lift(curveFirst)));
  points=topology_equal_chain(points,fol_object_congruence(logic_and_left(curveEnds),term(sets.Upair,ctx_lift(end),context.Bvar0)));
  Theorem change=topology_equal_chain(topology_guarded_argument(sets.Subset,images,endPair,false),topology_guarded_argument(sets.Subset,points,traceIntersection,true));
  change=logic_eq_symmetry(change);
  Theorem included=topology_implication("grid-polygon-intersection",X,Y,logic_assume(g));
  included=logic_eq_rewrite(topology_matched(included,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem closed=topology_implication("arc-cycle",curve,last,bool_implications_conjoin(bool_implications_conjoin(logic_and_left(arcParts),logic_and_left(edgeParts)),bool_implications_conjoin(bool_implications_conjoin(join,close),included)));
  Theorem exactImage=topology_implication("concat-image",curve,last,join);
  Theorem unionImages=topology_equal_chain(topology_guarded_argument(sets.Union2,curveImage,unary(image,last),false),topology_guarded_argument(sets.Union2,edgeImage,trace,true));
  exactImage=topology_equal_chain(exactImage,unionImages);
  Theorem traceDef=topology_opened(require_polygon_trace(topology_state),X,X);
  exactImage=topology_equal_chain(exactImage,topology_exact_under(g,proof_symm(traceDef)));
  Symbol resultCurve=term(require_concat_curve(topology_state),curve,last),challenge=definition_require(topology_state,&jordan_challenge("grid-polygon-curve")->recipe);
  Symbol existential=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=walk_finish("grid-polygon-curve",fol_exists_intro(existential,resultCurve,bool_implications_conjoin(closed,exactImage)));
  fol_fold_end(&startView);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

/* These consequences only inspect the parametrization interface. */
static Theorem polygon_image_property(bool complement) {
  const char *source=complement?"continuous-curve-complement-open":"continuous-curve-compact";
  const char *name=complement?"grid-polygon-complement-open":"grid-polygon-compact";
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-curve"));
  require_topology_theorem(topology_state,jordan_challenge(source));
  path_context_prepare();
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],property[2];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol op=complement?require_plane_open(topology_state):require_plane_compact(topology_state),outside=require_plane_complement(topology_state),ops[]={op,outside};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(property+i,ops[i]);}
  Symbol g=term(require_grid_polygon(topology_state),X,Y),closed=require_simple_closed_curve(topology_state);
  Theorem exists=topology_implication("grid-polygon-curve",X,Y,logic_assume(g));Symbol curve=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists),geometry=logic_rewrite(topology_matched(logic_and_left(parts),unary(closed,curve)),topology_opened(closed,curve,curve)),continuous=logic_and_left(geometry);
  Theorem result=topology_implication(source,curve,curve,continuous);
  Symbol body=unary(op,complement?unary(outside,context.Bvar0):context.Bvar0);
  Theorem change=fol_predicate_congruence(logic_and_right(parts),body);
  result=logic_eq_rewrite(topology_matched(result,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  result=walk_finish(name,result);
  fol_fold_end(property+1);fol_fold_end(property);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
static Theorem grid_polygon_compact(void){return polygon_image_property(false);}
static Theorem grid_polygon_complement_open(void){return polygon_image_property(true);}
