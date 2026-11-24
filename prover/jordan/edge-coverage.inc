/* Preserve the named cyclic trace on the left of its endpoint definition. */
static Theorem indexed_trace_edge_equation(Symbol w,Symbol i,Theorem edge) {
  Symbol axis=require_axis_trace(topology_state),g=get_thm(edge)->x;
  Theorem lifted=fol_object_congruence(edge,term(axis,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0))),def=topology_indexed_trace_definition(w,i);
  ThmBody sides=topology_application(get_thm(lifted)->y,equality_axioms.Eq);def=topology_chain(def,fol_equal(get_thm(def)->f,sides.x));
  return topology_equal_chain(topology_exact_under(g,def),lifted);
}
static Theorem polygon_indexed_containment(void) {
  const char *deps[]={"polygon-edge-step","polygon-edge-close","walk-trace-containment","grid-edge-aligned","axis-trace-endpoints"};for(unsigned k=0;k<5;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-successor-comparison"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[2];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state),trace=require_polygon_edge_trace(topology_state),ops[]={indexed,trace};for(unsigned k=0;k<2;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol grid=unary(boolean.P0,Y),target=unary(boolean.P1,Y),n=topology_walk_count(X),last=unary(require_to_nat(topology_state),n),start=require_walk_start(topology_state),end=require_walk_end(topology_state),axisTrace=require_axis_trace(topology_state),closing=term(axisTrace,end,start),challenge=definition_require(topology_state,&jordan_challenge("polygon-indexed-containment")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),polygon=logic_and_left(given),every=logic_and_right(given),parts=logic_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,grid)),natural=topology_polygon_natural(logic_and_left(parts)),closeEdge=logic_and_left(logic_and_right(logic_and_right(parts)));
  Theorem lastBound=topology_ordinal_self_successor_member(last,g),domain=topology_opened(require_natural_successor(topology_state),n,n);
  lastBound=logic_rewrite_reverse(topology_matched(lastBound,set_in(last,get_thm(domain)->f)),proof_congruence(sets.In,proof_refl(last),domain));
  Theorem closeIncluded=fol_all_eliminate(every,last);closeIncluded=logic_apply(closeIncluded,topology_matched(lastBound,topology_application(get_thm(closeIncluded)->y,boolean.Impl).x));
  Theorem closeEq=indexed_trace_edge_equation(X,last,logic_from_truth(g,topology_truth("polygon-edge-close",X,Y)));
  Theorem change=topology_guarded_argument(sets.Subset,closeEq,target,false);closeIncluded=logic_eq_rewrite(topology_matched(closeIncluded,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);closeIncluded=topology_matched(closeIncluded,set_subset(closing,target));
  Theorem aligned=topology_implication("grid-edge-aligned",term(boolean.Pair,end,start),grid,closeEdge),ends=topology_implication("axis-trace-endpoints",end,start,aligned);
  Theorem edgeParts=logic_rewrite(closeEdge,topology_opened(require_grid_edge(topology_state),term(boolean.Pair,end,start),grid)),typed=logic_and_right(logic_and_left(edgeParts));
  Theorem startMember=logic_eq_rewrite(logic_and_right(ends),topology_guarded_argument(sets.In,complex_fixed(start,topology_matched(typed,set_in(start,require_complex_set(topology_state)))),closing,false));
  Theorem startIn=topology_subset_member(start,closing,target,closeIncluded,topology_matched(startMember,set_in(start,closing)));
  Symbol predicate=set_subset(term(axisTrace,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(target));Theorem edgeDef=topology_opened(require_walk_edges(topology_state),X,predicate);Symbol all=get_thm(edgeDef)->f,j=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem old=topology_matched(logic_and_right(logic_assume(h)),set_in(j,n)),nn=logic_weaken(h,natural),bound=topology_walk_successor_member(n,j,nn,logic_or_intro(old,eq_value(j,n),false));
  Theorem included=fol_all_eliminate(logic_weaken(h,every),j);included=logic_apply(included,topology_matched(bound,topology_application(get_thm(included)->y,boolean.Impl).x));
  Theorem normalized=logic_eq_rewrite(old,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,nn)),j,true));
  Theorem step=topology_implication("polygon-edge-step",X,j,normalized),indexDef=topology_opened(indexed,X,j);ThmBody sides=topology_application(get_thm(step)->y,equality_axioms.Eq);if(get_thm(indexDef)->out!=sides.x){indexDef=topology_chain(indexDef,fol_equal(get_thm(indexDef)->f,sides.x));step=topology_equal_chain(topology_exact_under(h,indexDef),step);}
  Theorem traceEq=indexed_trace_edge_equation(X,j,step);change=topology_guarded_argument(sets.Subset,traceEq,target,false);included=logic_eq_rewrite(topology_matched(included,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem edgewise=logic_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(included,at.y))),edgeDef);
  Theorem openIncluded=topology_implication("walk-trace-containment",X,target,bool_implications_conjoin(natural,bool_implications_conjoin(startIn,edgewise)));
  Symbol openTrace=unary(require_walk_trace(topology_state),X);Theorem law=set_union_subset(openTrace,closing,target),result=bool_implication_transitive(topology_matched(bool_implications_conjoin(openIncluded,closeIncluded),get_thm(law)->x),law);
  Theorem polygonDef=topology_opened(require_polygon_trace(topology_state),X,X);result=logic_rewrite(result,proof_congruence(sets.Subset,proof_symm(polygonDef),proof_refl(target)));
  for(int k=1;k>=0;--k)fol_fold_end(named+k);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
static Theorem polygon_trace_split_cover(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-indexed-containment"));require_topology_theorem(topology_state,jordan_challenge("polygon-other-trace-inclusion"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[2];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol trace=require_polygon_edge_trace(topology_state),other=require_polygon_other_trace(topology_state),ops[]={trace,other};for(unsigned k=0;k<2;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol grid=unary(boolean.P0,Y),index=unary(boolean.P1,Y),selected=term(trace,X,index),others=term(other,X,index),target=set_union2(selected,others),g=term(require_grid_polygon(topology_state),X,grid);
  Theorem rule=topology_truth("polygon-indexed-containment",X,term(boolean.Pair,grid,target));ThmBody arrow=topology_application(get_thm(rule)->f,boolean.Impl);Symbol all=topology_application(arrow.x,boolean.And).y,j=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),same=eq_value(j,index),different=unary(boolean.Not,same),left=term(boolean.And,h,same),right=term(boolean.And,h,different),current=term(trace,X,j);
  Theorem eq=topology_guarded_argument(trace,logic_and_right(logic_assume(left)),X,true),inclusion=logic_from_truth(left,union_subset_side(selected,others,false));
  Theorem change=topology_guarded_argument(sets.Subset,logic_eq_symmetry(eq),target,false);Theorem yes=logic_eq_rewrite(topology_matched(inclusion,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem no=topology_implication("polygon-other-trace-inclusion",X,term(boolean.Pair,j,index),bool_implications_conjoin(logic_extract(right,at.x),logic_and_right(logic_assume(right))));
  no=topology_subset_chain(current,others,target,topology_matched(no,set_subset(current,others)),logic_from_truth(right,union_subset_side(selected,others,true)));
  Theorem every=fol_all_intro(all,logic_curry(logic_or_cases(logic_from_truth(h,boolean_tautology(term(boolean.Or,same,different),1,&same)),topology_matched(yes,at.y),topology_matched(no,at.y))));
  Theorem result=logic_apply(logic_from_truth(g,rule),topology_matched(bool_implications_conjoin(logic_assume(g),every),arrow.x));
  for(int k=1;k>=0;--k)fol_fold_end(named+k);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

/* Coordinate interface independent of grid adjacency and endpoint typing. */
static Theorem axis_trace_vertical_coordinate(void) {
  require_topology_theorem(topology_state,jordan_challenge("vertical-segment-coordinates"));
  FolFold folds[12],coordinates[8],axis[3],imageFold;topology_axis_scopes(folds,coordinates,axis);proof_recipes_add_constructor(require_curve_image(topology_state));fol_fold_begin(&imageFold,require_curve_image(topology_state));
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),a=boolean.P0,b=boolean.P1,ra=unary(re,a),rb=unary(re,b),g=term(boolean.And,eq_value(ra,rb),set_in(Y,term(require_axis_trace(topology_state),a,b)));
  Theorem given=logic_assume(g),selected=topology_axis_trace_selected(a,b,true,logic_and_left(given)),change=topology_guarded_argument(sets.In,selected,Y,true);
  Theorem member=logic_eq_rewrite(topology_matched(logic_and_right(given),topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem coords=topology_implication("vertical-segment-coordinates",term(boolean.Pair,unary(im,a),unary(im,b)),term(boolean.Pair,ra,Y),member);
  Theorem result=topology_equal_chain(logic_and_left(coords),topology_exact_under(g,complex_coordinate_normalized(topology_state,false,a)));
  fol_fold_end(&imageFold);topology_axis_end(folds,coordinates,axis);return result;
}

static Theorem polygon_vertical_complement_parity(void) {
  const char *deps[]={"polygon-vertical-local-parity","polygon-trace-split-cover","axis-trace-vertical-coordinate","axis-trace-endpoints"};for(unsigned k=0;k<4;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-valid"));require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[6];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state),trace=require_polygon_edge_trace(topology_state),other=require_polygon_other_trace(topology_state),parity=require_polygon_parity(topology_state),comp=require_plane_complement(topology_state),ops[]={indexed,trace,other,parity,comp,sets.Disjoint};fol_prove_unary(comp);for(unsigned k=0;k<6;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol w=boolean.P0,index=boolean.P1,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),levels=unary(boolean.P0,data),coords=unary(boolean.P1,data),c=unary(boolean.P0,coords),t=unary(boolean.P1,coords),l=unary(boolean.P0,levels),u=unary(boolean.P1,levels),pair=require_complex_pair(topology_state),axisTrace=require_axis_trace(topology_state),selected=term(trace,w,index),others=term(other,w,index),boundary=unary(require_polygon_trace(topology_state),w),challenge=definition_require(topology_state,&jordan_challenge("polygon-vertical-complement-parity")->recipe);
  ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x;
  Theorem given=logic_assume(g),polygon=logic_and_left(given),tail=logic_and_right(logic_and_right(given)),types=logic_and_left(tail),edgeEq=logic_and_right(logic_and_right(tail));
  Theorem ex=topology_implication("polygon-vertical-local-parity",X,Y,given);Symbol witness=fol_witness(get_thm(ex)->y,true),a=unary(boolean.P0,witness),b=unary(boolean.P1,witness),points[]={term(pair,a,t),term(pair,b,t)},ends[]={term(pair,c,l),term(pair,c,u)},move=term(axisTrace,points[0],points[1]);
  Theorem at=fol_exists_eliminate(ex),body=logic_and_right(at),sides=logic_and_left(body),conclusions=logic_and_right(body),apart=logic_and_left(conclusions);
  Theorem edgeTraceEq=indexed_trace_edge_equation(w,index,edgeEq),cover=topology_implication("polygon-trace-split-cover",w,term(boolean.Pair,grid,index),polygon);
  Theorem same=topology_chain(complex_equation(topology_state,"cpx-pair-real",c,l),proof_symm(complex_equation(topology_state,"cpx-pair-real",c,u))),height=topology_chain(complex_equation(topology_state,"cpx-pair-imag",a,t),proof_symm(complex_equation(topology_state,"cpx-pair-imag",b,t)));
  Theorem alignment=topology_opened(require_axis_aligned(topology_state),points[0],points[1]);ThmBody choices=topology_application(get_thm(alignment)->f,boolean.Or);
  Theorem aligned=logic_rewrite_reverse(logic_or_intro(topology_matched(topology_exact_under(g,height),choices.y),choices.x,true),alignment),onMove=topology_implication("axis-trace-endpoints",points[0],points[1],aligned),outside[2];
  for(unsigned k=0;k<2;++k){
    Symbol p=points[k],value=k?b:a,h=term(boolean.And,g,set_in(p,selected));
    Theorem onEdge=logic_eq_rewrite(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,logic_weaken(h,edgeTraceEq),p,true));
    Theorem fixed=topology_implication("axis-trace-vertical-coordinate",term(boolean.Pair,ends[0],ends[1]),p,bool_implications_conjoin(topology_exact_under(h,same),onEdge));
    fixed=topology_equal_chain(topology_exact_under(h,proof_symm(complex_equation(topology_state,"cpx-pair-real",value,t))),fixed);fixed=topology_equal_chain(fixed,topology_exact_under(h,complex_equation(topology_state,"cpx-pair-real",c,l)));
    Theorem valueReal=k?logic_and_right(logic_and_left(at)):logic_and_left(logic_and_left(at)),cReal=logic_and_left(logic_and_right(types));
    fixed=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(real_fixed(value,logic_weaken(h,valueReal))),fixed),real_fixed(c,logic_weaken(h,cReal)));
    Theorem different=k?topology_strict_unequal(c,value,logic_and_right(sides)):topology_strict_unequal(value,c,logic_and_left(sides));if(k)fixed=logic_eq_symmetry(fixed);
    Theorem absent=topology_negate_after_contradiction(logic_contradiction(fixed,logic_weaken(h,different),boolean.False));
    Theorem typed=logic_from_truth(g,topology_chain(complex_truth(topology_state,"cpx-pair-valid",value,t),proof_symm(complex_equation(topology_state,"cpx-set-membership",p,p))));
    Theorem member=k?logic_and_right(onMove):logic_and_left(onMove);member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,complex_fixed(p,typed),move,false));
    Theorem otherAbsent=set_disjoint_member(move,others,p,logic_rewrite(topology_matched(apart,set_disjoint(others,move)),set_disjoint_symmetric(others,move)),topology_matched(member,set_in(p,move)));
    Symbol join=set_union2(selected,others),hh=term(boolean.And,g,set_in(p,boundary));Theorem inJoin=topology_subset_member(p,boundary,join,logic_weaken(hh,cover),logic_and_right(logic_assume(hh)));
    Theorem alternatives=logic_rewrite(inJoin,set_union2_membership(p,selected,others));
    Theorem noJoin=logic_from_truth(g,boolean_tautology(term(boolean.Impl,term(boolean.And,unary(boolean.Not,set_in(p,selected)),unary(boolean.Not,set_in(p,others))),unary(boolean.Not,term(boolean.Or,set_in(p,selected),set_in(p,others)))),2,(Symbol[]){set_in(p,selected),set_in(p,others)}));
    noJoin=logic_apply(noJoin,bool_implications_conjoin(absent,otherAbsent));
    Theorem notBoundary=topology_negate_after_contradiction(logic_contradiction(alternatives,logic_weaken(hh,noJoin),boolean.False));
    outside[k]=logic_rewrite_reverse(bool_implications_conjoin(typed,notBoundary),plane_complement_member(p,boundary));
  }
  Theorem result=fol_exists_intro(statement.y,term(boolean.Pair,a,b),bool_implications_conjoin(logic_and_left(at),bool_implications_conjoin(sides,bool_implications_conjoin(bool_implications_conjoin(outside[0],outside[1]),logic_and_right(conclusions)))));
  for(int k=5;k>=0;--k)fol_fold_end(named+k);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
