/* Package the scalar construction and the geometric transport interfaces. */
static Theorem finite_grid_refinement(bool vertical) {
  const char *validName=vertical?"vertical-walk-valid":"horizontal-walk-valid",*endsName=vertical?"vertical-walk-endpoints":"horizontal-walk-endpoints",*insideName=vertical?"vertical-coordinate-walk-containment":"horizontal-coordinate-walk-containment",*edgeName=vertical?"vertical-grid-walk-edges":"horizontal-grid-walk-edges";
  const char *deps[]={"finite-coordinate-walk",validName,endsName,insideName,edgeName};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],extra[5],more[6];
  topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edgefolds,extra);
  Symbol finite=require_finite(topology_state),embedding=vertical?require_vertical_walk(topology_state):require_horizontal_walk(topology_state),image=require_curve_image(topology_state),edge=require_grid_edge(topology_state),naturalOp=require_natural(topology_state),ops[]={finite,embedding,image,edge,naturalOp,require_walk_in(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),s=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),c=unary(boolean.P0,tail),t=unary(boolean.P1,tail),coord=require_coordinate_walk(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),pair=require_complex_pair(topology_state),le=require_real_le(topology_state),segment=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),inside=require_walk_in(topology_state),edges=require_walk_edges(topology_state);
  Symbol scalar=term(boolean.And,unary(finite,s),term(boolean.And,set_subset(s,require_real_set(topology_state)),term(boolean.And,term(boolean.And,set_in(a,s),set_in(b,s)),term(le,a,b))));
  Symbol g=term(boolean.And,scalar,term(boolean.And,unary(require_real(topology_state),c),set_in(c,t))),grid=term(boolean.Pair,vertical?t:s,vertical?s:t),target=unary(image,term(segment,term(boolean.Pair,a,b),c));
  Theorem given=logic_assume(g),fixed=logic_and_right(given),exists=topology_implication("finite-coordinate-walk",X,s,logic_and_left(given));
  Symbol w=fol_witness(get_thm(exists)->y,true),mapped=term(embedding,w,c);
  Theorem at=fol_exists_eliminate(exists),cw=logic_and_left(at),endpoints=logic_and_right(at),first=logic_and_left(endpoints),last=logic_and_right(endpoints);
  Theorem valid=logic_and_left(logic_rewrite(cw,topology_opened(coord,w,s))),natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
  Theorem mappedValid=topology_implication(validName,w,c,natural),contained=topology_implication(insideName,term(boolean.Pair,w,s),c,bool_implications_conjoin(cw,logic_and_left(fixed)));
  Theorem coarse=topology_equal_chain(topology_guarded_argument(boolean.Pair,first,unary(end,w),false),topology_guarded_argument(boolean.Pair,last,a,true));
  Theorem targetEq=topology_guarded_argument(segment,coarse,c,false);targetEq=fol_object_congruence(targetEq,unary(image,context.Bvar0));
  contained=logic_eq_rewrite(contained,topology_guarded_argument(sets.Subset,targetEq,unary(require_walk_trace(topology_state),mapped),true));
  contained=topology_matched(contained,set_subset(unary(require_walk_trace(topology_state),mapped),target));
  Theorem inWalk=logic_rewrite_reverse(bool_implications_conjoin(mappedValid,contained),topology_opened(inside,mapped,target));
  Theorem mappedEnds=topology_implication(endsName,w,c,natural);
  first=topology_equal_chain(logic_and_left(mappedEnds),topology_guarded_argument(pair,first,c,vertical));
  last=topology_equal_chain(logic_and_right(mappedEnds),topology_guarded_argument(pair,last,c,vertical));
  Theorem gridEdges=topology_implication(edgeName,term(boolean.Pair,w,s),term(boolean.Pair,c,t),bool_implications_conjoin(cw,fixed));
  Symbol firstPoint=term(pair,vertical?c:a,vertical?a:c),lastPoint=term(pair,vertical?c:b,vertical?b:c);
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(ctx_lift(grid)));
  Symbol result=quant_exists_and(term(inside,context.Bvar0,ctx_lift(target)),term(boolean.And,term(boolean.And,eq_value(unary(start,context.Bvar0),ctx_lift(firstPoint)),eq_value(unary(end,context.Bvar0),ctx_lift(lastPoint))),term(edges,context.Bvar0,predicate)));
  Theorem facts=bool_implications_conjoin(inWalk,bool_implications_conjoin(bool_implications_conjoin(first,last),gridEdges));
  Theorem answer=fol_exists_intro(result,mapped,facts);
  answer=walk_finish(vertical?"finite-vertical-grid-refinement":"finite-horizontal-grid-refinement",answer);
  for(int i=5;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edgefolds,extra);return answer;
}
static Theorem finite_horizontal_grid_refinement(void){return finite_grid_refinement(false);}
static Theorem finite_vertical_grid_refinement(void){return finite_grid_refinement(true);}

static Theorem grid_edge_symmetric(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-symmetric"));
  FolFold folds[12],coordinates[8],axis[3],grid[5];grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol op=require_grid_edge(topology_state),neighbor=require_grid_neighbor(topology_state),p=unary(boolean.P0,X),q=unary(boolean.P1,X),swap=term(boolean.Pair,q,p),g=term(op,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(op,X,Y)),types=logic_and_left(parts),alternatives=logic_and_right(parts),branches[2];
  ThmBody cases=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={cases.x,cases.y};
  Theorem target=topology_opened(op,swap,Y);ThmBody goal=topology_application(get_thm(target)->f,boolean.And),directions=topology_application(goal.y,boolean.Or);Symbol conclusions[]={directions.x,directions.y};
  for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,choices[i]);Theorem at=logic_and_right(logic_assume(h)),eq=logic_and_left(at),rest=logic_and_right(at),member=logic_and_left(rest),adjacent=logic_and_right(rest);
    ThmBody membership=topology_application(get_thm(member)->y,sets.In),neighbors=topology_application(get_thm(adjacent)->y,neighbor);
    member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,eq,membership.y,false));
    Theorem symmetry=topology_exact_truth(topology_truth("grid-neighbor-symmetric",neighbors.x,neighbors.y));
    adjacent=logic_rewrite(adjacent,symmetry);
    Theorem direction=topology_matched(bool_implications_conjoin(logic_eq_symmetry(eq),bool_implications_conjoin(member,adjacent)),conclusions[i]);
    direction=logic_or_intro(direction,conclusions[1-i],i);
    Theorem reversedTypes=bool_implications_conjoin(logic_weaken(h,logic_and_right(types)),logic_weaken(h,logic_and_left(types)));
    branches[i]=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(reversedTypes,direction),get_thm(target)->f),target);
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);grid_geometry_end(folds,coordinates,axis,grid);return result;
}
static Theorem reverse_grid_walk_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("reverse-walk-edges"));require_topology_theorem(topology_state,jordan_challenge("grid-edge-symmetric"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[3];walk_edge_scopes(folds,coordinates,axis,walk,edges);
  Symbol edge=require_grid_edge(topology_state),nat=require_natural(topology_state),reverse=require_reverse_walk(topology_state),ops[]={edge,nat,reverse};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(Y)),edgesOp=require_walk_edges(topology_state),g=term(boolean.And,unary(nat,topology_walk_count(X)),term(edgesOp,X,predicate));
  Theorem given=logic_assume(g),natural=logic_and_left(given),all=logic_rewrite(logic_and_right(given),topology_opened(edgesOp,X,predicate));
  Theorem law=topology_truth("reverse-walk-edges",X,predicate);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(arrow.x,boolean.And),source=topology_application(premise.y,edgesOp);
  Theorem sourceDef=topology_opened(edgesOp,source.x,source.y);Symbol every=get_thm(sourceDef)->f,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem original=logic_apply(fol_all_eliminate(logic_weaken(h,all),k),logic_and_right(logic_assume(h)));ThmBody arguments=topology_application(get_thm(original)->y,edge);
  Theorem flipped=topology_implication("grid-edge-symmetric",arguments.x,arguments.y,original);
  Theorem sourceEdges=logic_rewrite_reverse(fol_all_intro(every,logic_curry(topology_matched(flipped,at.y))),sourceDef);
  Theorem result=logic_apply(logic_from_truth(g,law),topology_matched(bool_implications_conjoin(natural,sourceEdges),arrow.x));result=walk_finish("reverse-grid-walk-edges",result);
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  walk_edge_end(folds,coordinates,axis,walk,edges);return result;
}

/* Choose the scalar order once, reversing the existing witness if necessary. */
static Theorem finite_grid_refinement_any_order(bool vertical) {
  const char *ordered=vertical?"finite-vertical-grid-refinement":"finite-horizontal-grid-refinement",*symmetry=vertical?"vertical-segment-reversal":"horizontal-segment-reversal",*name=vertical?"finite-vertical-grid-refinement-any-order":"finite-horizontal-grid-refinement-any-order";
  const char *deps[]={ordered,symmetry,"reverse-walk-in","reverse-walk-endpoints","reverse-grid-walk-edges"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-le-linear"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],extra[5],more[6];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edgefolds,extra);
  Symbol image=require_curve_image(topology_state),edge=require_grid_edge(topology_state),inside=require_walk_in(topology_state),reverse=require_reverse_walk(topology_state),nat=require_natural(topology_state),ops[]={image,edge,inside,reverse,nat,require_finite(topology_state)};for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),s=unary(boolean.P0,Y),tail=unary(boolean.P1,Y),c=unary(boolean.P0,tail),t=unary(boolean.P1,tail),le=require_real_le(topology_state),edges=require_walk_edges(topology_state),segment=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x,result=statement.y;
  Theorem given=logic_assume(g),scalar=logic_and_left(given),fixed=logic_and_right(given),finite=logic_and_left(scalar),rest=logic_and_right(scalar),subset=logic_and_left(rest),members=logic_and_right(rest);
  Symbol conditions[]={term(le,a,b),term(le,b,a)},target=unary(image,term(segment,term(boolean.Pair,a,b),c)),grid=term(boolean.Pair,vertical?t:s,vertical?s:t);
  Theorem alternatives=logic_from_truth(g,real_truth(topology_state,"real-le-linear",a,b)),branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,conditions[i]);Theorem endpoints=logic_weaken(h,members);
    if(i)endpoints=bool_implications_conjoin(logic_and_right(endpoints),logic_and_left(endpoints));
    Theorem assumptions=bool_implications_conjoin(logic_weaken(h,finite),bool_implications_conjoin(logic_weaken(h,subset),bool_implications_conjoin(endpoints,logic_and_right(logic_assume(h)))));
    Theorem exists=topology_implication(ordered,term(boolean.Pair,i?b:a,i?a:b),Y,bool_implications_conjoin(assumptions,logic_weaken(h,fixed)));
    if(!i){branches[i]=topology_matched(exists,result);continue;}
    Symbol w=fol_witness(get_thm(exists)->y,true),mapped=unary(reverse,w);Theorem at=fol_exists_eliminate(exists),oldInside=logic_and_left(at),details=logic_and_right(at),ends=logic_and_left(details),oldEdges=logic_and_right(details);
    Theorem valid=logic_and_left(logic_rewrite(oldInside,topology_opened(inside,w,unary(image,term(segment,term(boolean.Pair,b,a),c))))),natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
    Theorem contained=topology_implication("reverse-walk-in",w,unary(image,term(segment,term(boolean.Pair,b,a),c)),oldInside);
    Theorem targetEq=logic_eq_symmetry(logic_from_truth(h,topology_truth(symmetry,term(boolean.Pair,a,b),c)));
    contained=logic_eq_rewrite(contained,topology_guarded_argument(inside,targetEq,mapped,true));contained=topology_matched(contained,term(inside,mapped,target));
    Theorem flippedEnds=topology_implication("reverse-walk-endpoints",w,w,natural);
    Theorem first=topology_equal_chain(logic_and_left(flippedEnds),logic_and_right(ends)),last=topology_equal_chain(logic_and_right(flippedEnds),logic_and_left(ends));
    Symbol predicate=term(edge,context.Bvar0,ctx_lift(grid));
    oldEdges=topology_matched(oldEdges,term(edges,w,predicate));
    Theorem flippedEdges=topology_implication("reverse-grid-walk-edges",w,grid,bool_implications_conjoin(natural,oldEdges));
    Theorem facts=bool_implications_conjoin(contained,bool_implications_conjoin(bool_implications_conjoin(first,last),flippedEdges));
    branches[i]=fol_exists_intro(result,mapped,facts);
  }
  Theorem answer=walk_finish(name,logic_or_cases(alternatives,branches[0],branches[1]));
  for(int i=5;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edgefolds,extra);return answer;
}
static Theorem finite_horizontal_grid_refinement_any_order(void){return finite_grid_refinement_any_order(false);}
static Theorem finite_vertical_grid_refinement_any_order(void){return finite_grid_refinement_any_order(true);}

/* Grid predicates observe only the two coordinate sets, not pair eta. */
static Theorem grid_edge_coordinates_schema(Symbol point,Symbol grid,Symbol unused) {
  (void)unused;Symbol edge=require_grid_edge(topology_state),pair=term(boolean.Pair,unary(boolean.P0,grid),unary(boolean.P1,grid));
  return topology_chain(topology_opened(edge,point,pair),proof_symm(topology_opened(edge,point,grid)));
}
static Theorem grid_edge_coordinates(Symbol point,Symbol grid) {
  static const ProofRecipe recipe={.library=true,.name="grid edge coordinate representation.v2",.arity=2,.equation=true,.derive=grid_edge_coordinates_schema};
  return proof_recipe_apply(&recipe,point,grid,Y);
}
/* The public edge-refinement interface: the orientation is internal. */
static Theorem finite_axis_grid_refinement(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-horizontal-grid-refinement-any-order"));require_topology_theorem(topology_state,jordan_challenge("finite-vertical-grid-refinement-any-order"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-roundtrip"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));require_real_theorem(topology_state,real_challenge("real-set-membership"));
  (void)grid_edge_coordinates(X,Y);
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],more[9];walk_edge_scopes(folds,coordinates,axis,walk,edgefolds);
  Symbol image=require_curve_image(topology_state),inside=require_walk_in(topology_state),vertex=require_grid_vertex(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),ops[]={image,inside,vertex,re,im,require_to_cpx(topology_state),require_finite(topology_state),require_grid_edge(topology_state),require_grid_neighbor(topology_state)};for(unsigned i=0;i<9;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),pair=require_complex_pair(topology_state),trace=term(require_axis_trace(topology_state),p,q),c=eq_value(rp,rq),d=eq_value(ip,iq);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("finite-axis-grid-refinement")->recipe);ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x,result=statement.y;
  Theorem given=logic_assume(g),finite=logic_and_left(given),rest=logic_and_right(given),typedSets=logic_and_left(rest),geometry=logic_and_right(rest),vertices=logic_and_left(geometry),aligned=logic_and_right(geometry);
  Theorem left=logic_rewrite(topology_matched(logic_and_left(vertices),term(vertex,p,Y)),topology_opened(vertex,p,Y)),right=logic_rewrite(topology_matched(logic_and_right(vertices),term(vertex,q,Y)),topology_opened(vertex,q,Y));
  Theorem pType=logic_and_left(left),qType=logic_and_left(right),pCoords=logic_and_right(left),qCoords=logic_and_right(right);
  Symbol cases=term(boolean.Or,c,unary(boolean.Not,c));Theorem alternatives=logic_from_truth(g,boolean_tautology(cases,1,&c)),branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,i?unary(boolean.Not,c):c),u=i?rp:ip,v=i?rq:iq,fixed=i?ip:rp,s=i?a:b,t=i?b:a;
    Theorem condition=logic_and_right(logic_assume(h)),coordinateEq=condition;
    if(i){
      Theorem alignment=logic_rewrite(topology_matched(logic_weaken(h,aligned),term(require_axis_aligned(topology_state),p,q)),topology_opened(require_axis_aligned(topology_state),p,q));Symbol premise=term(boolean.And,term(boolean.Or,c,d),unary(boolean.Not,c)),atoms[]={c,d};
      coordinateEq=logic_apply(logic_from_truth(h,boolean_tautology(term(boolean.Impl,premise,d),2,atoms)),topology_matched(bool_implications_conjoin(alignment,condition),premise));
    }
    Theorem fm=logic_weaken(h,i?logic_and_right(pCoords):logic_and_left(pCoords)),ss=logic_weaken(h,i?logic_and_left(typedSets):logic_and_right(typedSets)),ts=logic_weaken(h,i?logic_and_right(typedSets):logic_and_left(typedSets));
    Theorem real=logic_rewrite(topology_subset_member(fixed,t,require_real_set(topology_state),ts,fm),real_eq("real-set-membership",fixed,fixed));
    Theorem members=bool_implications_conjoin(logic_weaken(h,i?logic_and_left(pCoords):logic_and_right(pCoords)),logic_weaken(h,i?logic_and_left(qCoords):logic_and_right(qCoords)));
    Theorem scalar=bool_implications_conjoin(logic_weaken(h,i?logic_and_left(finite):logic_and_right(finite)),bool_implications_conjoin(ss,members));
    Theorem exists=topology_implication(i?"finite-horizontal-grid-refinement-any-order":"finite-vertical-grid-refinement-any-order",term(boolean.Pair,u,v),term(boolean.Pair,s,term(boolean.Pair,fixed,t)),bool_implications_conjoin(scalar,bool_implications_conjoin(real,fm)));
    Symbol w=fol_witness(get_thm(exists)->y,true);Theorem at=fol_exists_eliminate(exists),contained=logic_and_left(at),detail=logic_and_right(at),ends=logic_and_left(detail),edges=logic_and_right(detail);
    Theorem traceEq=topology_axis_trace_selected(p,q,!i,condition);
    contained=logic_eq_rewrite(contained,topology_guarded_argument(inside,logic_eq_symmetry(traceEq),w,true));contained=topology_matched(contained,term(inside,w,trace));
    Theorem first=topology_equal_chain(logic_and_left(ends),topology_exact_under(h,complex_equation(topology_state,"cpx-pair-roundtrip",p,p)));
    first=topology_equal_chain(first,complex_fixed(p,logic_weaken(h,pType)));
    Theorem last=topology_equal_chain(logic_and_right(ends),topology_guarded_argument(pair,coordinateEq,v,i));
    last=topology_equal_chain(last,topology_exact_under(h,complex_equation(topology_state,"cpx-pair-roundtrip",q,q)));last=topology_equal_chain(last,complex_fixed(q,logic_weaken(h,qType)));
    Symbol edgesOp=require_walk_edges(topology_state);ThmBody edgeArgs=topology_application(get_thm(edges)->y,edgesOp);
    Theorem gridEq=grid_edge_coordinates(context.Bvar0,ctx_lift(Y));
    gridEq=topology_chain(fol_equal(edgeArgs.y,get_thm(gridEq)->out),gridEq);
    edges=logic_rewrite(edges,proof_congruence(edgesOp,proof_refl(w),gridEq));
    Theorem facts=bool_implications_conjoin(contained,bool_implications_conjoin(bool_implications_conjoin(first,last),edges));
    branches[i]=fol_exists_intro(result,w,facts);
  }
  Theorem answer=walk_finish("finite-axis-grid-refinement",logic_or_cases(alternatives,branches[0],branches[1]));
  for(int i=8;i>=0;--i)fol_fold_end(more+i);
  walk_edge_end(folds,coordinates,axis,walk,edgefolds);return answer;
}
