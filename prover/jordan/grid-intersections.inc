/* Lift scalar adjacent-span geometry through the complex coordinate interface. */
static void grid_geometry_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold grid[5]) {
  topology_axis_scopes(folds,coordinates,axis);
  Symbol ops[]={require_grid_edge(topology_state),require_grid_vertex(topology_state),require_grid_neighbor(topology_state),require_next_coordinate(topology_state),require_curve_image(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(grid+i,ops[i]);}
}
static void grid_geometry_end(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold grid[5]) {
  for(int i=4;i>=0;--i)fol_fold_end(grid+i);
  topology_axis_end(folds,coordinates,axis);
}
static Theorem grid_oriented_trace(bool vertical) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-distinct"));
  require_topology_theorem(topology_state,jordan_challenge(vertical?"vertical-segment-coordinates":"horizontal-segment-coordinates"));
  FolFold folds[12],coordinates[8],axis[3],grid[5];grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol edge=require_grid_edge(topology_state),trace=require_axis_trace(topology_state),curve=require_axis_curve(topology_state),image=require_curve_image(topology_state),neighbor=require_grid_neighbor(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),fixed=vertical?re:im,moving=vertical?im:re;
  Symbol e=unary(boolean.P0,X),w=unary(boolean.P1,X),p=unary(boolean.P0,e),q=unary(boolean.P1,e),rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),c=eq_value(rp,rq),direction=eq_value(unary(fixed,p),unary(fixed,q)),g=term(boolean.And,term(edge,e,Y),term(boolean.And,direction,set_in(w,term(trace,p,q))));
  Theorem given=logic_assume(g),rest=logic_and_right(given),dir=logic_and_left(rest),alternatives=logic_and_right(logic_rewrite(logic_and_left(given),topology_opened(edge,e,Y)));
  ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y},pair=term(boolean.Pair,unary(moving,p),unary(moving,q)),set=unary(vertical?boolean.P1:boolean.P0,Y),target=term(neighbor,pair,set);Theorem cases[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]);Theorem selected=logic_and_right(logic_assume(h)),adjacent=logic_and_right(logic_and_right(selected));
    if((i==0)==vertical)cases[i]=topology_matched(adjacent,target);
    else {
      Theorem denied=topology_implication("grid-neighbor-distinct",term(boolean.Pair,unary(fixed,p),unary(fixed,q)),unary(vertical?boolean.P0:boolean.P1,Y),adjacent);
      cases[i]=logic_contradiction(logic_weaken(h,dir),denied,target);
    }
  }
  Theorem adjacent=logic_or_cases(alternatives,cases[0],cases[1]);
  Theorem condition=vertical?dir:topology_implication("grid-neighbor-distinct",pair,set,adjacent);
  condition=topology_matched(condition,vertical?c:unary(boolean.Not,c));
  Symbol v=term(require_vertical_segment(topology_state),term(boolean.Pair,ip,iq),rp),h=term(require_horizontal_segment(topology_state),term(boolean.Pair,rp,rq),ip);
  Theorem chosen=topology_equal_chain(topology_exact_under(g,topology_opened(curve,p,q)),bool_implication_transitive(condition,topology_paste_selection(c,v,h,vertical)));
  Theorem traceEq=topology_equal_chain(topology_exact_under(g,topology_opened(trace,p,q)),fol_object_congruence(chosen,unary(image,context.Bvar0))),transport=topology_guarded_argument(sets.In,traceEq,w,true);
  Theorem member=logic_eq_rewrite(topology_matched(logic_and_right(rest),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem bounds=topology_implication(vertical?"vertical-segment-coordinates":"horizontal-segment-coordinates",pair,term(boolean.Pair,unary(fixed,p),w),member);
  Theorem same=topology_equal_chain(logic_and_left(bounds),topology_exact_under(g,complex_coordinate_normalized(topology_state,!vertical,p)));
  Theorem result=bool_implications_conjoin(adjacent,bool_implications_conjoin(same,logic_and_right(bounds)));
  grid_geometry_end(folds,coordinates,axis,grid);return result;
}
static Theorem grid_vertical_trace(void){return grid_oriented_trace(true);}
static Theorem grid_horizontal_trace(void){return grid_oriented_trace(false);}
static Theorem grid_parallel_intersection(bool vertical) {
  const char *oriented=vertical?"grid-vertical-trace":"grid-horizontal-trace";
  const char *deps[]={oriented,"grid-neighbor-overlap","grid-edge-vertices","axis-trace-complex","grid-edge-vertex-endpoint","complex-coordinate-equality"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5];grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol edge=require_grid_edge(topology_state),vertex=require_grid_vertex(topology_state),trace=require_axis_trace(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),fixed=vertical?re:im,moving=vertical?im:re,complexes=require_complex_set(topology_state);
  Symbol es[]={unary(boolean.P0,X),unary(boolean.P1,X)},s=unary(boolean.P0,Y),w=unary(boolean.P1,Y),points[2][2],images[2],movingPairs[2];
  for(unsigned i=0;i<2;++i){for(unsigned j=0;j<2;++j)points[i][j]=unary(j?boolean.P1:boolean.P0,es[i]);images[i]=term(trace,points[i][0],points[i][1]);movingPairs[i]=term(boolean.Pair,unary(moving,points[i][0]),unary(moving,points[i][1]));}
  Symbol dir[2];for(unsigned i=0;i<2;++i)dir[i]=eq_value(unary(fixed,points[i][0]),unary(fixed,points[i][1]));
  Symbol g=term(boolean.And,term(boolean.And,term(edge,es[0],s),term(edge,es[1],s)),term(boolean.And,term(boolean.And,dir[0],dir[1]),term(boolean.And,set_in(w,images[0]),set_in(w,images[1]))));
  Symbol matches[2];for(unsigned i=0;i<2;++i)matches[i]=term(boolean.And,eq_value(points[0][0],points[1][i]),eq_value(points[0][1],points[1][1-i]));
  Symbol matching=term(boolean.Or,matches[0],matches[1]),endpoints=term(boolean.And,term(boolean.Or,eq_value(w,points[0][0]),eq_value(w,points[0][1])),term(boolean.Or,eq_value(w,points[1][0]),eq_value(w,points[1][1])));
  Theorem given=logic_assume(g),edges=logic_and_left(given),rest=logic_and_right(given),dirs=logic_and_left(rest),members=logic_and_right(rest);
  Theorem edgeFacts[]={logic_and_left(edges),logic_and_right(edges)},dirFacts[]={logic_and_left(dirs),logic_and_right(dirs)},memberFacts[]={logic_and_left(members),logic_and_right(members)},data[2],typed[2][2],vertexParts[2][2];
  for(unsigned i=0;i<2;++i) {
    data[i]=topology_implication(oriented,term(boolean.Pair,es[i],w),s,bool_implications_conjoin(edgeFacts[i],bool_implications_conjoin(dirFacts[i],memberFacts[i])));
    Theorem vertices=topology_implication("grid-edge-vertices",es[i],s,edgeFacts[i]);
    for(unsigned j=0;j<2;++j){vertexParts[i][j]=logic_rewrite(j?logic_and_right(vertices):logic_and_left(vertices),topology_opened(vertex,points[i][j],s));typed[i][j]=logic_and_left(vertexParts[i][j]);}
  }
  Theorem fixedEq[2],ranges[2];for(unsigned i=0;i<2;++i){fixedEq[i]=logic_and_left(logic_and_right(data[i]));ranges[i]=logic_and_right(logic_and_right(data[i]));}
  Symbol coordinateSet=unary(vertical?boolean.P1:boolean.P0,s);
  Theorem overlap=topology_implication("grid-neighbor-overlap",term(boolean.Pair,movingPairs[0],movingPairs[1]),term(boolean.Pair,coordinateSet,unary(moving,w)),bool_implications_conjoin(bool_implications_conjoin(logic_and_left(data[0]),logic_and_left(data[1])),bool_implications_conjoin(ranges[0],ranges[1])));
  Symbol scalarMatches[2];for(unsigned i=0;i<2;++i)scalarMatches[i]=term(boolean.And,eq_value(unary(moving,points[0][0]),unary(moving,points[1][i])),eq_value(unary(moving,points[0][1]),unary(moving,points[1][1-i])));
  Symbol scalarMatching=term(boolean.Or,scalarMatches[0],scalarMatches[1]),scalarEndpoints=term(boolean.And,term(boolean.Or,eq_value(unary(moving,w),unary(moving,points[0][0])),eq_value(unary(moving,w),unary(moving,points[0][1]))),term(boolean.Or,eq_value(unary(moving,w),unary(moving,points[1][0])),eq_value(unary(moving,w),unary(moving,points[1][1]))));
  overlap=topology_matched(overlap,term(boolean.Or,scalarMatching,scalarEndpoints));Theorem branches[2];
  Symbol h=term(boolean.And,g,scalarMatching);Theorem cases[2];
  Theorem common=topology_equal_chain(logic_eq_symmetry(fixedEq[0]),fixedEq[1]);
  for(unsigned i=0;i<2;++i) {
    Symbol k=term(boolean.And,h,scalarMatches[i]);Theorem equalities=logic_and_right(logic_assume(k)),equal[2];
    for(unsigned j=0;j<2;++j) {
      unsigned t=j?1-i:i;Theorem stationary=logic_weaken(k,common);
      if(j)stationary=topology_equal_chain(logic_eq_symmetry(logic_weaken(k,dirFacts[0])),stationary);
      if(t)stationary=topology_equal_chain(stationary,logic_weaken(k,dirFacts[1]));
      Theorem variable=j?logic_and_right(equalities):logic_and_left(equalities);
      Theorem coordinatesEqual=vertical?bool_implications_conjoin(stationary,variable):bool_implications_conjoin(variable,stationary);
      equal[j]=topology_implication("complex-coordinate-equality",points[0][j],points[1][t],bool_implications_conjoin(bool_implications_conjoin(logic_weaken(k,typed[0][j]),logic_weaken(k,typed[1][t])),coordinatesEqual));
    }
    cases[i]=logic_or_intro(bool_implications_conjoin(equal[0],equal[1]),matches[1-i],i!=0);
  }
  branches[0]=logic_or_intro(logic_or_cases(logic_and_right(logic_assume(h)),cases[0],cases[1]),endpoints,false);
  h=term(boolean.And,g,scalarEndpoints);Theorem alternatives=logic_and_left(logic_and_right(logic_assume(h)));Symbol choices[2];
  for(unsigned i=0;i<2;++i) {
    choices[i]=eq_value(unary(moving,w),unary(moving,points[0][i]));Symbol k=term(boolean.And,h,choices[i]);
    Theorem coordinateMembers=logic_and_right(vertexParts[0][i]),member=vertical?logic_and_right(coordinateMembers):logic_and_left(coordinateMembers),eq=logic_and_right(logic_assume(k));
    Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(eq),coordinateSet,false);
    cases[i]=logic_eq_rewrite(topology_matched(logic_weaken(k,member),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  }
  Theorem movingMember=logic_or_cases(topology_matched(alternatives,term(boolean.Or,choices[0],choices[1])),cases[0],cases[1]);
  Theorem coordinateMembers=logic_and_right(vertexParts[0][0]),stationaryMember=vertical?logic_and_left(coordinateMembers):logic_and_right(coordinateMembers);
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(h,fixedEq[0])),unary(vertical?boolean.P0:boolean.P1,s),false);
  stationaryMember=logic_eq_rewrite(topology_matched(logic_weaken(h,stationaryMember),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem subset=topology_matched(logic_from_truth(h,topology_truth("axis-trace-complex",points[0][0],points[0][1])),set_subset(images[0],complexes));
  Theorem wtype=topology_subset_member(w,images[0],complexes,subset,topology_matched(logic_weaken(h,memberFacts[0]),set_in(w,images[0])));
  Theorem bothCoordinates=vertical?bool_implications_conjoin(stationaryMember,movingMember):bool_implications_conjoin(movingMember,stationaryMember),def=topology_opened(vertex,w,s);
  Theorem isVertex=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(wtype,bothCoordinates),get_thm(def)->f),def),at[2];
  for(unsigned i=0;i<2;++i)at[i]=topology_implication("grid-edge-vertex-endpoint",term(boolean.Pair,es[i],w),s,bool_implications_conjoin(logic_weaken(h,edgeFacts[i]),bool_implications_conjoin(isVertex,logic_weaken(h,memberFacts[i]))));
  branches[1]=logic_or_intro(topology_matched(bool_implications_conjoin(at[0],at[1]),endpoints),matching,true);
  Theorem result=logic_or_cases(overlap,branches[0],branches[1]);grid_geometry_end(folds,coordinates,axis,grid);return result;
}
static Theorem grid_vertical_intersection(void){return grid_parallel_intersection(true);}
static Theorem grid_horizontal_intersection(void){return grid_parallel_intersection(false);}
static Theorem grid_edge_intersection(void) {
  const char *deps[]={"grid-edge-orientation","grid-transverse-intersection","grid-vertical-intersection","grid-horizontal-intersection"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5];grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol edge=require_grid_edge(topology_state),trace=require_axis_trace(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),es[]={unary(boolean.P0,X),unary(boolean.P1,X)},s=unary(boolean.P0,Y),w=unary(boolean.P1,Y),p[2],q[2],images[2],choices[2][2];
  for(unsigned i=0;i<2;++i){p[i]=unary(boolean.P0,es[i]);q[i]=unary(boolean.P1,es[i]);images[i]=term(trace,p[i],q[i]);Symbol c=eq_value(unary(re,p[i]),unary(re,q[i])),d=eq_value(unary(im,p[i]),unary(im,q[i]));choices[i][0]=term(boolean.And,c,unary(boolean.Not,d));choices[i][1]=term(boolean.And,unary(boolean.Not,c),d);}
  Symbol g=term(boolean.And,term(boolean.And,term(edge,es[0],s),term(edge,es[1],s)),term(boolean.And,set_in(w,images[0]),set_in(w,images[1])));
  Symbol matching=term(boolean.Or,term(boolean.And,eq_value(p[0],p[1]),eq_value(q[0],q[1])),term(boolean.And,eq_value(p[0],q[1]),eq_value(q[0],p[1]))),at[]={term(boolean.Or,eq_value(w,p[0]),eq_value(w,q[0])),term(boolean.Or,eq_value(w,p[1]),eq_value(w,q[1]))},endpoints=term(boolean.And,at[0],at[1]),target=term(boolean.Or,matching,endpoints);
  Theorem given=logic_assume(g),edges=logic_and_left(given),members=logic_and_right(given),orientation[2],branches[2];
  for(unsigned i=0;i<2;++i)orientation[i]=topology_matched(topology_implication("grid-edge-orientation",es[i],s,i?logic_and_right(edges):logic_and_left(edges)),term(boolean.Or,choices[i][0],choices[i][1]));
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[0][i]);Theorem cases[2];
    for(unsigned j=0;j<2;++j) {
      Symbol k=term(boolean.And,h,choices[1][j]);Theorem first=logic_and_right(logic_assume(h)),second=logic_and_right(logic_assume(k));
      Theorem d0=logic_weaken(k,i?logic_and_right(first):logic_and_left(first)),d1=j?logic_and_right(second):logic_and_left(second);
      Theorem ep=logic_weaken(k,edges),mp=logic_weaken(k,members);
      if(i==j)cases[j]=topology_implication(i?"grid-horizontal-intersection":"grid-vertical-intersection",X,Y,bool_implications_conjoin(ep,bool_implications_conjoin(bool_implications_conjoin(d0,d1),mp)));
      else {
        Symbol input=i?term(boolean.Pair,es[1],es[0]):X;
        if(i){ep=bool_implications_conjoin(logic_and_right(ep),logic_and_left(ep));mp=bool_implications_conjoin(logic_and_right(mp),logic_and_left(mp));}
        Theorem directions=i?bool_implications_conjoin(d1,d0):bool_implications_conjoin(d0,d1);
        Theorem result=topology_implication("grid-transverse-intersection",input,Y,bool_implications_conjoin(ep,bool_implications_conjoin(directions,mp)));
        if(i)result=bool_implications_conjoin(logic_and_right(result),logic_and_left(result));
        cases[j]=logic_or_intro(topology_matched(result,endpoints),matching,true);
      }
      cases[j]=topology_matched(cases[j],target);
    }
    branches[i]=logic_or_cases(logic_weaken(h,orientation[1]),cases[0],cases[1]);
  }
  Theorem result=logic_or_cases(orientation[0],branches[0],branches[1]);grid_geometry_end(folds,coordinates,axis,grid);return result;
}
