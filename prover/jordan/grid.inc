/* Coordinate adjacency is set-theoretic; finiteness will only be required
   when constructing a finite refinement, not for these local facts. */
static void grid_scopes(FolFold opens[4],FolFold folds[3]) {
  open_scopes(opens);Symbol ops[]={require_next_coordinate(topology_state),require_grid_neighbor(topology_state),require_grid_edge(topology_state)};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static void grid_end(FolFold opens[4],FolFold folds[3]) {
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  close_open_scopes(opens);
}
static Theorem grid_neighbor_symmetric(void) {
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),swap=term(boolean.Pair,b,a),pair=term(boolean.Pair,a,b);
  Theorem left=topology_opened(neighbor,X,Y),right=topology_opened(neighbor,swap,Y);ThmBody args=topology_application(get_thm(left)->f,boolean.Or),other=topology_application(get_thm(right)->f,boolean.Or);
  Theorem canonical=topology_chain(topology_opened(next,pair,Y),proof_symm(topology_opened(next,X,Y)));
  Theorem result=topology_chain(right,proof_congruence(boolean.Or,fol_equal(other.x,args.y),topology_chain(fol_equal(other.y,get_thm(canonical)->out),canonical)));
  result=topology_chain(topology_chain(result,bool_or_commutative(args.y,args.x)),proof_symm(left));
  result=eq_introduce(proof_symm(result));grid_end(opens,folds);return result;
}
static Theorem next_coordinate_interval(void) {
  require_topology_theorem(topology_state,jordan_challenge("interval-membership"));require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol next=require_next_coordinate(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),s=unary(boolean.P0,Y),x=unary(boolean.P1,Y);
  Symbol g=term(boolean.And,term(next,X,s),term(boolean.And,set_in(x,s),set_in(x,term(require_real_interval(topology_state),a,b))));
  Theorem parts=logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(next,X,s)),types=logic_and_left(parts),all=logic_and_right(logic_and_right(logic_and_right(parts))),rest=logic_and_right(logic_assume(g));
  Theorem absent=logic_apply(fol_all_eliminate(all,x),logic_and_left(rest));
  Theorem bounds=logic_rewrite(logic_and_right(rest),topology_interval_member(x,a,b));
  Symbol l=term(le,x,a),r=term(le,b,x),atoms[]={l,r};
  Theorem law=proof_diagonal_congruence(boolean.Not,proof_congruence(boolean.And,topology_opened(lt,a,x),topology_opened(lt,x,b)));
  law=topology_chain(law,boolean_equation(get_thm(law)->f,term(boolean.Or,l,r),2,atoms));
  Theorem alternatives=logic_rewrite(topology_matched(absent,get_thm(law)->out),law),branches[2];
  Symbol ends[]={a,b},conditions[]={l,r};
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,conditions[i]);Theorem selected=logic_and_right(logic_assume(h));
    Theorem weak=logic_weaken(h,i?logic_and_right(logic_and_right(bounds)):logic_and_left(logic_and_right(bounds)));
    Theorem same=logic_rewrite(i?bool_implications_conjoin(weak,selected):bool_implications_conjoin(selected,weak),real_eq("real-le-antisymmetric",x,ends[i]));
    Theorem fixedX=real_fixed(x,logic_weaken(h,logic_and_left(bounds))),fixedEnd=real_fixed(ends[i],logic_weaken(h,i?logic_and_right(types):logic_and_left(types)));
    same=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(fixedX),same),fixedEnd);
    branches[i]=logic_or_intro(same,eq_value(x,ends[1-i]),i!=0);
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);grid_end(opens,folds);return result;
}
static Theorem grid_edge_aligned(void) {
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol edge=require_grid_edge(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),g=term(edge,X,Y);
  Theorem parts=logic_and_right(logic_rewrite(logic_assume(g),topology_opened(edge,X,Y)));ThmBody disj=topology_application(get_thm(parts)->y,boolean.Or),first=topology_application(disj.x,boolean.And),second=topology_application(disj.y,boolean.And);
  Symbol target=term(boolean.Or,first.x,second.x),atoms[]={first.x,first.y,second.x,second.y};
  Theorem result=logic_apply(logic_from_truth(g,boolean_tautology(term(boolean.Impl,get_thm(parts)->y,target),4,atoms)),parts);
  Theorem def=topology_opened(require_axis_aligned(topology_state),a,b);result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  grid_end(opens,folds);return result;
}

static Theorem grid_neighbor_members(void) {
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),pairs[]={X,term(boolean.Pair,b,a)},g=term(neighbor,X,Y);
  Theorem alternatives=logic_rewrite(logic_assume(g),topology_opened(neighbor,X,Y)),branches[2];
  ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y};
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]);
    Theorem parts=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),term(next,pairs[i],Y)),topology_opened(next,pairs[i],Y));
    Theorem types=logic_and_left(parts),members=logic_and_left(logic_and_right(parts));
    if(i) {
      types=bool_implications_conjoin(logic_and_right(types),logic_and_left(types));
      members=bool_implications_conjoin(logic_and_right(members),logic_and_left(members));
    }
    branches[i]=bool_implications_conjoin(types,members);
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);grid_end(opens,folds);return result;
}
static Theorem grid_neighbor_interval(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-interval"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),s=unary(boolean.P0,Y),x=unary(boolean.P1,Y);
  Symbol g=term(boolean.And,term(neighbor,X,s),term(boolean.And,set_in(x,s),set_in(x,term(require_real_interval(topology_state),a,b)))),target=term(boolean.Or,eq_value(x,a),eq_value(x,b));
  Theorem alternatives=logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(neighbor,X,s)),rest=logic_and_right(logic_assume(g));
  ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y};Theorem branches[2];
  Symbol h=term(boolean.And,g,choices[0]);
  branches[0]=topology_implication("next-coordinate-interval",X,Y,bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,rest)));
  h=term(boolean.And,g,choices[1]);Symbol swap=term(boolean.Pair,b,a);
  Theorem reverse=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),term(next,swap,s)),topology_opened(next,swap,s));
  Theorem strict=logic_and_left(logic_and_right(logic_and_right(reverse)));
  Theorem bounds=logic_and_right(logic_rewrite(logic_weaken(h,logic_and_right(rest)),topology_interval_member(x,a,b)));
  Theorem ab=topology_transitive(a,x,b,logic_and_left(bounds),logic_and_right(bounds));
  branches[1]=logic_contradiction(ab,logic_rewrite(topology_matched(strict,term(require_real_less(topology_state),b,a)),topology_opened(require_real_less(topology_state),b,a)),target);
  Theorem result=logic_or_cases(alternatives,topology_matched(branches[0],target),branches[1]);grid_end(opens,folds);return result;
}
static Theorem grid_edge_vertices(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-members"));
  FolFold opens[4],folds[3],vertexFold;grid_scopes(opens,folds);
  Symbol edge=require_grid_edge(topology_state),vertex=require_grid_vertex(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state);
  fol_fold_begin(&vertexFold,vertex);
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),g=term(edge,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(edge,X,Y)),types=logic_and_left(parts),alternatives=logic_and_right(parts);
  ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y};Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]),coordinate=i?re:im,set=i?a:b;
    Theorem selected=logic_and_right(logic_assume(h)),same=logic_and_left(selected),rest=logic_and_right(selected),shared=logic_and_left(rest);
    Theorem adjacent=topology_implication("grid-neighbor-members",term(boolean.Pair,unary(coordinate,p),unary(coordinate,q)),set,logic_and_right(rest));
    Theorem varying=logic_and_right(adjacent),other=logic_eq_rewrite(shared,topology_guarded_argument(sets.In,same,i?b:a,false)),ends[2];
    for(unsigned j=0;j<2;++j) {
      Theorem fixed=j?other:shared,moving=j?logic_and_right(varying):logic_and_left(varying);
      Theorem xy=i?bool_implications_conjoin(moving,fixed):bool_implications_conjoin(fixed,moving);
      Theorem typed=logic_weaken(h,j?logic_and_right(types):logic_and_left(types));
      Theorem def=topology_opened(vertex,j?q:p,Y);
      ends[j]=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,xy),get_thm(def)->f),def);
    }
    branches[i]=bool_implications_conjoin(ends[0],ends[1]);
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);fol_fold_end(&vertexFold);grid_end(opens,folds);return result;
}

static Theorem grid_neighbor_span(void) {
  const char *deps[]={"grid-neighbor-interval","grid-neighbor-members","grid-neighbor-symmetric"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *realDeps[]={"real-le-linear","real-le-min","real-min-comm","real-max-comm"};
  for(unsigned i=0;i<4;++i)require_real_theorem(topology_state,real_challenge(realDeps[i]));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),s=unary(boolean.P0,Y),x=unary(boolean.P1,Y),neighbor=require_grid_neighbor(topology_state),interval=require_real_interval(topology_state),min=require_real_min(topology_state),max=require_real_max(topology_state),le=require_real_le(topology_state),lo=term(min,a,b),hi=term(max,a,b);
  Symbol g=term(boolean.And,term(neighbor,X,s),term(boolean.And,set_in(x,s),set_in(x,term(interval,lo,hi))));
  Theorem adjacent=logic_and_left(logic_assume(g)),rest=logic_and_right(logic_assume(g));
  Theorem types=logic_and_left(topology_implication("grid-neighbor-members",X,s,adjacent));
  Theorem alternatives=logic_from_truth(g,real_truth(topology_state,"real-le-linear",a,b)),branches[2];
  Symbol orders[]={term(le,a,b),term(le,b,a)};
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,orders[i]),low=i?b:a,high=i?a:b;
    Theorem order=logic_and_right(logic_assume(h));
    Theorem minEq=logic_rewrite(order,real_eq("real-le-min",low,high));
    Theorem maxEq=logic_rewrite(order,topology_opened(le,low,high));
    minEq=topology_equal_chain(minEq,real_fixed(low,logic_weaken(h,i?logic_and_right(types):logic_and_left(types))));
    maxEq=topology_equal_chain(maxEq,real_fixed(high,logic_weaken(h,i?logic_and_left(types):logic_and_right(types))));
    if(i){minEq=topology_equal_chain(topology_exact_under(h,real_eq("real-min-comm",a,b)),minEq);maxEq=topology_equal_chain(topology_exact_under(h,real_eq("real-max-comm",a,b)),maxEq);}
    Theorem span=topology_equal_chain(topology_guarded_argument(interval,minEq,hi,false),topology_guarded_argument(interval,maxEq,low,true));
    Theorem transport=topology_guarded_argument(sets.In,span,x,true);
    Theorem member=logic_eq_rewrite(topology_matched(logic_weaken(h,logic_and_right(rest)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
    Theorem neighbors=logic_weaken(h,adjacent);Symbol endpoints=i?term(boolean.Pair,b,a):X;
    if(i)neighbors=logic_rewrite(neighbors,topology_exact_truth(topology_truth("grid-neighbor-symmetric",X,s)));
    Theorem premise=bool_implications_conjoin(neighbors,bool_implications_conjoin(logic_weaken(h,logic_and_left(rest)),member));
    branches[i]=topology_implication("grid-neighbor-interval",endpoints,Y,premise);
    if(i)branches[i]=logic_rewrite(topology_matched(branches[i],term(boolean.Or,eq_value(x,b),eq_value(x,a))),bool_or_commutative(eq_value(x,b),eq_value(x,a)));
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);grid_end(opens,folds);return result;
}
static Theorem grid_neighbor_distinct(void) {
  require_real_theorem(topology_state,real_challenge("real-max-idempotent"));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),g=term(neighbor,X,Y),same=eq_value(a,b);
  Theorem alternatives=logic_rewrite(logic_assume(g),topology_opened(neighbor,X,Y));
  ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y},pairs[]={X,term(boolean.Pair,b,a)};Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]),k=term(boolean.And,h,same),low=i?b:a,high=i?a:b;
    Theorem parts=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),term(next,pairs[i],Y)),topology_opened(next,pairs[i],Y));
    Theorem strict=logic_and_left(logic_and_right(logic_and_right(parts)));
    Theorem denied=logic_rewrite(topology_matched(logic_weaken(k,strict),term(lt,low,high)),topology_opened(lt,low,high));
    Theorem equal=logic_and_right(logic_assume(k));if(i)equal=logic_eq_symmetry(equal);
    Theorem positive=logic_eq_rewrite(logic_from_truth(k,le_reflexive(low)),topology_guarded_argument(le,equal,low,false));
    branches[i]=topology_negate_after_contradiction(logic_contradiction(positive,denied,boolean.False));
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);grid_end(opens,folds);return result;
}

static Theorem grid_edge_vertex_endpoint(void) {
  const char *deps[]={"grid-neighbor-distinct","grid-neighbor-span","vertical-segment-coordinates","horizontal-segment-coordinates","complex-coordinate-equality"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-roundtrip"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  FolFold folds[12],coordinate[8],axis[3],grid[5];topology_axis_scopes(folds,coordinate,axis);
  Symbol edge=require_grid_edge(topology_state),vertex=require_grid_vertex(topology_state),neighbor=require_grid_neighbor(topology_state),ops[]={edge,vertex,neighbor,require_curve_image(topology_state),require_next_coordinate(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(grid+i,ops[i]);}
  Symbol ends=unary(boolean.P0,X),w=unary(boolean.P1,X),p=unary(boolean.P0,ends),q=unary(boolean.P1,ends),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),trace=require_axis_trace(topology_state),curve=require_axis_curve(topology_state),image=require_curve_image(topology_state);
  Symbol rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),c=eq_value(rp,rq),g=term(boolean.And,term(edge,ends,Y),term(boolean.And,term(vertex,w,Y),set_in(w,term(trace,p,q))));
  Theorem parts=logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(edge,ends,Y)),types=logic_and_left(parts),alternatives=logic_and_right(parts),rest=logic_and_right(logic_assume(g));
  Theorem vertexParts=logic_rewrite(logic_and_left(rest),topology_opened(vertex,w,Y)),wtype=logic_and_left(vertexParts),coordinates=logic_and_right(vertexParts);
  ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y};Theorem branches[2];
  Symbol vertical=term(require_vertical_segment(topology_state),term(boolean.Pair,ip,iq),rp),horizontal=term(require_horizontal_segment(topology_state),term(boolean.Pair,rp,rq),ip);
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]),moving=i?re:im,first=i?rp:ip,last=i?rq:iq,stationary=i?ip:rp,set=i?a:b;
    Theorem selected=logic_and_right(logic_assume(h)),same=logic_and_left(selected),adjacent=logic_and_right(logic_and_right(selected));
    Theorem condition=i?topology_implication("grid-neighbor-distinct",term(boolean.Pair,rp,rq),a,adjacent):same;
    condition=topology_matched(condition,i?unary(boolean.Not,c):c);
    Theorem chosen=topology_equal_chain(topology_exact_under(h,topology_opened(curve,p,q)),bool_implication_transitive(condition,topology_paste_selection(c,vertical,horizontal,!i)));
    Theorem traceEq=topology_equal_chain(topology_exact_under(h,topology_opened(trace,p,q)),fol_object_congruence(chosen,unary(image,context.Bvar0)));
    Theorem transport=topology_guarded_argument(sets.In,traceEq,w,true);
    Theorem inTrace=logic_eq_rewrite(topology_matched(logic_weaken(h,logic_and_right(rest)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
    Theorem bounds=topology_implication(i?"horizontal-segment-coordinates":"vertical-segment-coordinates",term(boolean.Pair,first,last),term(boolean.Pair,stationary,w),inTrace);
    Theorem fixedEq=topology_equal_chain(logic_and_left(bounds),topology_exact_under(h,complex_coordinate_normalized(topology_state,i!=0,p)));
    Theorem member=logic_weaken(h,i?logic_and_left(coordinates):logic_and_right(coordinates));
    Theorem endpoints=topology_implication("grid-neighbor-span",term(boolean.Pair,first,last),term(boolean.Pair,set,unary(moving,w)),bool_implications_conjoin(adjacent,bool_implications_conjoin(member,logic_and_right(bounds))));
    Symbol eqs[]={eq_value(unary(moving,w),first),eq_value(unary(moving,w),last)},points[]={p,q};Theorem cases[2];
    for(unsigned j=0;j<2;++j) {
      Symbol k=term(boolean.And,h,eqs[j]);Theorem movingEq=logic_and_right(logic_assume(k)),stationaryEq=logic_weaken(k,fixedEq);
      if(j)stationaryEq=topology_equal_chain(stationaryEq,logic_weaken(k,same));
      Theorem reEq=i?movingEq:stationaryEq,imEq=i?stationaryEq:movingEq;
      Theorem pointTypes=bool_implications_conjoin(logic_weaken(k,wtype),logic_weaken(k,j?logic_and_right(types):logic_and_left(types)));
      Theorem equal=topology_implication("complex-coordinate-equality",w,points[j],bool_implications_conjoin(pointTypes,bool_implications_conjoin(reEq,imEq)));
      cases[j]=logic_or_intro(equal,eq_value(w,points[1-j]),j!=0);
    }
    branches[i]=logic_or_cases(endpoints,cases[0],cases[1]);
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);
  for(int i=4;i>=0;--i)fol_fold_end(grid+i);
  topology_axis_end(folds,coordinate,axis);return result;
}
static Theorem axis_trace_complex(void) {
  require_topology_theorem(topology_state,jordan_challenge("axis-trace-connected"));
  FolFold opens[4],fold;open_scopes(opens);fol_fold_begin(&fold,require_axis_trace(topology_state));
  Symbol trace=term(require_axis_trace(topology_state),X,Y);
  Theorem connected=logic_from_truth(boolean.True,topology_truth("axis-trace-connected",X,Y));
  Theorem result=logic_close(logic_and_left(logic_rewrite(connected,topology_opened(require_plane_connected(topology_state),trace,trace))));
  fol_fold_end(&fold);close_open_scopes(opens);return result;
}
static Theorem grid_edge_orientation(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-distinct"));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol edge=require_grid_edge(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),p=unary(boolean.P0,X),q=unary(boolean.P1,X),g=term(edge,X,Y);
  Symbol rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),c=eq_value(rp,rq),d=eq_value(ip,iq),left=term(boolean.And,c,unary(boolean.Not,d)),right=term(boolean.And,unary(boolean.Not,c),d);
  Theorem alternatives=logic_and_right(logic_rewrite(logic_assume(g),topology_opened(edge,X,Y)));ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y};Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]);Theorem selected=logic_and_right(logic_assume(h)),same=logic_and_left(selected),adjacent=logic_and_right(logic_and_right(selected));
    Theorem distinct=topology_implication("grid-neighbor-distinct",term(boolean.Pair,i?rp:ip,i?rq:iq),unary(i?boolean.P0:boolean.P1,Y),adjacent);
    Theorem both=i?bool_implications_conjoin(distinct,same):bool_implications_conjoin(same,distinct);
    branches[i]=logic_or_intro(topology_matched(both,i?right:left),i?left:right,i!=0);
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);grid_end(opens,folds);return result;
}
static Theorem grid_edge_trace_fixed(void) {
  const char *deps[]={"grid-edge-orientation","vertical-segment-coordinates","horizontal-segment-coordinates"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinate[8],axis[3],grid[3];topology_axis_scopes(folds,coordinate,axis);
  Symbol edge=require_grid_edge(topology_state),trace=require_axis_trace(topology_state),curve=require_axis_curve(topology_state),image=require_curve_image(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),ops[]={edge,image,require_grid_neighbor(topology_state)};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(grid+i,ops[i]);}
  Symbol e=unary(boolean.P0,X),w=unary(boolean.P1,X),p=unary(boolean.P0,e),q=unary(boolean.P1,e),rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),c=eq_value(rp,rq),d=eq_value(ip,iq),g=term(boolean.And,term(edge,e,Y),set_in(w,term(trace,p,q)));
  Theorem given=logic_assume(g),alternatives=topology_implication("grid-edge-orientation",e,Y,logic_and_left(given));
  Symbol choices[]={term(boolean.And,c,unary(boolean.Not,d)),term(boolean.And,unary(boolean.Not,c),d)},fixed[]={eq_value(unary(re,w),rp),eq_value(unary(im,w),ip)};
  Symbol target=term(boolean.And,term(boolean.Impl,c,fixed[0]),term(boolean.Impl,d,fixed[1]));
  alternatives=topology_matched(alternatives,term(boolean.Or,choices[0],choices[1]));
  Symbol vertical=term(require_vertical_segment(topology_state),term(boolean.Pair,ip,iq),rp),horizontal=term(require_horizontal_segment(topology_state),term(boolean.Pair,rp,rq),ip);Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]);Theorem selected=logic_and_right(logic_assume(h)),condition=logic_and_left(selected);
    Theorem chosen=topology_equal_chain(topology_exact_under(h,topology_opened(curve,p,q)),bool_implication_transitive(condition,topology_paste_selection(c,vertical,horizontal,!i)));
    Theorem traceEq=topology_equal_chain(topology_exact_under(h,topology_opened(trace,p,q)),fol_object_congruence(chosen,unary(image,context.Bvar0)));
    Theorem transport=topology_guarded_argument(sets.In,traceEq,w,true);
    Theorem member=logic_eq_rewrite(topology_matched(logic_weaken(h,logic_and_right(given)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
    Theorem bounds=topology_implication(i?"horizontal-segment-coordinates":"vertical-segment-coordinates",term(boolean.Pair,i?rp:ip,i?rq:iq),term(boolean.Pair,i?ip:rp,w),member);
    Theorem same=topology_equal_chain(logic_and_left(bounds),topology_exact_under(h,complex_coordinate_normalized(topology_state,i!=0,p)));
    Symbol atoms[]={c,d,fixed[0],fixed[1]},premise=term(boolean.And,choices[i],fixed[i]);
    branches[i]=logic_apply(logic_from_truth(h,boolean_tautology(term(boolean.Impl,premise,target),4,atoms)),topology_matched(bool_implications_conjoin(selected,same),premise));
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);
  for(int i=2;i>=0;--i)fol_fold_end(grid+i);
  topology_axis_end(folds,coordinate,axis);return result;
}
static Theorem grid_transverse_intersection(void) {
  const char *deps[]={"axis-trace-complex","grid-edge-trace-fixed","grid-edge-vertices","grid-edge-vertex-endpoint"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold opens[4],folds[3],extra[4];grid_scopes(opens,folds);
  Symbol vertex=require_grid_vertex(topology_state),trace=require_axis_trace(topology_state),edge=require_grid_edge(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),complexes=require_complex_set(topology_state);
  Symbol ops[]={vertex,trace,require_axis_curve(topology_state),require_curve_image(topology_state)};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol es[]={unary(boolean.P0,X),unary(boolean.P1,X)},s=unary(boolean.P0,Y),w=unary(boolean.P1,Y),p[2],q[2],images[2];
  for(unsigned i=0;i<2;++i){p[i]=unary(boolean.P0,es[i]);q[i]=unary(boolean.P1,es[i]);images[i]=term(trace,p[i],q[i]);}
  Symbol directions=term(boolean.And,eq_value(unary(re,p[0]),unary(re,q[0])),eq_value(unary(im,p[1]),unary(im,q[1]))),g=term(boolean.And,term(boolean.And,term(edge,es[0],s),term(edge,es[1],s)),term(boolean.And,directions,term(boolean.And,set_in(w,images[0]),set_in(w,images[1]))));
  Theorem given=logic_assume(g),edges=logic_and_left(given),rest=logic_and_right(given),dirs=logic_and_left(rest),members=logic_and_right(rest),coords[2],endpoints[2];
  Theorem edgeFacts[]={logic_and_left(edges),logic_and_right(edges)},memberFacts[]={logic_and_left(members),logic_and_right(members)};
  for(unsigned i=0;i<2;++i) {
    Theorem fixed=topology_implication("grid-edge-trace-fixed",term(boolean.Pair,es[i],w),s,bool_implications_conjoin(edgeFacts[i],memberFacts[i]));
    fixed=logic_apply(i?logic_and_right(fixed):logic_and_left(fixed),i?logic_and_right(dirs):logic_and_left(dirs));
    Theorem vertices=topology_implication("grid-edge-vertices",es[i],s,edgeFacts[i]);
    Theorem first=logic_and_right(logic_rewrite(logic_and_left(vertices),topology_opened(vertex,p[i],s)));
    Symbol coordinateSet=unary(i?boolean.P1:boolean.P0,s);
    Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(fixed),coordinateSet,false);
    coords[i]=logic_eq_rewrite(topology_matched(i?logic_and_right(first):logic_and_left(first),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  }
  Theorem subset=logic_from_truth(g,topology_truth("axis-trace-complex",p[0],q[0]));
  Theorem typed=topology_subset_member(w,images[0],complexes,topology_matched(subset,set_subset(images[0],complexes)),topology_matched(memberFacts[0],set_in(w,images[0])));
  Theorem def=topology_opened(vertex,w,s),isVertex=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,bool_implications_conjoin(coords[0],coords[1])),get_thm(def)->f),def);
  for(unsigned i=0;i<2;++i)endpoints[i]=topology_implication("grid-edge-vertex-endpoint",term(boolean.Pair,es[i],w),s,bool_implications_conjoin(edgeFacts[i],bool_implications_conjoin(isVertex,memberFacts[i])));
  Theorem result=bool_implications_conjoin(endpoints[0],endpoints[1]);
  for(int i=3;i>=0;--i)fol_fold_end(extra+i);
  grid_end(opens,folds);return result;
}
static Theorem next_coordinate_upper_bound(void) {
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol next=require_next_coordinate(topology_state),lt=require_real_less(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),s=unary(boolean.P0,Y),x=unary(boolean.P1,Y);
  Symbol g=term(boolean.And,term(next,X,s),term(boolean.And,set_in(x,s),term(lt,a,x)));
  Theorem parts=logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(next,X,s)),all=logic_and_right(logic_and_right(logic_and_right(parts))),rest=logic_and_right(logic_assume(g));
  Theorem absent=logic_apply(fol_all_eliminate(all,x),logic_and_left(rest));
  Symbol ax=term(lt,a,x),xb=term(lt,x,b),atoms[]={ax,xb},premise=term(boolean.And,unary(boolean.Not,term(boolean.And,ax,xb)),ax),conclusion=unary(boolean.Not,xb);
  Theorem denied=logic_apply(logic_from_truth(g,boolean_tautology(term(boolean.Impl,premise,conclusion),2,atoms)),topology_matched(bool_implications_conjoin(absent,logic_and_right(rest)),premise));
  Theorem result=logic_rewrite(denied,not_less(x,b));grid_end(opens,folds);return result;
}
static Theorem next_coordinate_unique(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-upper-bound"));
  require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol next=require_next_coordinate(topology_state),a=unary(boolean.P0,X),bc=unary(boolean.P1,X),b=unary(boolean.P0,bc),c=unary(boolean.P1,bc),pairs[]={term(boolean.Pair,a,b),term(boolean.Pair,a,c)},g=term(boolean.And,term(next,pairs[0],Y),term(next,pairs[1],Y));
  Theorem given=logic_assume(g),adjacent[]={logic_and_left(given),logic_and_right(given)},parts[2],orders[2];Symbol ends[]={b,c};
  for(unsigned i=0;i<2;++i)parts[i]=logic_rewrite(adjacent[i],topology_opened(next,pairs[i],Y));
  for(unsigned i=0;i<2;++i) {
    Theorem member=logic_and_right(logic_and_left(logic_and_right(parts[1-i]))),strict=logic_and_left(logic_and_right(logic_and_right(parts[1-i])));
    orders[i]=topology_implication("next-coordinate-upper-bound",pairs[i],term(boolean.Pair,Y,ends[1-i]),bool_implications_conjoin(adjacent[i],bool_implications_conjoin(member,strict)));
  }
  Theorem equal=logic_rewrite(bool_implications_conjoin(orders[0],orders[1]),real_eq("real-le-antisymmetric",b,c));
  Theorem fixedB=real_fixed(b,logic_and_right(logic_and_left(parts[0]))),fixedC=real_fixed(c,logic_and_right(logic_and_left(parts[1])));
  Theorem result=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(fixedB),equal),fixedC);grid_end(opens,folds);return result;
}
static Theorem next_coordinate_overlap(void) {
  const char *deps[]={"next-coordinate-interval","next-coordinate-unique"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *rdeps[]={"real-le-linear","real-le-transitive","real-le-antisymmetric","real-normalize"};for(unsigned i=0;i<4;++i)require_real_theorem(topology_state,real_challenge(rdeps[i]));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol next=require_next_coordinate(topology_state),interval=require_real_interval(topology_state),le=require_real_le(topology_state),es[]={unary(boolean.P0,X),unary(boolean.P1,X)},s=unary(boolean.P0,Y),w=unary(boolean.P1,Y),a[2],b[2];
  for(unsigned i=0;i<2;++i){a[i]=unary(boolean.P0,es[i]);b[i]=unary(boolean.P1,es[i]);}
  Symbol g=term(boolean.And,term(boolean.And,term(next,es[0],s),term(next,es[1],s)),term(boolean.And,set_in(w,term(interval,a[0],b[0])),set_in(w,term(interval,a[1],b[1]))));
  Symbol equalPairs=term(boolean.And,eq_value(a[0],a[1]),eq_value(b[0],b[1])),at[]={term(boolean.Or,eq_value(w,a[0]),eq_value(w,b[0])),term(boolean.Or,eq_value(w,a[1]),eq_value(w,b[1]))},endpoints=term(boolean.And,at[0],at[1]),target=term(boolean.Or,equalPairs,endpoints);
  Theorem given=logic_assume(g),both=logic_and_left(given),members=logic_and_right(given),adjacent[]={logic_and_left(both),logic_and_right(both)},parts[2],ranges[2],canonical[2];
  for(unsigned i=0;i<2;++i){
    parts[i]=logic_rewrite(adjacent[i],topology_opened(next,es[i],s));
    ranges[i]=logic_rewrite(i?logic_and_right(members):logic_and_left(members),topology_interval_member(w,a[i],b[i]));
    /* nextCoordinate reads the projections; this is not pair eta. */
    Theorem repack=topology_chain(topology_opened(next,es[i],s),proof_symm(topology_opened(next,term(boolean.Pair,a[i],b[i]),s)));
    canonical[i]=logic_rewrite(adjacent[i],repack);
  }
  Theorem alternatives=logic_from_truth(g,real_truth(topology_state,"real-le-linear",a[0],a[1])),branches[2];
  for(unsigned i=0;i<2;++i) {
    unsigned j=1-i;Symbol h=term(boolean.And,g,term(le,a[i],a[j]));
    Theorem order=logic_and_right(logic_assume(h)),upper=topology_transitive(a[j],w,b[i],logic_weaken(h,logic_and_left(logic_and_right(ranges[j]))),logic_weaken(h,logic_and_right(logic_and_right(ranges[i]))));
    Theorem typed=logic_weaken(h,logic_and_left(logic_and_left(parts[j]))),member=logic_weaken(h,logic_and_left(logic_and_left(logic_and_right(parts[j]))));
    Theorem inInterval=logic_rewrite_reverse(bool_implications_conjoin(typed,bool_implications_conjoin(order,upper)),topology_interval_member(a[j],a[i],b[i]));
    Theorem position=topology_implication("next-coordinate-interval",es[i],term(boolean.Pair,s,a[j]),bool_implications_conjoin(logic_weaken(h,adjacent[i]),bool_implications_conjoin(member,inInterval)));
    Symbol choices[]={eq_value(a[j],a[i]),eq_value(a[j],b[i])};Theorem cases[2];
    for(unsigned k=0;k<2;++k) {
      Symbol guard=term(boolean.And,h,choices[k]);Theorem same=logic_and_right(logic_assume(guard));
      if(!k) {
        Theorem transport=topology_guarded_argument(next,topology_guarded_argument(boolean.Pair,same,b[j],false),s,false);
        /* Match the projection-defined input pair before rewriting its lower endpoint. */
        Theorem other=logic_eq_rewrite(topology_matched(logic_weaken(guard,canonical[j]),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
        Theorem upperEq=topology_implication("next-coordinate-unique",term(boolean.Pair,a[i],term(boolean.Pair,b[i],b[j])),s,bool_implications_conjoin(logic_weaken(guard,canonical[i]),other));
        Theorem lowerEq=i?same:logic_eq_symmetry(same);if(i)upperEq=logic_eq_symmetry(upperEq);
        cases[k]=logic_or_intro(topology_matched(bool_implications_conjoin(lowerEq,upperEq),equalPairs),endpoints,false);
      } else {
        Theorem lower=logic_weaken(guard,logic_and_left(logic_and_right(ranges[j]))),upperW=logic_weaken(guard,logic_and_right(logic_and_right(ranges[i])));
        Theorem transport=topology_guarded_argument(le,same,w,false);lower=logic_eq_rewrite(topology_matched(lower,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
        Theorem equal=logic_rewrite(bool_implications_conjoin(upperW,lower),real_eq("real-le-antisymmetric",w,b[i]));
        equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(real_fixed(w,logic_weaken(guard,logic_and_left(ranges[i])))),equal),real_fixed(b[i],logic_weaken(guard,logic_and_right(logic_and_left(parts[i])))));
        Theorem first=logic_or_intro(equal,eq_value(w,a[i]),true),second=logic_or_intro(topology_equal_chain(equal,logic_eq_symmetry(same)),eq_value(w,b[j]),false);
        Theorem bothEnds=i?bool_implications_conjoin(second,first):bool_implications_conjoin(first,second);
        cases[k]=logic_or_intro(topology_matched(bothEnds,endpoints),equalPairs,true);
      }
    }
    branches[i]=logic_or_cases(topology_matched(position,term(boolean.Or,choices[0],choices[1])),cases[0],cases[1]);
  }
  Theorem result=topology_matched(logic_or_cases(alternatives,branches[0],branches[1]),target);grid_end(opens,folds);return result;
}
static Theorem grid_neighbor_ordered(void) {
  const char *deps[]={"real-le-linear","real-le-min","real-min-comm","real-max-comm","real-normalize"};for(unsigned i=0;i<5;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),min=require_real_min(topology_state),max=require_real_max(topology_state),le=require_real_le(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),lo=term(min,a,b),hi=term(max,a,b),g=term(neighbor,X,Y);
  Theorem alternatives=logic_rewrite(logic_assume(g),topology_opened(neighbor,X,Y));ThmBody disj=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={disj.x,disj.y},pairs[]={X,term(boolean.Pair,b,a)};Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]),low=i?b:a,high=i?a:b;
    Theorem adjacent=topology_matched(logic_and_right(logic_assume(h)),term(next,pairs[i],Y)),parts=logic_rewrite(adjacent,topology_opened(next,pairs[i],Y)),types=logic_and_left(parts),strict=logic_and_left(logic_and_right(logic_and_right(parts)));
    Theorem order=topology_strict_to_weak(low,high,strict),minEq=logic_rewrite(order,real_eq("real-le-min",low,high)),maxEq=logic_rewrite(order,topology_opened(le,low,high));
    minEq=topology_equal_chain(minEq,real_fixed(low,logic_and_left(types)));maxEq=topology_equal_chain(maxEq,real_fixed(high,logic_and_right(types)));
    if(i){minEq=topology_equal_chain(topology_exact_under(h,real_eq("real-min-comm",a,b)),minEq);maxEq=topology_equal_chain(topology_exact_under(h,real_eq("real-max-comm",a,b)),maxEq);}
    Theorem pairEq=topology_equal_chain(topology_guarded_argument(boolean.Pair,minEq,hi,false),topology_guarded_argument(boolean.Pair,maxEq,low,true));
    Theorem transport=topology_guarded_argument(next,logic_eq_symmetry(pairEq),Y,false);
    Theorem canonical=logic_rewrite(adjacent,topology_chain(topology_opened(next,pairs[i],Y),proof_symm(topology_opened(next,term(boolean.Pair,low,high),Y))));
    branches[i]=logic_eq_rewrite(topology_matched(canonical,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  }
  Theorem result=topology_matched(logic_or_cases(alternatives,branches[0],branches[1]),term(next,term(boolean.Pair,lo,hi),Y));grid_end(opens,folds);return result;
}
/* A small equality-only recipe: distinct points choosing from two candidates
   must match the candidates in one of the two orders. */
static Theorem distinct_endpoint_matching_schema(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],d=v[3],as[]={eq_value(a,c),eq_value(a,d)},bs[]={eq_value(b,c),eq_value(b,d)},direct=term(boolean.And,as[0],bs[1]),reverse=term(boolean.And,as[1],bs[0]),target=term(boolean.Or,direct,reverse);
  Symbol g=term(boolean.And,unary(boolean.Not,eq_value(a,b)),term(boolean.And,term(boolean.Or,as[0],as[1]),term(boolean.Or,bs[0],bs[1])));
  Theorem given=logic_assume(g),parts=logic_and_right(given),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,as[i]);Theorem cases[2];
    for(unsigned j=0;j<2;++j) {
      Symbol k=term(boolean.And,h,bs[j]);Theorem aeq=logic_weaken(k,logic_and_right(logic_assume(h))),beq=logic_and_right(logic_assume(k));
      if(i==j)cases[j]=logic_contradiction(topology_equal_chain(aeq,logic_eq_symmetry(beq)),logic_weaken(k,logic_and_left(given)),target);
      else cases[j]=logic_or_intro(bool_implications_conjoin(aeq,beq),i?direct:reverse,i!=0);
    }
    branches[i]=logic_or_cases(logic_weaken(h,logic_and_right(parts)),cases[0],cases[1]);
  }
  return logic_or_cases(logic_and_left(parts),branches[0],branches[1]);
}
static Theorem distinct_endpoint_matching(Symbol a,Symbol b,Symbol c,Symbol d,Theorem premise) {
  const ProofRecipe r={.library=true,.name="geometry distinct endpoint matching.v2",.arity=4,.derive_many=distinct_endpoint_matching_schema};
  Symbol args[]={a,b,c,d};Theorem law=proof_recipe_apply_many(&r,args);
  return bool_implication_transitive(topology_matched(premise,get_thm(law)->x),law);
}
static Theorem grid_neighbor_same_span(void) {
  const char *deps[]={"grid-neighbor-members","grid-neighbor-span","grid-neighbor-distinct"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *rd[]={"real-min-comm","real-max-comm","real-min-absorption","real-max-assoc","real-max-idempotent","real-le-linear"};for(unsigned i=0;i<6;++i)require_real_theorem(topology_state,real_challenge(rd[i]));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol neighbor=require_grid_neighbor(topology_state),min=require_real_min(topology_state),max=require_real_max(topology_state),interval=require_real_interval(topology_state),es[]={unary(boolean.P0,X),unary(boolean.P1,X)},a[2],b[2],lo[2],hi[2];
  for(unsigned i=0;i<2;++i){a[i]=unary(boolean.P0,es[i]);b[i]=unary(boolean.P1,es[i]);lo[i]=term(min,a[i],b[i]);hi[i]=term(max,a[i],b[i]);}
  Symbol g=term(boolean.And,term(boolean.And,term(neighbor,es[0],Y),term(neighbor,es[1],Y)),term(boolean.And,eq_value(lo[0],lo[1]),eq_value(hi[0],hi[1])));
  Theorem given=logic_assume(g),adjacent=logic_and_left(given),equal=logic_and_right(given),info=topology_implication("grid-neighbor-members",es[0],Y,logic_and_left(adjacent)),types=logic_and_left(info),members=logic_and_right(info);
  Theorem span=topology_equal_chain(topology_guarded_argument(interval,logic_and_left(equal),hi[0],false),topology_guarded_argument(interval,logic_and_right(equal),lo[1],true));Theorem endpoint[2];Symbol points[]={a[0],b[0]};
  for(unsigned i=0;i<2;++i) {
    Theorem lower=logic_from_truth(g,min_bound(a[0],b[0],i!=0)),upper=logic_from_truth(g,max_bound(a[0],b[0],i!=0)),real=i?logic_and_right(types):logic_and_left(types);
    Theorem member=logic_rewrite_reverse(bool_implications_conjoin(real,bool_implications_conjoin(lower,upper)),topology_interval_member(points[i],lo[0],hi[0]));
    Theorem transport=topology_guarded_argument(sets.In,span,points[i],true);
    member=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
    endpoint[i]=topology_implication("grid-neighbor-span",es[1],term(boolean.Pair,Y,points[i]),bool_implications_conjoin(logic_and_right(adjacent),bool_implications_conjoin(i?logic_and_right(members):logic_and_left(members),member)));
  }
  Theorem distinct=topology_implication("grid-neighbor-distinct",es[0],Y,logic_and_left(adjacent));
  Theorem result=distinct_endpoint_matching(a[0],b[0],a[1],b[1],bool_implications_conjoin(distinct,bool_implications_conjoin(endpoint[0],endpoint[1])));
  grid_end(opens,folds);return result;
}
static Theorem grid_neighbor_overlap(void) {
  const char *deps[]={"grid-neighbor-ordered","grid-neighbor-same-span","next-coordinate-overlap","grid-neighbor-span"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold opens[4],folds[3];grid_scopes(opens,folds);
  Symbol neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),min=require_real_min(topology_state),max=require_real_max(topology_state),interval=require_real_interval(topology_state),es[]={unary(boolean.P0,X),unary(boolean.P1,X)},s=unary(boolean.P0,Y),w=unary(boolean.P1,Y),a[2],b[2],lo[2],hi[2],ordered[2];
  for(unsigned i=0;i<2;++i){a[i]=unary(boolean.P0,es[i]);b[i]=unary(boolean.P1,es[i]);lo[i]=term(min,a[i],b[i]);hi[i]=term(max,a[i],b[i]);ordered[i]=term(boolean.Pair,lo[i],hi[i]);}
  Symbol g=term(boolean.And,term(boolean.And,term(neighbor,es[0],s),term(neighbor,es[1],s)),term(boolean.And,set_in(w,term(interval,lo[0],hi[0])),set_in(w,term(interval,lo[1],hi[1]))));
  Symbol matching=term(boolean.Or,term(boolean.And,eq_value(a[0],a[1]),eq_value(b[0],b[1])),term(boolean.And,eq_value(a[0],b[1]),eq_value(b[0],a[1]))),endpoints=term(boolean.And,term(boolean.Or,eq_value(w,a[0]),eq_value(w,b[0])),term(boolean.Or,eq_value(w,a[1]),eq_value(w,b[1])));
  Theorem given=logic_assume(g),adjacent=logic_and_left(given),members=logic_and_right(given),orderedFacts[2];
  for(unsigned i=0;i<2;++i)orderedFacts[i]=topology_implication("grid-neighbor-ordered",es[i],s,i?logic_and_right(adjacent):logic_and_left(adjacent));
  Theorem overlap=topology_implication("next-coordinate-overlap",term(boolean.Pair,ordered[0],ordered[1]),Y,bool_implications_conjoin(bool_implications_conjoin(orderedFacts[0],orderedFacts[1]),members));
  Symbol equalSpan=term(boolean.And,eq_value(lo[0],lo[1]),eq_value(hi[0],hi[1])),endSpan=term(boolean.And,term(boolean.Or,eq_value(w,lo[0]),eq_value(w,hi[0])),term(boolean.Or,eq_value(w,lo[1]),eq_value(w,hi[1])));
  overlap=topology_matched(overlap,term(boolean.Or,equalSpan,endSpan));Theorem branches[2];
  Symbol h=term(boolean.And,g,equalSpan);
  Theorem equal=topology_implication("grid-neighbor-same-span",X,s,bool_implications_conjoin(logic_weaken(h,adjacent),logic_and_right(logic_assume(h))));
  branches[0]=logic_or_intro(equal,endpoints,false);
  h=term(boolean.And,g,endSpan);Theorem choices=logic_and_left(logic_and_right(logic_assume(h)));
  Theorem info=logic_rewrite(orderedFacts[0],topology_opened(next,ordered[0],s)),coordinateMembers=logic_and_left(logic_and_right(info)),cases[2];Symbol eqs[]={eq_value(w,lo[0]),eq_value(w,hi[0])};
  for(unsigned i=0;i<2;++i) {
    Symbol k=term(boolean.And,h,eqs[i]);Theorem same=logic_and_right(logic_assume(k));
    Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(same),s,false);
    cases[i]=logic_eq_rewrite(topology_matched(logic_weaken(k,i?logic_and_right(coordinateMembers):logic_and_left(coordinateMembers)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  }
  Theorem inSet=logic_or_cases(choices,cases[0],cases[1]),at[2];
  for(unsigned i=0;i<2;++i)at[i]=topology_implication("grid-neighbor-span",es[i],Y,bool_implications_conjoin(logic_weaken(h,i?logic_and_right(adjacent):logic_and_left(adjacent)),bool_implications_conjoin(inSet,logic_weaken(h,i?logic_and_right(members):logic_and_left(members)))));
  branches[1]=logic_or_intro(topology_matched(bool_implications_conjoin(at[0],at[1]),endpoints),matching,true);
  Theorem result=logic_or_cases(overlap,branches[0],branches[1]);grid_end(opens,folds);return result;
}
