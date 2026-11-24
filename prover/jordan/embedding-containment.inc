/* A consecutive-coordinate walk gives a refinement inside its coarse segment. */
static Theorem coordinate_embedding_containment(bool vertical) {
  const char *local=vertical?"vertical-grid-edge":"horizontal-grid-edge",*localTrace=vertical?"vertical-grid-trace-containment":"horizontal-grid-trace-containment",*validName=vertical?"vertical-walk-valid":"horizontal-walk-valid",*endsName=vertical?"vertical-walk-endpoints":"horizontal-walk-endpoints",*covers=vertical?"vertical-segment-covers":"horizontal-segment-covers";
  const char *deps[]={"walk-trace-containment","coordinate-walk-vertex-bounds","map-walk-edges",local,localTrace,validName,endsName,covers};for(unsigned i=0;i<8;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edgefolds[3],extra[5],more[7];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edgefolds,extra);
  Symbol embedding=vertical?require_vertical_walk(topology_state):require_horizontal_walk(topology_state),map=require_map_walk(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),neighbor=require_grid_neighbor(topology_state),image=require_curve_image(topology_state),edge=require_grid_edge(topology_state),ops[]={embedding,map,nat,succ,neighbor,image,edge};for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);if(i==1)fol_fold_binder_begin(more+i,ops[i],2);else fol_fold_begin(more+i,ops[i]);}
  Symbol w=unary(boolean.P0,X),s=unary(boolean.P1,X),c=Y,n=topology_walk_count(w),graph=(w),apply=require_graph_apply(topology_state),start=unary(require_walk_start(topology_state),w),end=unary(require_walk_end(topology_state),w),coarse=term(boolean.Pair,start,end),segment=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),target=unary(image,term(segment,coarse,c)),interval=term(require_real_interval(topology_state),start,end),mapped=term(embedding,w,c),edges=require_walk_edges(topology_state),pair=require_complex_pair(topology_state);
  Symbol g=term(boolean.And,term(require_coordinate_walk(topology_state),w,s),unary(require_real(topology_state),c));
  Theorem given=logic_assume(g),cw=logic_and_left(given),fixedReal=logic_and_right(given),parts=logic_rewrite(cw,topology_opened(require_coordinate_walk(topology_state),w,s));
  Theorem valid=logic_and_left(parts),natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(w))),oldEdges=logic_and_right(logic_and_right(logic_and_right(parts))),nextEq=topology_walk_next_as_successor(n,natural);
  Theorem newValid=topology_implication(validName,w,c,natural),newNatural=logic_and_left(fol_rewrite(newValid,topology_walk_structure(mapped)));
  Theorem zero=topology_natural_zero_successor(n,natural),startInside=topology_implication("coordinate-walk-vertex-bounds",X,boolean.False,bool_implications_conjoin(cw,zero));
  startInside=logic_rewrite_reverse(startInside,proof_congruence(sets.In,topology_opened(require_walk_start(topology_state),w,w),proof_refl(interval)));
  Theorem startMember=topology_implication(covers,coarse,term(boolean.Pair,c,start),startInside),ends=topology_implication(endsName,w,c,natural);
  startMember=logic_eq_rewrite(startMember,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_left(ends)),target,false));
  Symbol predicate=set_subset(term(require_axis_trace(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(target));
  Theorem definition=topology_opened(embedding,w,c);ThmBody mapping=topology_application(get_thm(definition)->f,map);
  Theorem law=topology_truth("map-walk-edges",term(boolean.Pair,w,mapping.y),predicate);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(arrow.x,boolean.And),source=topology_application(premise.y,edges);
  Theorem sourceDef=topology_opened(edges,source.x,source.y);Symbol every=get_thm(sourceDef)->f,k=fol_witness(every,false),kn=unary(require_natural_successor(topology_state),k);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem member=logic_and_right(logic_assume(h)),natn=logic_weaken(h,natural);member=topology_matched(member,set_in(k,n));
  Theorem indices[2];indices[0]=topology_walk_successor_member(n,k,natn,logic_or_intro(member,eq_value(k,n),false));indices[1]=topology_walk_next_member(n,k,natn,member);
  ThmBody old=topology_application(get_thm(oldEdges)->y,edges);Theorem oldAll=logic_rewrite(logic_weaken(h,oldEdges),topology_opened(edges,old.x,old.y));
  Theorem adjacent=logic_apply(fol_all_eliminate(oldAll,k),member);
  Symbol a=term(apply,graph,k),b=term(apply,graph,kn),ab=term(boolean.Pair,a,b),points[2],values[]={a,b},indexValues[]={k,kn};Theorem bound[2],stationary[2],varying[2];
  Theorem nextDef=topology_opened(require_next_coordinate(topology_state),ab,s),types=logic_and_left(logic_rewrite(topology_matched(adjacent,get_thm(nextDef)->out),nextDef));
  for(unsigned i=0;i<2;++i){
    indices[i]=logic_eq_rewrite(indices[i],topology_guarded_argument(sets.In,logic_weaken(h,nextEq),indexValues[i],true));
    bound[i]=topology_implication("coordinate-walk-vertex-bounds",X,indexValues[i],bool_implications_conjoin(logic_weaken(h,cw),indices[i]));
    Symbol x=vertical?c:values[i],y=vertical?values[i]:c;points[i]=term(pair,x,y);
    varying[i]=topology_equal_chain(topology_exact_under(h,complex_equation(topology_state,vertical?"cpx-pair-imag":"cpx-pair-real",x,y)),real_fixed(values[i],i?logic_and_right(types):logic_and_left(types)));
    bound[i]=logic_eq_rewrite(bound[i],topology_guarded_argument(sets.In,logic_eq_symmetry(varying[i]),interval,false));
    stationary[i]=topology_equal_chain(topology_exact_under(h,complex_equation(topology_state,vertical?"cpx-pair-real":"cpx-pair-imag",x,y)),real_fixed(c,logic_weaken(h,fixedReal)));
  }
  Symbol fixedSet=set_singleton(c),grid=term(boolean.Pair,vertical?fixedSet:s,vertical?s:fixedSet);Theorem singleton=logic_from_truth(h,proof_symm(set_singleton_contains(c)));
  Theorem neighborDef=topology_opened(neighbor,ab,s);ThmBody choices=topology_application(get_thm(neighborDef)->f,boolean.Or);adjacent=logic_rewrite_reverse(logic_or_intro(topology_matched(adjacent,choices.x),choices.y,false),neighborDef);
  Theorem gridEdge=topology_implication(local,ab,term(boolean.Pair,c,grid),bool_implications_conjoin(adjacent,bool_implications_conjoin(logic_weaken(h,fixedReal),singleton)));
  Theorem direction=topology_equal_chain(stationary[0],logic_eq_symmetry(stationary[1]));
  Theorem contained=topology_implication(localTrace,term(boolean.Pair,term(boolean.Pair,points[0],points[1]),grid),coarse,bool_implications_conjoin(gridEdge,bool_implications_conjoin(direction,bool_implications_conjoin(bound[0],bound[1]))));
  Theorem targetEqual=topology_guarded_argument(segment,stationary[0],coarse,true);targetEqual=fol_object_congruence(targetEqual,unary(image,context.Bvar0));
  contained=logic_eq_rewrite(contained,topology_guarded_argument(sets.Subset,targetEqual,term(require_axis_trace(topology_state),points[0],points[1]),true));
  Theorem sourceEdges=logic_rewrite_reverse(fol_all_intro(every,logic_curry(topology_matched(contained,at.y))),sourceDef);
  Theorem allEdges=logic_apply(logic_from_truth(g,law),topology_matched(bool_implications_conjoin(natural,sourceEdges),arrow.x));allEdges=logic_rewrite_reverse(allEdges,proof_congruence(edges,definition,proof_refl(predicate)));
  Theorem result=topology_implication("walk-trace-containment",mapped,target,bool_implications_conjoin(newNatural,bool_implications_conjoin(startMember,allEdges)));
  result=walk_finish(vertical?"vertical-coordinate-walk-containment":"horizontal-coordinate-walk-containment",result);
  for(int i=6;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edgefolds,extra);return result;
}
static Theorem horizontal_coordinate_walk_containment(void){return coordinate_embedding_containment(false);}
static Theorem vertical_coordinate_walk_containment(void){return coordinate_embedding_containment(true);}
