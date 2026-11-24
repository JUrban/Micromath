/* Turn the ordered no-repetition predicate into the usual injectivity law. */
static Theorem vertex_simple_injective(void) {
  const char *deps[]={"nat-successor","nat-member","ordinal-comparison"};for(unsigned q=0;q<3;++q)require_set_theory_theorem(topology_state,set_theory_challenge(deps[q]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],simpleFold;concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state);proof_recipes_add_constructor(simple);fol_fold_begin(&simpleFold,simple);
  Symbol valid=require_rectilinear_walk(topology_state),nat=require_natural(topology_state),succ=require_successor(topology_state),apply=require_graph_apply(topology_state),n=topology_walk_count(X),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),sn=unary(succ,n),graph=(X),e=eq_value(term(apply,graph,i),term(apply,graph,j));
  Symbol g=term(boolean.And,unary(simple,X),term(boolean.And,set_in(i,sn),set_in(j,sn))),h=term(boolean.And,g,e);
  Theorem given=logic_weaken(h,logic_assume(g)),parts=logic_rewrite(logic_and_left(given),topology_opened(simple,X,X)),all=logic_and_right(parts),detail=fol_rewrite(topology_matched(logic_and_left(parts),unary(valid,X)),topology_walk_structure(X)),nn=logic_and_left(detail),nsn=topology_walk_set_apply("nat-successor",n,n,nn),bounds=logic_and_right(given);
  Theorem ni=topology_walk_set_apply("nat-member",sn,i,bool_implications_conjoin(nsn,logic_and_left(bounds))),nj=topology_walk_set_apply("nat-member",sn,j,bool_implications_conjoin(nsn,logic_and_right(bounds)));
  Theorem oi=logic_and_left(logic_rewrite(ni,topology_opened(nat,i,i))),oj=logic_and_left(logic_rewrite(nj,topology_opened(nat,j,j))),cases=topology_walk_set_apply("ordinal-comparison",i,j,bool_implications_conjoin(oi,oj));
  cases=topology_matched(cases,term(boolean.Or,set_in(i,j),term(boolean.Or,eq_value(i,j),set_in(j,i))));
  Symbol left=term(boolean.And,h,set_in(i,j)),rest=term(boolean.And,h,term(boolean.Or,eq_value(i,j),set_in(j,i))),equal=term(boolean.And,rest,eq_value(i,j)),right=term(boolean.And,rest,set_in(j,i));Theorem branches[2];
  Theorem law=fol_all_eliminate(logic_weaken(left,all),term(boolean.Pair,i,j)),premise=bool_implications_conjoin(logic_weaken(left,logic_and_right(bounds)),logic_and_right(logic_assume(left))),denied=logic_apply(law,topology_matched(premise,topology_application(get_thm(law)->y,boolean.Impl).x));
  branches[0]=logic_contradiction(topology_matched(logic_weaken(left,logic_and_right(logic_assume(h))),e),topology_matched(denied,unary(boolean.Not,e)),eq_value(i,j));
  law=fol_all_eliminate(logic_weaken(right,all),term(boolean.Pair,j,i));premise=bool_implications_conjoin(logic_weaken(right,logic_and_left(bounds)),logic_and_right(logic_assume(right)));denied=logic_apply(law,topology_matched(premise,topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem reversed=logic_eq_symmetry(logic_weaken(right,logic_and_right(logic_assume(h))));denied=topology_matched(denied,unary(boolean.Not,get_thm(reversed)->y));
  Theorem impossible=logic_contradiction(reversed,denied,eq_value(i,j));branches[1]=logic_or_cases(logic_and_right(logic_assume(rest)),logic_and_right(logic_assume(equal)),impossible);
  Theorem result=walk_finish("vertex-simple-injective",logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  fol_fold_end(&simpleFold);concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

/* Separate the grid theorem from the combinatorics of any particular walk. */
static Theorem grid_edges_disjoint_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-intersection"));
  FolFold folds[12],coordinates[8],axis[3],gridfolds[5],disjointFold;grid_geometry_scopes(folds,coordinates,axis,gridfolds);fol_fold_begin(&disjointFold,sets.Disjoint);
  Symbol es[]={unary(boolean.P0,X),unary(boolean.P1,X)},p=unary(boolean.P0,es[0]),q=unary(boolean.P1,es[0]),r=unary(boolean.P0,es[1]),t=unary(boolean.P1,es[1]),edge=require_grid_edge(topology_state),trace=require_axis_trace(topology_state),a=term(sets.Upair,p,q),b=term(sets.Upair,r,t),first=term(trace,p,q),second=term(trace,r,t);
  Symbol g=term(boolean.And,term(boolean.And,term(edge,es[0],Y),term(edge,es[1],Y)),set_disjoint(a,b));Theorem given=logic_assume(g),disjoint=logic_and_right(given),def=set_disjoint_definition(first,second);Symbol every=get_thm(def)->f,z=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,set_in(z,second));
  Theorem members=bool_implications_conjoin(topology_matched(logic_weaken(local,logic_and_right(logic_assume(h))),set_in(z,first)),logic_and_right(logic_assume(local))),classification=topology_implication("grid-edge-intersection",X,term(boolean.Pair,Y,z),bool_implications_conjoin(logic_weaken(local,logic_and_left(given)),members));
  Symbol match=term(boolean.Or,term(boolean.And,eq_value(p,r),eq_value(q,t)),term(boolean.And,eq_value(p,t),eq_value(q,r))),ends=term(boolean.And,term(boolean.Or,eq_value(z,p),eq_value(z,q)),term(boolean.Or,eq_value(z,r),eq_value(z,t)));
  classification=topology_matched(classification,term(boolean.Or,match,ends));Symbol matchedGuard=term(boolean.And,local,match),endGuard=term(boolean.And,local,ends);Theorem matchingBranches[2];
  for(unsigned side=0;side<2;++side){Symbol condition=side?term(boolean.And,eq_value(p,t),eq_value(q,r)):term(boolean.And,eq_value(p,r),eq_value(q,t)),guard=term(boolean.And,matchedGuard,condition);
    Theorem same=logic_and_left(logic_and_right(logic_assume(guard))),inSecond=logic_or_intro(same,eq_value(p,side?r:t),side);
    inSecond=logic_rewrite_reverse(inSecond,set_upair_membership(p,r,t));
    Theorem inFirst=logic_rewrite_reverse(logic_or_intro(logic_from_truth(guard,proof_equation(eq_reflexive(p))),eq_value(p,q),false),set_upair_membership(p,p,q));
    Theorem excluded=set_disjoint_member(a,b,p,logic_weaken(guard,disjoint),inFirst);matchingBranches[side]=logic_contradiction(inSecond,excluded,boolean.False);
  }
  Theorem matching=logic_or_cases(logic_and_right(logic_assume(matchedGuard)),matchingBranches[0],matchingBranches[1]),endParts=logic_and_right(logic_assume(endGuard));
  Theorem inFirst=logic_rewrite_reverse(logic_and_left(endParts),set_upair_membership(z,p,q)),inSecond=logic_rewrite_reverse(logic_and_right(endParts),set_upair_membership(z,r,t)),excluded=set_disjoint_member(a,b,z,logic_weaken(endGuard,disjoint),inFirst),ending=logic_contradiction(inSecond,excluded,boolean.False);
  Theorem contradiction=logic_or_cases(classification,matching,ending),denied=topology_negate_after_contradiction(contradiction),all=fol_all_intro(every,logic_curry(topology_matched(denied,at.y))),result=logic_rewrite_reverse(all,def);result=walk_finish("grid-edges-disjoint-endpoints",result);
  fol_fold_end(&disjointFold);grid_geometry_end(folds,coordinates,axis,gridfolds);return result;
}

static Theorem simple_grid_disjoint_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("vertex-simple-injective"));require_topology_theorem(topology_state,jordan_challenge("grid-edges-disjoint-endpoints"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[4];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),ops[]={simple,edges,edge,sets.Disjoint};
  for(unsigned q=0;q<4;++q){proof_recipes_add_constructor(ops[q]);if(q==1)fol_fold_binder_begin(extra+q,ops[q],2);else fol_fold_begin(extra+q,ops[q]);}
  Symbol w=unary(boolean.P0,X),grid=unary(boolean.P1,X),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),n=topology_walk_count(w),next=require_natural_successor(topology_state),graph=(w),apply=require_graph_apply(topology_state),indices[]={i,unary(next,i),j,unary(next,j)},values[4];
  for(unsigned q=0;q<4;++q)values[q]=term(apply,graph,indices[q]);
  Symbol ia=term(sets.Upair,indices[0],indices[1]),ib=term(sets.Upair,indices[2],indices[3]),a=term(sets.Upair,values[0],values[1]),b=term(sets.Upair,values[2],values[3]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("simple-grid-disjoint-edges")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail);tail=logic_and_right(tail);Theorem memberships=logic_and_left(tail),disjoint=logic_and_right(tail),simpleParts=logic_rewrite(topology_matched(simp,unary(simple,w)),topology_opened(simple,w,w));
  Symbol valid=require_rectilinear_walk(topology_state);Theorem validParts=fol_rewrite(topology_matched(logic_and_left(simpleParts),unary(valid,w)),topology_walk_structure(w)),nn=topology_matched(logic_and_left(validParts),unary(require_natural(topology_state),n)),bounds[4],gridEdges[2];
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(grid));Theorem allEdges=logic_rewrite(topology_matched(edgeFacts,term(edges,w,predicate)),topology_opened(edges,w,predicate));
  for(unsigned q=0;q<2;++q){Symbol k=q?j:i;Theorem member=topology_matched(q?logic_and_right(memberships):logic_and_left(memberships),set_in(k,n));
    bounds[2*q]=topology_walk_successor_member(n,k,nn,logic_or_intro(member,eq_value(k,n),false));bounds[2*q+1]=topology_walk_next_member(n,k,nn,member);
    for(unsigned v=0;v<2;++v)bounds[2*q+v]=logic_eq_rewrite(bounds[2*q+v],topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,nn),indices[2*q+v],true));
    Theorem law=fol_all_eliminate(allEdges,k);gridEdges[q]=logic_apply(law,topology_matched(member,topology_application(get_thm(law)->y,boolean.Impl).x));
  }
  /* Disjointness is transported through the injective vertex map. */
  Theorem def=set_disjoint_definition(a,b);Symbol every=get_thm(def)->f,z=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,set_in(z,b));
  Theorem firstCases=logic_rewrite(topology_matched(logic_weaken(local,logic_and_right(logic_assume(h))),set_in(z,a)),set_upair_membership(z,values[0],values[1])),secondCases=logic_rewrite(logic_and_right(logic_assume(local)),set_upair_membership(z,values[2],values[3])),branches[2];
  for(unsigned u=0;u<2;++u){Symbol left=term(boolean.And,local,eq_value(z,values[u]));Theorem subbranches[2];
    for(unsigned v=0;v<2;++v){Symbol guard=term(boolean.And,left,eq_value(z,values[2+v]));Theorem same=topology_equal_chain(logic_eq_symmetry(logic_weaken(guard,logic_and_right(logic_assume(left)))),logic_and_right(logic_assume(guard)));
      Theorem injective=topology_implication("vertex-simple-injective",w,term(boolean.Pair,indices[u],indices[2+v]),bool_implications_conjoin(logic_weaken(guard,simp),bool_implications_conjoin(logic_weaken(guard,bounds[u]),logic_weaken(guard,bounds[2+v]))));
      Theorem equal=logic_apply(injective,topology_matched(same,topology_application(get_thm(injective)->y,boolean.Impl).x));
      Theorem inFirst=logic_rewrite_reverse(logic_or_intro(logic_from_truth(guard,proof_equation(eq_reflexive(indices[u]))),eq_value(indices[u],indices[1-u]),u),set_upair_membership(indices[u],indices[0],indices[1]));
      Theorem inSecond=logic_rewrite_reverse(logic_or_intro(topology_matched(equal,eq_value(indices[u],indices[2+v])),eq_value(indices[u],indices[3-v]),v),set_upair_membership(indices[u],indices[2],indices[3]));
      Theorem excluded=set_disjoint_member(ia,ib,indices[u],topology_matched(logic_weaken(guard,disjoint),set_disjoint(ia,ib)),inFirst);subbranches[v]=logic_contradiction(inSecond,excluded,boolean.False);
    }
    branches[u]=logic_or_cases(logic_weaken(left,secondCases),subbranches[0],subbranches[1]);
  }
  Theorem denied=topology_negate_after_contradiction(logic_or_cases(firstCases,branches[0],branches[1])),all=fol_all_intro(every,logic_curry(topology_matched(denied,at.y))),endpointDisjoint=logic_rewrite_reverse(all,def);
  Symbol pair=term(boolean.Pair,term(boolean.Pair,values[0],values[1]),term(boolean.Pair,values[2],values[3]));
  Theorem result=topology_implication("grid-edges-disjoint-endpoints",pair,grid,bool_implications_conjoin(bool_implications_conjoin(gridEdges[0],gridEdges[1]),endpointDisjoint));result=walk_finish("simple-grid-disjoint-edges",result);
  for(int q=3;q>=0;--q)fol_fold_end(extra+q);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static Theorem grid_edge_endpoints(void) {
  const char *deps[]={"grid-edge-aligned","grid-edge-vertices","axis-trace-endpoints"};for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],toFold;grid_geometry_scopes(folds,coordinates,axis,grid);fol_fold_begin(&toFold,require_to_cpx(topology_state));
  Symbol edge=require_grid_edge(topology_state),vertex=require_grid_vertex(topology_state),trace=require_axis_trace(topology_state),p=unary(boolean.P0,X),q=unary(boolean.P1,X),image=term(trace,p,q),g=term(edge,X,Y);
  Theorem given=logic_assume(g),aligned=topology_implication("grid-edge-aligned",X,Y,given),vertices=topology_implication("grid-edge-vertices",X,Y,given),ends=topology_implication("axis-trace-endpoints",p,q,aligned),result[2];Symbol points[]={p,q};
  for(unsigned k=0;k<2;++k){Theorem v=k?logic_and_right(vertices):logic_and_left(vertices),typed=logic_and_left(logic_rewrite(topology_matched(v,term(vertex,points[k],Y)),topology_opened(vertex,points[k],Y))),member=k?logic_and_right(ends):logic_and_left(ends);
    Theorem transport=topology_guarded_argument(sets.In,complex_fixed(points[k],typed),image,false);result[k]=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  }
  Theorem answer=walk_finish("grid-edge-endpoints",bool_implications_conjoin(result[0],result[1]));fol_fold_end(&toFold);grid_geometry_end(folds,coordinates,axis,grid);return answer;
}

static Theorem grid_edges_shared_endpoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-intersection"));require_topology_theorem(topology_state,jordan_challenge("grid-edge-endpoints"));
  FolFold folds[12],coordinates[8],axis[3],grid[5];grid_geometry_scopes(folds,coordinates,axis,grid);
  Symbol p=unary(boolean.P0,unary(boolean.P0,X)),q=unary(boolean.P1,unary(boolean.P0,X)),r=unary(boolean.P1,X),firstEdge=term(boolean.Pair,p,q),secondEdge=term(boolean.Pair,q,r),edge=require_grid_edge(topology_state),trace=require_axis_trace(topology_state),a=term(trace,p,q),b=term(trace,q,r),intersection=set_intersect2(a,b),single=set_singleton(q);
  Symbol g=term(boolean.And,term(boolean.And,term(edge,firstEdge,Y),term(edge,secondEdge,Y)),unary(boolean.Not,eq_value(p,r)));Theorem given=logic_assume(g),edges=logic_and_left(given),unequal=logic_and_right(given);
  Symbol z=set_subset_witness(intersection,single),h=term(boolean.And,g,set_in(z,intersection));Theorem members=logic_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,a,b)),classification=topology_implication("grid-edge-intersection",term(boolean.Pair,firstEdge,secondEdge),term(boolean.Pair,Y,z),bool_implications_conjoin(logic_weaken(h,edges),members));
  Symbol straight=term(boolean.And,eq_value(p,q),eq_value(q,r)),reverse=term(boolean.And,eq_value(p,r),eq_value(q,q)),matching=term(boolean.Or,straight,reverse),ends=term(boolean.And,term(boolean.Or,eq_value(z,p),eq_value(z,q)),term(boolean.Or,eq_value(z,q),eq_value(z,r)));
  classification=topology_matched(classification,term(boolean.Or,matching,ends));Symbol matchGuard=term(boolean.And,h,matching),sg=term(boolean.And,matchGuard,straight),rg=term(boolean.And,matchGuard,reverse);
  Theorem sparts=logic_and_right(logic_assume(sg)),same=topology_equal_chain(logic_and_left(sparts),logic_and_right(sparts)),first=logic_contradiction(same,logic_weaken(sg,unequal),eq_value(z,q)),second=logic_contradiction(logic_and_left(logic_and_right(logic_assume(rg))),logic_weaken(rg,unequal),eq_value(z,q));
  Theorem matchingResult=logic_or_cases(logic_and_right(logic_assume(matchGuard)),first,second);
  Symbol eg=term(boolean.And,h,ends),zp=term(boolean.And,eg,eq_value(z,p)),zq=term(boolean.And,eg,eq_value(z,q)),rightQ=term(boolean.And,zp,eq_value(z,q)),rightR=term(boolean.And,zp,eq_value(z,r));Theorem eparts=logic_and_right(logic_assume(eg));
  same=topology_equal_chain(logic_eq_symmetry(logic_weaken(rightR,logic_and_right(logic_assume(zp)))),logic_and_right(logic_assume(rightR)));
  Theorem impossible=logic_contradiction(same,logic_weaken(rightR,unequal),eq_value(z,q));
  Theorem pCase=logic_or_cases(logic_weaken(zp,logic_and_right(eparts)),logic_and_right(logic_assume(rightQ)),impossible),endResult=logic_or_cases(logic_and_left(eparts),pCase,logic_and_right(logic_assume(zq)));
  Theorem at=logic_or_cases(classification,matchingResult,endResult);at=logic_rewrite_reverse(at,set_singleton_membership(z,q));Theorem forward=set_subset_intro(intersection,single,logic_curry(at));
  Theorem inA=logic_and_right(topology_implication("grid-edge-endpoints",firstEdge,Y,logic_and_left(edges))),inB=logic_and_left(topology_implication("grid-edge-endpoints",secondEdge,Y,logic_and_right(edges))),join=logic_rewrite_reverse(bool_implications_conjoin(inA,inB),set_intersection_membership(q,a,b));
  z=set_subset_witness(single,intersection);h=term(boolean.And,g,set_in(z,single));same=logic_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,q));
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(same),intersection,false),member=logic_eq_rewrite(topology_matched(logic_weaken(h,join),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport),backward=set_subset_intro(single,intersection,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(intersection,single));result=walk_finish("grid-edges-shared-endpoint",result);grid_geometry_end(folds,coordinates,axis,grid);return result;
}

static Theorem walk_natural_transitive(Symbol n,Theorem nn) {
  Symbol nat=require_natural(topology_state),ordinal=require_ordinal(topology_state);
  Theorem ord=logic_and_left(logic_rewrite(topology_matched(nn,unary(nat,n)),topology_opened(nat,n,n))),trans=logic_and_left(logic_rewrite(ord,topology_opened(ordinal,n,n)));
  return topology_matched(trans,set_subset(set_bigunion(n),n));
}
Theorem topology_ordinal_self_successor_member(Symbol n,Symbol guard) {
  Theorem same=logic_from_truth(guard,proof_equation(eq_reflexive(n)));
  return logic_rewrite_reverse(logic_or_intro(same,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
}
static Theorem separated_successor_pairs(void) {
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));require_set_theory_theorem(topology_state,set_theory_challenge("membership-irreflexive"));
  FolFold folds[3];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),ops[]={nat,succ,sets.Disjoint};for(unsigned q=0;q<3;++q){proof_recipes_add_constructor(ops[q]);fol_fold_begin(folds+q,ops[q]);}
  Symbol sx=unary(succ,X),sy=unary(succ,Y),a=term(sets.Upair,X,sx),b=term(sets.Upair,Y,sy),g=term(boolean.And,term(boolean.And,unary(nat,X),unary(nat,Y)),set_in(sx,Y));
  Theorem given=logic_assume(g),trans=walk_natural_transitive(Y,logic_and_right(logic_and_left(given))),sxInY=logic_and_right(given),xInSx=topology_ordinal_self_successor_member(X,g),xInY=set_theory_transitive_member(Y,sx,X,trans,sxInY,xInSx),yInSy=topology_ordinal_self_successor_member(Y,g),notSelf=logic_from_truth(g,topology_walk_set_truth("membership-irreflexive",Y,Y));
  Theorem def=set_disjoint_definition(a,b);Symbol every=get_thm(def)->f,z=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,set_in(z,b));
  Theorem alternatives=logic_rewrite(topology_matched(logic_weaken(local,logic_and_right(logic_assume(h))),set_in(z,a)),set_upair_membership(z,X,sx)),choices[2];Symbol values[]={X,sx};Theorem members[]={xInY,sxInY};
  for(unsigned q=0;q<2;++q){Symbol branch=term(boolean.And,local,eq_value(z,values[q]));Theorem same=logic_and_right(logic_assume(branch)),transport=topology_guarded_argument(sets.In,logic_eq_symmetry(same),Y,false);choices[q]=logic_eq_rewrite(logic_weaken(branch,members[q]),transport);}
  Theorem zInY=logic_or_cases(alternatives,choices[0],choices[1]),right=logic_rewrite(logic_and_right(logic_assume(local)),set_upair_membership(z,Y,sy));
  Symbol equal=term(boolean.And,local,eq_value(z,Y)),next=term(boolean.And,local,eq_value(z,sy));
  Theorem same=logic_and_right(logic_assume(equal)),self=logic_eq_rewrite(logic_weaken(equal,zInY),topology_guarded_argument(sets.In,same,Y,false)),first=logic_contradiction(self,logic_weaken(equal,notSelf),boolean.False);
  same=logic_and_right(logic_assume(next));Theorem syInY=logic_eq_rewrite(logic_weaken(next,zInY),topology_guarded_argument(sets.In,same,Y,false));
  self=set_theory_transitive_member(Y,sy,Y,logic_weaken(next,trans),syInY,logic_weaken(next,yInSy));Theorem second=logic_contradiction(self,logic_weaken(next,notSelf),boolean.False);
  Theorem denied=topology_negate_after_contradiction(logic_or_cases(right,first,second)),all=fol_all_intro(every,logic_curry(topology_matched(denied,at.y))),result=logic_rewrite_reverse(all,def);result=walk_finish("separated-successor-pairs",result);
  for(int q=2;q>=0;--q)fol_fold_end(folds+q);
  return result;
}
static Theorem simple_grid_nonadjacent_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("separated-successor-pairs"));require_topology_theorem(topology_state,jordan_challenge("simple-grid-disjoint-edges"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[4];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),ops[]={simple,edges,edge,sets.Disjoint};for(unsigned q=0;q<4;++q){proof_recipes_add_constructor(ops[q]);if(q==1)fol_fold_binder_begin(extra+q,ops[q],2);else fol_fold_begin(extra+q,ops[q]);}
  Symbol w=unary(boolean.P0,X),n=topology_walk_count(w),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),next=require_natural_successor(topology_state),succ=require_successor(topology_state),challenge=definition_require(topology_state,&jordan_challenge("simple-grid-nonadjacent-edges")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail);tail=logic_and_right(tail);Theorem members=logic_and_left(tail),gap=logic_and_right(tail),parts=logic_rewrite(topology_matched(simp,unary(simple,w)),topology_opened(simple,w,w));
  Symbol valid=require_rectilinear_walk(topology_state);parts=fol_rewrite(topology_matched(logic_and_left(parts),unary(valid,w)),topology_walk_structure(w));Theorem nn=logic_and_left(parts),ni=topology_walk_set_apply("nat-member",n,i,bool_implications_conjoin(nn,logic_and_left(members))),nj=topology_walk_set_apply("nat-member",n,j,bool_implications_conjoin(nn,logic_and_right(members))),si=topology_walk_next_as_successor(i,ni),sj=topology_walk_next_as_successor(j,nj);
  gap=logic_eq_rewrite(topology_matched(gap,set_in(unary(next,i),j)),topology_guarded_argument(sets.In,si,j,false));Theorem disjoint=topology_implication("separated-successor-pairs",i,j,bool_implications_conjoin(bool_implications_conjoin(ni,nj),gap));
  Theorem left=fol_object_congruence(logic_eq_symmetry(si),term(sets.Upair,ctx_lift(i),context.Bvar0)),right=fol_object_congruence(logic_eq_symmetry(sj),term(sets.Upair,ctx_lift(j),context.Bvar0)),transport=topology_equal_chain(topology_guarded_argument(sets.Disjoint,left,term(sets.Upair,j,unary(succ,j)),false),topology_guarded_argument(sets.Disjoint,right,term(sets.Upair,i,unary(next,i)),true));
  disjoint=logic_eq_rewrite(topology_matched(disjoint,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=topology_implication("simple-grid-disjoint-edges",X,Y,bool_implications_conjoin(simp,bool_implications_conjoin(edgeFacts,bool_implications_conjoin(members,disjoint))));result=walk_finish("simple-grid-nonadjacent-edges",result);
  for(int q=3;q>=0;--q)fol_fold_end(extra+q);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}

static Theorem simple_grid_adjacent_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edges-shared-endpoint"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[3];concat_walk_scopes(folds,coordinates,axis,walk,more);
  Symbol simple=require_vertex_simple_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),ops[]={simple,edges,edge};for(unsigned q=0;q<3;++q){proof_recipes_add_constructor(ops[q]);if(q==1)fol_fold_binder_begin(extra+q,ops[q],2);else fol_fold_begin(extra+q,ops[q]);}
  Symbol w=unary(boolean.P0,X),grid=unary(boolean.P1,X),n=topology_walk_count(w),next=require_natural_successor(topology_state),i=Y,j=unary(next,i),k=unary(next,j),graph=(w),apply=require_graph_apply(topology_state),p=term(apply,graph,i),q=term(apply,graph,j),r=term(apply,graph,k),challenge=definition_require(topology_state,&jordan_challenge("simple-grid-adjacent-edges")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),simp=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail),members=logic_and_right(tail),im=topology_matched(logic_and_left(members),set_in(i,n)),jm=topology_matched(logic_and_right(members),set_in(j,n)),parts=logic_rewrite(topology_matched(simp,unary(simple,w)),topology_opened(simple,w,w)),all=logic_and_right(parts);
  Symbol valid=require_rectilinear_walk(topology_state);Theorem detail=fol_rewrite(topology_matched(logic_and_left(parts),unary(valid,w)),topology_walk_structure(w)),nn=topology_matched(logic_and_left(detail),unary(require_natural(topology_state),n)),ni=topology_walk_set_apply("nat-member",n,i,bool_implications_conjoin(nn,im)),nj=topology_walk_set_apply("nat-member",n,j,bool_implications_conjoin(nn,jm)),nk=logic_from_truth(g,topology_walk_natural_next(j));
  Theorem ij=topology_ordinal_self_successor_member(i,g),jk=topology_ordinal_self_successor_member(j,g);
  ij=logic_eq_rewrite(ij,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(i,ni)),i,true));jk=logic_eq_rewrite(jk,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(j,nj)),j,true));
  Theorem ik=set_theory_transitive_member(k,j,i,walk_natural_transitive(k,nk),jk,ij),bound=topology_walk_next_member(n,j,nn,jm);bound=logic_eq_rewrite(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,nn),k,true));
  Theorem differentLaw=fol_all_eliminate(all,term(boolean.Pair,i,k)),different=logic_apply(differentLaw,topology_matched(bool_implications_conjoin(bound,ik),topology_application(get_thm(differentLaw)->y,boolean.Impl).x));
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(grid));Theorem allEdges=logic_rewrite(topology_matched(edgeFacts,term(edges,w,predicate)),topology_opened(edges,w,predicate)),firstLaw=fol_all_eliminate(allEdges,i),secondLaw=fol_all_eliminate(allEdges,j),first=logic_apply(firstLaw,topology_matched(im,topology_application(get_thm(firstLaw)->y,boolean.Impl).x)),second=logic_apply(secondLaw,topology_matched(jm,topology_application(get_thm(secondLaw)->y,boolean.Impl).x));
  Theorem result=topology_implication("grid-edges-shared-endpoint",term(boolean.Pair,term(boolean.Pair,p,q),r),grid,bool_implications_conjoin(bool_implications_conjoin(first,second),different));result=walk_finish("simple-grid-adjacent-edges",result);
  for(int z=2;z>=0;--z)fol_fold_end(extra+z);
  concat_walk_scopes_end(folds,coordinates,axis,walk,more);return result;
}
