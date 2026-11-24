/* Extend coordinate sets without introducing points inside existing gaps. */
static Theorem next_coordinate_union(void) {
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Symbol next=require_next_coordinate(topology_state),old=unary(boolean.P0,Y),added=unary(boolean.P1,Y),combined=set_union2(old,added),a=boolean.P0,b=boolean.P1;
  Symbol challenge=definition_require(topology_state,&jordan_challenge("next-coordinate-union")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),parts=logic_rewrite(logic_and_left(given),topology_opened(next,X,old)),rest=logic_and_right(parts),members=logic_and_left(rest),tail=logic_and_right(rest),original=logic_and_right(tail);
  Theorem member[2];Symbol ends[]={a,b};for(unsigned i=0;i<2;++i)member[i]=logic_rewrite_reverse(logic_or_intro(i?logic_and_right(members):logic_and_left(members),set_in(ends[i],added),false),set_union2_membership(ends[i],old,added));
  Theorem def=topology_opened(next,X,combined);Symbol all=topology_application(topology_application(topology_application(get_thm(def)->f,boolean.And).y,boolean.And).y,boolean.And).y,z=fol_witness(all,false),h=term(boolean.And,g,set_in(z,combined));
  Theorem alternatives=logic_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(z,old,added));
  Symbol left=term(boolean.And,h,set_in(z,old)),right=term(boolean.And,h,set_in(z,added));
  Theorem first=logic_apply(fol_all_eliminate(logic_weaken(left,original),z),logic_and_right(logic_assume(left)));
  Theorem second=logic_apply(fol_all_eliminate(logic_weaken(right,logic_and_right(given)),z),logic_and_right(logic_assume(right)));
  Theorem every=fol_all_intro(all,logic_curry(logic_or_cases(alternatives,first,topology_matched(second,get_thm(first)->y))));
  Theorem result=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(bool_implications_conjoin(member[0],member[1]),bool_implications_conjoin(logic_and_left(tail),every)));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);finite_grid_end(opens,order,grid);return result;
}
static Theorem next_coordinate_padding(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-union"));
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Symbol old=unary(boolean.P0,Y),bounds=unary(boolean.P1,Y),lo=unary(boolean.P0,bounds),hi=unary(boolean.P1,bounds),added=set_upair(lo,hi),lt=require_real_less(topology_state),a=boolean.P0,b=boolean.P1;
  Symbol challenge=definition_require(topology_state,&jordan_challenge("next-coordinate-padding")->recipe);ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=goal.x;
  Theorem given=logic_assume(g),limits=logic_and_right(given);
  Symbol unionLaw=definition_require(topology_state,&jordan_challenge("next-coordinate-union")->recipe);ThmBody rule=topology_application(get_thm(topology_opened(unionLaw,X,term(boolean.Pair,old,added)))->f,boolean.Impl);Symbol all=topology_application(rule.x,boolean.And).y,z=fol_witness(all,false);
  Symbol h=term(boolean.And,g,set_in(z,added));Theorem cases=logic_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(z,lo,hi));
  Symbol choices[]={eq_value(z,lo),eq_value(z,hi)},points[]={lo,hi};Theorem branch[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=term(boolean.And,h,choices[i]),between=term(boolean.And,term(lt,a,z),term(lt,z,b)),bad=term(boolean.And,local,between);
    Theorem equal=logic_extract(bad,choices[i]),strict=i?logic_and_right(logic_and_right(logic_assume(bad))):logic_and_left(logic_and_right(logic_assume(bad)));
    Theorem change=topology_guarded_argument(lt,equal,i?b:a,!i);
    strict=logic_eq_rewrite(topology_matched(strict,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
    strict=logic_rewrite(strict,topology_opened(lt,i?points[i]:a,i?b:points[i]));
    Theorem weak=logic_weaken(bad,i?logic_and_right(limits):logic_and_left(limits));
    branch[i]=topology_negate_after_contradiction(logic_contradiction(topology_matched(weak,topology_application(get_thm(strict)->y,boolean.Not).x),strict,boolean.False));
  }
  Theorem every=fol_all_intro(all,logic_curry(logic_or_cases(cases,branch[0],branch[1])));
  Theorem result=topology_implication("next-coordinate-union",X,term(boolean.Pair,old,added),bool_implications_conjoin(logic_and_left(given),every));
  finite_grid_end(opens,order,grid);return result;
}

static Theorem grid_neighbor_padding(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-padding"));
  FolFold opens[4],order[4],grid[4],neighborFold;finite_grid_scopes(opens,order,grid);Symbol neighbor=require_grid_neighbor(topology_state);fol_fold_begin(&neighborFold,neighbor);
  Symbol old=unary(boolean.P0,Y),bounds=unary(boolean.P1,Y),lo=unary(boolean.P0,bounds),hi=unary(boolean.P1,bounds),combined=set_union2(old,set_upair(lo,hi)),swap=term(boolean.Pair,boolean.P1,boolean.P0);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-neighbor-padding")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),limits=logic_and_right(given),firstLimits=logic_and_left(limits),lastLimits=logic_and_right(limits),cases=logic_rewrite(logic_and_left(given),topology_opened(neighbor,X,old));
  ThmBody options=topology_application(get_thm(cases)->y,boolean.Or);Symbol conditions[]={options.x,options.y};Theorem answers[2],target=topology_opened(neighbor,X,combined);ThmBody conclusions=topology_application(get_thm(target)->f,boolean.Or);
  for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,conditions[i]);Theorem left=logic_weaken(h,i?logic_and_left(lastLimits):logic_and_left(firstLimits)),right=logic_weaken(h,i?logic_and_right(firstLimits):logic_and_right(lastLimits));
    Theorem result=topology_implication("next-coordinate-padding",i?swap:X,Y,bool_implications_conjoin(logic_and_right(logic_assume(h)),bool_implications_conjoin(left,right)));
    answers[i]=logic_or_intro(topology_matched(result,i?conclusions.y:conclusions.x),i?conclusions.x:conclusions.y,i);
  }
  Theorem result=logic_rewrite_reverse(logic_or_cases(cases,answers[0],answers[1]),target);
  fol_fold_end(&neighborFold);finite_grid_end(opens,order,grid);return result;
}

static Symbol grid_padding_coordinates(Symbol mesh,Symbol bounds,Symbol oldSets[2],Symbol spans[2],Symbol added[2],Symbol newSets[2]) {
  Symbol projections[]={boolean.P0,boolean.P1};
  for(unsigned i=0;i<2;++i){oldSets[i]=unary(projections[i],mesh);spans[i]=unary(projections[i],bounds);added[i]=set_upair(unary(boolean.P0,spans[i]),unary(boolean.P1,spans[i]));newSets[i]=set_union2(oldSets[i],added[i]);}
  return term(boolean.Pair,newSets[0],newSets[1]);
}
static Theorem grid_vertex_padding(void) {
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol mesh=unary(boolean.P0,Y),bounds=unary(boolean.P1,Y),oldSets[2],spans[2],added[2],newSets[2],packed=grid_padding_coordinates(mesh,bounds,oldSets,spans,added,newSets),vertex=require_grid_vertex(topology_state),g=term(vertex,X,mesh);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(vertex,X,mesh)),members=logic_and_right(parts),newMembers[2];
  Symbol coords[]={unary(require_complex_real_part(topology_state),X),unary(require_complex_imag_part(topology_state),X)};
  for(unsigned i=0;i<2;++i)newMembers[i]=logic_rewrite_reverse(logic_or_intro(i?logic_and_right(members):logic_and_left(members),set_in(coords[i],added[i]),false),set_union2_membership(coords[i],oldSets[i],added[i]));
  Theorem def=topology_opened(vertex,X,packed),result=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(newMembers[0],newMembers[1]));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  result=logic_rewrite(result,proof_congruence(vertex,proof_refl(X),proof_symm(topology_opened(require_padded_grid(topology_state),mesh,bounds))));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem grid_edge_padding(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-padding"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol mesh=unary(boolean.P0,Y),bounds=unary(boolean.P1,Y),oldSets[2],spans[2],added[2],newSets[2],packed=grid_padding_coordinates(mesh,bounds,oldSets,spans,added,newSets),edge=require_grid_edge(topology_state),points[]={boolean.P0,boolean.P1},coords[]={require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-edge-padding")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),parts=logic_rewrite(logic_and_left(given),topology_opened(edge,X,mesh)),types=logic_and_left(parts),alternatives=logic_and_right(parts),inside=logic_and_right(given),pointBounds[2];
  for(unsigned j=0;j<2;++j){Theorem law=closed_rectangle_member(spans[0],spans[1],points[j]);pointBounds[j]=logic_and_right(logic_rewrite(topology_matched(j?logic_and_right(inside):logic_and_left(inside),get_thm(law)->out),law));}
  ThmBody options=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={options.x,options.y};Theorem answers[2],def=topology_opened(edge,X,packed);ThmBody target=topology_application(topology_application(get_thm(def)->f,boolean.And).y,boolean.Or);
  for(unsigned i=0;i<2;++i){
    unsigned moving=i?0:1,fixed=1-moving;Symbol h=term(boolean.And,g,choices[i]);Theorem selected=logic_and_right(logic_assume(h)),same=logic_and_left(selected),rest=logic_and_right(selected);
    Theorem limits[2];for(unsigned j=0;j<2;++j)limits[j]=logic_weaken(h,moving?logic_and_right(pointBounds[j]):logic_and_left(pointBounds[j]));
    Symbol pair=term(boolean.Pair,unary(coords[moving],points[0]),unary(coords[moving],points[1]));
    Theorem adjacent=topology_implication("grid-neighbor-padding",pair,term(boolean.Pair,oldSets[moving],spans[moving]),bool_implications_conjoin(logic_and_right(rest),bool_implications_conjoin(limits[0],limits[1])));
    Symbol stationary=unary(coords[fixed],points[0]);Theorem member=logic_rewrite_reverse(logic_or_intro(logic_and_left(rest),set_in(stationary,added[fixed]),false),set_union2_membership(stationary,oldSets[fixed],added[fixed]));
    Theorem branch=bool_implications_conjoin(same,bool_implications_conjoin(member,adjacent));
    answers[i]=logic_or_intro(topology_matched(branch,i?target.y:target.x),i?target.x:target.y,i);
  }
  Theorem result=bool_implications_conjoin(types,logic_or_cases(alternatives,answers[0],answers[1]));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  result=logic_rewrite(result,proof_congruence(edge,proof_refl(X),proof_symm(topology_opened(require_padded_grid(topology_state),mesh,bounds))));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

/* Inject membership from either part of the polygon trace union. */
static Theorem polygon_trace_part_member(Symbol walk,Symbol p,bool closing,Theorem member) {
  Theorem def=topology_opened(require_polygon_trace(topology_state),walk,walk);ThmBody parts=topology_application(get_thm(def)->f,definition_symbol(topology_state,"set.Union2"));
  member=topology_matched(member,set_in(p,closing?parts.y:parts.x));
  member=logic_rewrite_reverse(logic_or_intro(member,set_in(p,closing?parts.x:parts.y),closing),set_union2_membership(p,parts.x,parts.y));
  return logic_rewrite(member,proof_congruence(sets.In,proof_refl(p),proof_symm(def)));
}
static Theorem grid_polygon_padding(void) {
  const char *deps[]={"grid-edge-padding","grid-edge-endpoints","walk-edge-in-trace"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],paddingFold,rectangleFold;topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol pad=require_padded_grid(topology_state),closed=require_closed_rectangle(topology_state);fol_fold_begin(&paddingFold,pad);fol_fold_begin(&rectangleFold,closed);
  Symbol polygon=require_grid_polygon(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),mesh=unary(boolean.P0,Y),bounds=unary(boolean.P1,Y),padded=term(pad,mesh,bounds),rectangle=term(closed,unary(boolean.P0,bounds),unary(boolean.P1,bounds)),trace=unary(require_polygon_trace(topology_state),X);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-polygon-padding")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),contained=logic_and_right(given),parts=logic_rewrite(logic_and_left(given),topology_opened(polygon,X,mesh)),simple=logic_and_left(parts),rest=logic_and_right(parts),oldEdges=logic_and_left(rest),tail=logic_and_right(rest),closing=logic_and_left(tail),natural=topology_polygon_natural(simple);
  Symbol oldBody=term(edge,context.Bvar0,ctx_lift(mesh)),newBody=term(edge,context.Bvar0,ctx_lift(padded));
  Theorem oldAll=logic_rewrite(topology_matched(oldEdges,term(edges,X,oldBody)),topology_opened(edges,X,oldBody)),newDef=topology_opened(edges,X,newBody);Symbol all=get_thm(newDef)->f,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem index=logic_and_right(logic_assume(h));Theorem oldAt=fol_all_eliminate(logic_weaken(h,oldAll),k);oldAt=logic_apply(oldAt,topology_matched(index,topology_application(get_thm(oldAt)->y,boolean.Impl).x));
  Symbol apply=require_graph_apply(topology_state),nk=unary(require_natural_successor(topology_state),k),points[]={term(apply,X,k),term(apply,X,nk)},pair=term(boolean.Pair,points[0],points[1]),segment=term(require_axis_trace(topology_state),points[0],points[1]),walkTrace=unary(require_walk_trace(topology_state),X);
  Theorem endpoints=topology_implication("grid-edge-endpoints",pair,mesh,oldAt);
  Theorem normalizedIndex=logic_eq_rewrite(topology_matched(index,set_in(k,topology_walk_count(X))),topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(topology_walk_count(X),logic_weaken(h,natural))),k,true));
  Theorem included=topology_implication("walk-edge-in-trace",X,k,normalizedIndex),within[2];
  for(unsigned i=0;i<2;++i){
    Theorem member=topology_subset_member(points[i],segment,walkTrace,topology_matched(included,set_subset(segment,walkTrace)),topology_matched(i?logic_and_right(endpoints):logic_and_left(endpoints),set_in(points[i],segment)));
    member=polygon_trace_part_member(X,points[i],false,member);
    within[i]=topology_subset_member(points[i],trace,rectangle,topology_matched(logic_weaken(h,contained),set_subset(trace,rectangle)),topology_matched(member,set_in(points[i],trace)));
  }
  Theorem step=topology_implication("grid-edge-padding",pair,Y,bool_implications_conjoin(oldAt,bool_implications_conjoin(within[0],within[1])));
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(step,at.y))),newEdges=logic_rewrite_reverse(every,newDef);
  Symbol finalPoints[]={unary(require_walk_end(topology_state),X),unary(require_walk_start(topology_state),X)},finalPair=term(boolean.Pair,finalPoints[0],finalPoints[1]);
  endpoints=topology_implication("grid-edge-endpoints",finalPair,mesh,closing);
  for(unsigned i=0;i<2;++i){
    Theorem member=polygon_trace_part_member(X,finalPoints[i],true,i?logic_and_right(endpoints):logic_and_left(endpoints));
    within[i]=topology_subset_member(finalPoints[i],trace,rectangle,topology_matched(contained,set_subset(trace,rectangle)),topology_matched(member,set_in(finalPoints[i],trace)));
  }
  Theorem newClosing=topology_implication("grid-edge-padding",finalPair,Y,bool_implications_conjoin(closing,bool_implications_conjoin(within[0],within[1])));
  Theorem result=bool_implications_conjoin(simple,bool_implications_conjoin(newEdges,bool_implications_conjoin(newClosing,logic_and_right(tail)))),def=topology_opened(polygon,X,padded);
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  fol_fold_end(&rectangleFold);fol_fold_end(&paddingFold);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

static Theorem padded_grid_finite(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-upair"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-union"));
  Symbol finite=require_finite(topology_state),old[2],spans[2],added[2],enlarged[2];
  grid_padding_coordinates(X,Y,old,spans,added,enlarged);
  Symbol g=term(boolean.And,unary(finite,boolean.P0),unary(finite,boolean.P1));
  Theorem given=logic_assume(g),parts[2];
  for(unsigned i=0;i<2;++i){
    Symbol a=unary(boolean.P0,spans[i]),b=unary(boolean.P1,spans[i]);
    Theorem pairFinite=logic_from_truth(g,topology_cardinal_truth("finite-upair",a,b));
    Theorem law=logic_from_truth(g,topology_cardinal_truth("finite-union",old[i],added[i]));
    Theorem premise=bool_implications_conjoin(i?logic_and_right(given):logic_and_left(given),pairFinite);
    parts[i]=logic_apply(law,topology_matched(premise,topology_application(get_thm(law)->y,boolean.Impl).x));
  }
  Theorem def=topology_opened(require_padded_grid(topology_state),X,Y);
  Symbol projections[]={boolean.P0,boolean.P1};
  for(unsigned i=0;i<2;++i){
    Theorem coord=topology_chain(proof_diagonal_congruence(projections[i],def),fol_equal(unary(projections[i],get_thm(def)->f),enlarged[i]));
    parts[i]=logic_rewrite_reverse(topology_matched(parts[i],unary(finite,enlarged[i])),proof_diagonal_congruence(finite,coord));
  }
  return bool_implications_conjoin(parts[0],parts[1]);
}

static Theorem padded_grid_frame(void) {
  require_topology_theorem(topology_state,jordan_challenge("padded-grid-finite"));
  FolFold finiteFold;Symbol finite=require_finite(topology_state);fol_fold_begin(&finiteFold,finite);
  Symbol old[2],spans[2],added[2],enlarged[2],reals=require_real_set(topology_state);
  grid_padding_coordinates(X,Y,old,spans,added,enlarged);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("padded-grid-frame")->recipe);
  ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=goal.x;
  Theorem given=logic_assume(g),axisFacts[]={logic_and_left(given),logic_and_right(given)};
  Theorem fin=topology_implication("padded-grid-finite",X,Y,bool_implications_conjoin(logic_and_left(axisFacts[0]),logic_and_left(axisFacts[1]))),results[2];
  Theorem def=topology_opened(require_padded_grid(topology_state),X,Y);Symbol projections[]={boolean.P0,boolean.P1};
  for(unsigned i=0;i<2;++i){
    Symbol a=unary(boolean.P0,spans[i]),b=unary(boolean.P1,spans[i]);Theorem rest=logic_and_right(axisFacts[i]),members=logic_and_right(rest);
    Theorem pairLaw=logic_from_truth(g,proof_equation(set_upair_subset(a,b,reals)));
    Theorem pairSubset=logic_apply(pairLaw,topology_matched(members,topology_application(get_thm(pairLaw)->y,boolean.Impl).x));
    Theorem unionLaw=logic_from_truth(g,proof_equation(set_union_subset(old[i],added[i],reals)));
    Theorem inclusion=logic_apply(unionLaw,topology_matched(bool_implications_conjoin(logic_and_left(rest),pairSubset),topology_application(get_thm(unionLaw)->y,boolean.Impl).x));
    Theorem coord=topology_chain(proof_diagonal_congruence(projections[i],def),fol_equal(unary(projections[i],get_thm(def)->f),enlarged[i]));
    inclusion=logic_rewrite_reverse(inclusion,proof_congruence(sets.Subset,coord,proof_refl(reals)));
    Symbol points[]={a,b};Theorem endpoints[2];
    for(unsigned j=0;j<2;++j){
      Theorem reflexive=logic_from_truth(g,proof_equation(eq_reflexive(points[j])));
      Theorem pairMember=logic_rewrite_reverse(logic_or_intro(reflexive,eq_value(points[j],points[1-j]),j),set_upair_membership(points[j],a,b));
      Theorem member=logic_rewrite_reverse(logic_or_intro(pairMember,set_in(points[j],old[i]),true),set_union2_membership(points[j],old[i],added[i]));
      endpoints[j]=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(points[j]),coord));
    }
    results[i]=bool_implications_conjoin(i?logic_and_right(fin):logic_and_left(fin),bool_implications_conjoin(inclusion,bool_implications_conjoin(endpoints[0],endpoints[1])));
  }
  Theorem result=topology_matched(bool_implications_conjoin(results[0],results[1]),goal.y);fol_fold_end(&finiteFold);return result;
}

/* Removing coordinates cannot introduce a point between retained endpoints. */
static Theorem next_coordinate_restrict(void) {
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Symbol next=require_next_coordinate(topology_state),old=unary(boolean.P0,Y),small=unary(boolean.P1,Y);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("next-coordinate-restrict")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),parts=logic_rewrite(logic_and_left(given),topology_opened(next,X,old)),rest=logic_and_right(parts),tail=logic_and_right(rest),original=logic_and_right(tail),conditions=logic_and_right(given);
  Theorem def=topology_opened(next,X,small);Symbol all=topology_application(topology_application(topology_application(get_thm(def)->f,boolean.And).y,boolean.And).y,boolean.And).y,z=fol_witness(all,false),h=term(boolean.And,g,set_in(z,small));
  Theorem member=topology_subset_member(z,small,old,logic_weaken(h,logic_and_left(conditions)),logic_and_right(logic_assume(h)));
  Theorem step=logic_apply(fol_all_eliminate(logic_weaken(h,original),z),member);
  Theorem every=fol_all_intro(all,logic_curry(step));
  Theorem result=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(logic_and_right(conditions),bool_implications_conjoin(logic_and_left(tail),every)));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);finite_grid_end(opens,order,grid);return result;
}
static Theorem grid_neighbor_restrict(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-restrict"));
  FolFold opens[4],order[4],grid[4],neighborFold;finite_grid_scopes(opens,order,grid);Symbol neighbor=require_grid_neighbor(topology_state);fol_fold_begin(&neighborFold,neighbor);
  Symbol old=unary(boolean.P0,Y),small=unary(boolean.P1,Y),swap=term(boolean.Pair,boolean.P1,boolean.P0);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-neighbor-restrict")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),conditions=logic_and_right(given),members=logic_and_right(conditions),cases=logic_rewrite(logic_and_left(given),topology_opened(neighbor,X,old)),target=topology_opened(neighbor,X,small);
  ThmBody options=topology_application(get_thm(cases)->y,boolean.Or),conclusions=topology_application(get_thm(target)->f,boolean.Or);Symbol choices[]={options.x,options.y};Theorem answers[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,choices[i]);Theorem endpoints=bool_implications_conjoin(i?logic_and_right(members):logic_and_left(members),i?logic_and_left(members):logic_and_right(members));
    Theorem premise=bool_implications_conjoin(logic_and_right(logic_assume(h)),bool_implications_conjoin(logic_weaken(h,logic_and_left(conditions)),logic_weaken(h,endpoints)));
    Theorem result=topology_implication("next-coordinate-restrict",i?swap:X,Y,premise);
    answers[i]=logic_or_intro(topology_matched(result,i?conclusions.y:conclusions.x),i?conclusions.x:conclusions.y,i);
  }
  Theorem result=logic_rewrite_reverse(logic_or_cases(cases,answers[0],answers[1]),target);
  fol_fold_end(&neighborFold);finite_grid_end(opens,order,grid);return result;
}
static Theorem grid_edge_restrict(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-restrict"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol old=unary(boolean.P0,Y),small=unary(boolean.P1,Y),edge=require_grid_edge(topology_state),vertex=require_grid_vertex(topology_state),points[]={boolean.P0,boolean.P1},coords[]={require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-edge-restrict")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),parts=logic_rewrite(logic_and_left(given),topology_opened(edge,X,old)),conditions=logic_and_right(given),subsets=logic_and_left(conditions),vertices=logic_and_right(conditions),members[2];
  for(unsigned j=0;j<2;++j){Theorem def=topology_opened(vertex,points[j],small);members[j]=logic_and_right(logic_rewrite(topology_matched(j?logic_and_right(vertices):logic_and_left(vertices),get_thm(def)->out),def));}
  Theorem cases=logic_and_right(parts),target=topology_opened(edge,X,small);ThmBody options=topology_application(get_thm(cases)->y,boolean.Or),out=topology_application(topology_application(get_thm(target)->f,boolean.And).y,boolean.Or);Symbol choices[]={options.x,options.y};Theorem answers[2];
  for(unsigned i=0;i<2;++i){
    unsigned moving=i?0:1,fixed=1-moving;Symbol h=term(boolean.And,g,choices[i]),pair=term(boolean.Pair,unary(coords[moving],points[0]),unary(coords[moving],points[1]));
    Theorem selected=logic_and_right(logic_assume(h)),oldNeighbor=logic_and_right(logic_and_right(selected));
    Theorem endpoints=bool_implications_conjoin(moving?logic_and_right(members[0]):logic_and_left(members[0]),moving?logic_and_right(members[1]):logic_and_left(members[1]));
    Theorem subset=moving?logic_and_right(subsets):logic_and_left(subsets);
    Symbol projection=moving?boolean.P1:boolean.P0;
    Theorem neighbor=topology_implication("grid-neighbor-restrict",pair,term(boolean.Pair,unary(projection,old),unary(projection,small)),bool_implications_conjoin(oldNeighbor,bool_implications_conjoin(logic_weaken(h,subset),logic_weaken(h,endpoints))));
    Theorem fixedMember=logic_weaken(h,fixed?logic_and_right(members[0]):logic_and_left(members[0]));
    Theorem branch=bool_implications_conjoin(logic_and_left(selected),bool_implications_conjoin(fixedMember,neighbor));
    answers[i]=logic_or_intro(topology_matched(branch,i?out.y:out.x),i?out.x:out.y,i);
  }
  Theorem result=bool_implications_conjoin(logic_and_left(parts),logic_or_cases(cases,answers[0],answers[1]));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(target)->f),target);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

/* The final vertex is supplied separately, also covering zero-length walks. */
static Theorem grid_walk_vertices(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-vertices"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],vertexFold;topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol vertex=require_grid_vertex(topology_state);fol_fold_begin(&vertexFold,vertex);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-walk-vertices")->recipe);ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=goal.x;
  Theorem given=logic_assume(g),natural=topology_matched(logic_and_left(given),unary(require_natural(topology_state),topology_walk_count(X))),rest=logic_and_right(given),last=logic_and_right(rest);
  Symbol edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),body=term(edge,context.Bvar0,ctx_lift(Y));Theorem def=topology_opened(edges,X,body),every=logic_rewrite(topology_matched(logic_and_left(rest),get_thm(def)->out),def);
  Symbol k=fol_witness(goal.y,false),n=topology_walk_count(X),graph=X,apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),value=term(apply,graph,k);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(goal.y,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem index=topology_matched(logic_and_right(logic_assume(h)),set_in(k,unary(next,n)));
  index=logic_eq_rewrite(index,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(h,natural)),k,true));
  Theorem splitLaw=topology_exact_truth(topology_walk_set_truth("successor-membership",n,k)),cases=logic_rewrite(topology_matched(index,get_thm(splitLaw)->out),splitLaw);
  Symbol old=term(boolean.And,h,set_in(k,n)),final=term(boolean.And,h,eq_value(k,n));
  Theorem rule=fol_all_eliminate(logic_weaken(old,every),k),step=logic_apply(rule,topology_matched(logic_and_right(logic_assume(old)),topology_application(get_thm(rule)->y,boolean.Impl).x));
  Symbol pair=term(boolean.Pair,value,term(apply,graph,unary(next,k)));
  Theorem first=logic_and_left(topology_implication("grid-edge-vertices",pair,Y,step));
  Theorem same=topology_equal_chain(topology_guarded_argument(apply,logic_and_right(logic_assume(final)),graph,true),logic_eq_symmetry(topology_polygon_last_value(logic_weaken(final,natural))));
  Theorem transport=topology_guarded_argument(vertex,logic_eq_symmetry(same),Y,false);
  Theorem second=logic_eq_rewrite(topology_matched(logic_weaken(final,last),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=fol_all_intro(goal.y,logic_curry(topology_matched(logic_or_cases(cases,topology_matched(first,term(vertex,value,Y)),topology_matched(second,term(vertex,value,Y))),at.y)));
  fol_fold_end(&vertexFold);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

static Theorem grid_polygon_vertex_image(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-walk-vertices"));
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-vertices"));
  (void)fun_range_evaluation(X);
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],vertexFold;topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);fol_fold_begin(&vertexFold,require_grid_vertex(topology_state));
  Symbol polygon=require_grid_polygon(topology_state),g=term(polygon,X,Y),graph=X,apply=require_graph_apply(topology_state);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(polygon,X,Y)),simple=logic_and_left(parts),rest=logic_and_right(parts),closing=logic_and_left(logic_and_right(rest)),natural=topology_polygon_natural(simple);
  Symbol end=unary(require_walk_end(topology_state),X),start=unary(require_walk_start(topology_state),X);
  Theorem last=logic_and_left(topology_implication("grid-edge-vertices",term(boolean.Pair,end,start),Y,closing));
  Theorem every=topology_implication("grid-walk-vertices",X,Y,bool_implications_conjoin(natural,bool_implications_conjoin(logic_and_left(rest),last)));
  Theorem simpleParts=logic_rewrite(topology_matched(simple,unary(require_vertex_simple_walk(topology_state),X)),topology_opened(require_vertex_simple_walk(topology_state),X,X));
  Theorem valid=logic_and_left(simpleParts),validDef=topology_walk_structure(X),detail=logic_rewrite(topology_matched(valid,get_thm(validDef)->out),validDef),function=logic_and_left(logic_and_right(detail)),domain=logic_and_left(logic_and_right(logic_and_right(detail)));
  Theorem range=bool_implication_transitive(topology_matched(function,fun_function(graph)),fun_range_evaluation(graph));ThmBody equal=topology_application(get_thm(range)->y,equality_axioms.Eq),image=topology_application(equal.y,sets.Image);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-polygon-vertex-image")->recipe),all=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y,z=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem transport=topology_guarded_argument(sets.In,logic_weaken(h,range),z,true),member=logic_eq_rewrite(topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem origin=logic_rewrite(topology_matched(member,set_in(z,equal.y)),set_image_membership(z,image.x,image.y));Symbol k=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Theorem domainChange=topology_guarded_argument(sets.In,logic_weaken(h,domain),k,true),index=logic_eq_rewrite(topology_matched(logic_and_left(origin),topology_application(get_thm(domainChange)->y,equality_axioms.Eq).x),domainChange);
  Theorem rule=fol_all_eliminate(logic_weaken(h,every),k),point=logic_apply(rule,topology_matched(index,topology_application(get_thm(rule)->y,boolean.Impl).x));
  Theorem applyDef=topology_opened(apply,graph,k);
  Theorem same=topology_matched(logic_and_right(origin),eq_value(z,get_thm(applyDef)->f));
  same=logic_rewrite(same,proof_congruence(equality_axioms.Eq,proof_refl(z),proof_symm(applyDef)));
  Theorem change=topology_guarded_argument(require_grid_vertex(topology_state),logic_eq_symmetry(same),Y,false);
  point=logic_eq_rewrite(topology_matched(point,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem result=fol_all_intro(all,logic_curry(topology_matched(point,at.y)));fol_fold_end(&vertexFold);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
static Theorem grid_polygon_coordinate_contained(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-vertex-image"));
  require_topology_theorem(topology_state,jordan_challenge("coordinate-grid-contained"));
  Symbol g=term(require_grid_polygon(topology_state),X,Y),range=fun_image(X);
  Theorem vertices=topology_implication("grid-polygon-vertex-image",X,Y,logic_assume(g));
  return topology_implication("coordinate-grid-contained",range,Y,vertices);
}

static Theorem grid_polygon_finite_grid(void) {
  const char *deps[]={"walk-coordinate-grid","grid-polygon-coordinate-contained","grid-edge-restrict","walk-endpoints-range","grid-edge-vertices","coordinate-grid-member"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setDeps[]={"successor-membership","nat-member","ordinal-successor-comparison"};
  for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setDeps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],gridFold,vertexFold;topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol gridOp=require_coordinate_grid(topology_state),vertex=require_grid_vertex(topology_state);fol_fold_begin(&gridFold,gridOp);fol_fold_begin(&vertexFold,vertex);
  Symbol polygon=require_grid_polygon(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),range=unary(require_function_image(topology_state),X),small=unary(gridOp,range),g=term(polygon,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(polygon,X,Y)),simple=logic_and_left(parts),rest=logic_and_right(parts),oldEdges=logic_and_left(rest),tail=logic_and_right(rest),closing=logic_and_left(tail),natural=topology_polygon_natural(simple);
  Theorem simpleDef=topology_opened(require_vertex_simple_walk(topology_state),X,X),valid=logic_and_left(logic_rewrite(topology_matched(simple,get_thm(simpleDef)->out),simpleDef));
  Theorem data=topology_implication("walk-coordinate-grid",X,Y,valid),dataRest=logic_and_right(data),vertices=logic_and_right(dataRest);
  Theorem subsets=topology_implication("grid-polygon-coordinate-contained",X,Y,logic_assume(g));
  Symbol oldBody=term(edge,context.Bvar0,ctx_lift(Y)),newBody=term(edge,context.Bvar0,ctx_lift(small));
  Theorem oldDef=topology_opened(edges,X,oldBody),oldAll=logic_rewrite(topology_matched(oldEdges,get_thm(oldDef)->out),oldDef),newDef=topology_opened(edges,X,newBody);Symbol all=get_thm(newDef)->f,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),n=topology_walk_count(X);
  Theorem index=topology_matched(logic_and_right(logic_assume(h)),set_in(k,n)),natn=logic_weaken(h,natural),rule=fol_all_eliminate(logic_weaken(h,oldAll),k),oldEdge=logic_apply(rule,topology_matched(index,topology_application(get_thm(rule)->y,boolean.Impl).x));
  Symbol indices[]={k,unary(next,k)},points[]={term(apply,X,indices[0]),term(apply,X,indices[1])};
  Theorem bounds[]={topology_walk_successor_member(n,k,natn,logic_or_intro(index,eq_value(k,n),false)),topology_walk_next_member(n,k,natn,index)},onGrid[2];
  for(unsigned i=0;i<2;++i){rule=fol_all_eliminate(logic_weaken(h,vertices),indices[i]);onGrid[i]=logic_apply(rule,topology_matched(bounds[i],topology_application(get_thm(rule)->y,boolean.Impl).x));}
  Theorem step=topology_implication("grid-edge-restrict",term(boolean.Pair,points[0],points[1]),term(boolean.Pair,Y,small),bool_implications_conjoin(oldEdge,bool_implications_conjoin(logic_weaken(h,subsets),bool_implications_conjoin(onGrid[0],onGrid[1]))));
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(step,at.y))),newEdges=logic_rewrite_reverse(every,newDef);
  Symbol ends[]={unary(require_walk_end(topology_state),X),unary(require_walk_start(topology_state),X)},endPair=term(boolean.Pair,ends[0],ends[1]);
  Theorem endMembers=topology_implication("walk-endpoints-range",X,Y,valid),oldVertices=topology_implication("grid-edge-vertices",endPair,Y,closing);
  for(unsigned i=0;i<2;++i){
    Theorem member=i?logic_and_left(endMembers):logic_and_right(endMembers),oldVertex=i?logic_and_right(oldVertices):logic_and_left(oldVertices),def=topology_opened(vertex,ends[i],Y);
    Theorem typed=logic_and_left(logic_rewrite(topology_matched(oldVertex,get_thm(def)->out),def));
    onGrid[i]=topology_implication("coordinate-grid-member",range,ends[i],bool_implications_conjoin(member,typed));
  }
  Theorem newClosing=topology_implication("grid-edge-restrict",endPair,term(boolean.Pair,Y,small),bool_implications_conjoin(closing,bool_implications_conjoin(subsets,bool_implications_conjoin(onGrid[0],onGrid[1]))));
  Theorem def=topology_opened(polygon,X,small),result=bool_implications_conjoin(simple,bool_implications_conjoin(newEdges,bool_implications_conjoin(newClosing,logic_and_right(tail))));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  result=bool_implications_conjoin(logic_and_left(data),bool_implications_conjoin(logic_and_left(dataRest),result));
  fol_fold_end(&vertexFold);fol_fold_end(&gridFold);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

/* Shared assembly: a finite coordinate grid and a chosen enclosing rectangle. */
static Theorem polygon_frame_on_grid(Symbol polygon,Symbol own,Symbol bounds,
    Theorem finite,Theorem real,Theorem onGrid,Theorem included,Theorem endpoints[2]) {
  Theorem axes[2];
  for(unsigned i=0;i<2;++i)axes[i]=bool_implications_conjoin(i?logic_and_right(finite):logic_and_left(finite),bool_implications_conjoin(i?logic_and_right(real):logic_and_left(real),endpoints[i]));
  Theorem frame=topology_implication("padded-grid-frame",own,bounds,bool_implications_conjoin(axes[0],axes[1]));
  Theorem retained=topology_implication("grid-polygon-padding",polygon,term(boolean.Pair,own,bounds),bool_implications_conjoin(onGrid,included));
  return bool_implications_conjoin(frame,retained);
}
static Theorem grid_polygon_frame(void) {
  const char *deps[]={"grid-polygon-finite-grid","padded-grid-frame","grid-polygon-padding"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[3];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol grid=require_coordinate_grid(topology_state),ops[]={grid,require_closed_rectangle(topology_state),require_finite(topology_state)};
  for(unsigned i=0;i<3;++i)fol_fold_begin(named+i,ops[i]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-polygon-frame")->recipe);ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol old=unary(boolean.P0,Y),bounds=unary(boolean.P1,Y),own=unary(grid,unary(require_function_image(topology_state),X));
  Theorem given=logic_assume(goal.x),rest=logic_and_right(given),ends=logic_and_right(rest),endpoints[]={logic_and_left(ends),logic_and_right(ends)};
  Theorem data=topology_implication("grid-polygon-finite-grid",X,old,logic_and_left(given)),tail=logic_and_right(data);
  Theorem result=polygon_frame_on_grid(X,own,bounds,logic_and_left(data),logic_and_left(tail),logic_and_right(tail),logic_and_left(rest),endpoints);
  result=topology_matched(result,goal.y);
  for(int i=2;i>=0;--i)fol_fold_end(named+i);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

/* Saved theorems may expose the select body instead of the rectangle name. */
Theorem topology_rectangle_open_closed_inclusion(Symbol horizontal,Symbol vertical,Symbol guard) {
  Symbol open=require_open_rectangle(topology_state),closed=require_closed_rectangle(topology_state);
  Theorem openDef=topology_opened(open,horizontal,vertical),closedDef=topology_opened(closed,horizontal,vertical);
  Theorem boundary=logic_from_truth(guard,topology_truth("rectangle-open-in-closed",horizontal,vertical));
  ThmBody boundaryShape=topology_application(get_thm(boundary)->y,sets.Subset);
  Symbol actual[]={boundaryShape.x,boundaryShape.y},target[]={term(open,horizontal,vertical),term(closed,horizontal,vertical)},rectangles[]={open,closed};Theorem openings[]={openDef,closedDef},alignment[2];
  for(unsigned i=0;i<2;++i){
    Theorem d=theory_node(actual[i]).definition;
    if(actual[i]==target[i] || actual[i]==rectangles[i] || (d && get_thm(d)->f==rectangles[i]))alignment[i]=fol_equal(actual[i],target[i]);
    else alignment[i]=topology_chain(fol_equal(actual[i],get_thm(openings[i])->f),proof_symm(openings[i]));
  }
  return logic_rewrite(boundary,proof_congruence(sets.Subset,alignment[0],alignment[1]));
}

static Theorem grid_polygon_framed(void) {
  const char *deps[]={"grid-polygon-finite-grid","grid-polygon-enclosure","rectangle-open-in-closed","padded-grid-frame","grid-polygon-padding"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-neg-valid"));require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[6];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol grid=require_coordinate_grid(topology_state),pad=require_padded_grid(topology_state),neg=require_real_neg(topology_state),open=require_open_rectangle(topology_state),closed=require_closed_rectangle(topology_state),ops[]={grid,pad,neg,open,closed,require_finite(topology_state)};
  for(unsigned i=0;i<6;++i)fol_fold_begin(named+i,ops[i]);
  Symbol polygon=require_grid_polygon(topology_state),trace=unary(require_polygon_trace(topology_state),X),own=unary(grid,unary(require_function_image(topology_state),X)),g=term(polygon,X,Y);
  Theorem data=topology_implication("grid-polygon-finite-grid",X,Y,logic_assume(g)),finite=logic_and_left(data),real=logic_and_left(logic_and_right(data)),onGrid=logic_and_right(logic_and_right(data));
  Theorem ex=topology_implication("grid-polygon-enclosure",X,Y,logic_assume(g));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),radius=logic_and_left(chosen),inside=logic_and_right(chosen);
  Symbol minus=unary(neg,r),span=term(boolean.Pair,minus,r),square=term(boolean.Pair,span,span),openedSquare=term(open,span,span),closedSquare=term(closed,span,span);
  Theorem positiveReal=logic_rewrite_reverse(logic_and_left(radius),real_eq("real-set-membership",r,r));
  Theorem negativeReal=logic_rewrite_reverse(logic_from_truth(g,real_truth(topology_state,"real-neg-valid",r,r)),real_eq("real-set-membership",minus,minus));
  Theorem endpoints=bool_implications_conjoin(negativeReal,positiveReal);
  Theorem boundary=topology_rectangle_open_closed_inclusion(span,span,g);
  Theorem included=topology_subset_chain(trace,openedSquare,closedSquare,topology_matched(inside,set_subset(trace,openedSquare)),boundary);
  Theorem ends[]={endpoints,endpoints},frame=polygon_frame_on_grid(X,own,square,finite,real,onGrid,included,ends);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-polygon-framed")->recipe),goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem body=bool_implications_conjoin(radius,bool_implications_conjoin(inside,frame));
  Theorem result=fol_exists_intro(goal,r,topology_matched(body,get_thm(fol_evaluate(r,fol_body(goal,true)))->f));
  for(int i=5;i>=0;--i)fol_fold_end(named+i);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
