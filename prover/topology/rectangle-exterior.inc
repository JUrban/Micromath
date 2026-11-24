static void exterior_sides(Symbol horizontal,Symbol vertical,Symbol sides[4],Symbol bounds[4]) {
  bounds[0]=unary(boolean.P1,horizontal);bounds[1]=unary(boolean.P1,vertical);bounds[2]=unary(boolean.P0,horizontal);bounds[3]=unary(boolean.P0,vertical);
  unsigned directions[]={0,2,1,3};for(unsigned i=0;i<4;++i)sides[i]=unary(halfplane_operation(directions[i]),bounds[i]);
}
static Theorem exterior_halfplanes_member(Symbol p,void *data) {
  Symbol *v=data,h=v[0],vertical=v[1],sides[4],bounds[4];exterior_sides(h,vertical,sides,bounds);
  Symbol rectangle=term(require_closed_rectangle(topology_state),h,vertical),lt=require_real_less(topology_state);
  Theorem left=topology_chain(proof_congruence(sets.In,proof_refl(p),topology_opened(require_rectangle_exterior(topology_state),h,vertical)),plane_complement_member(p,rectangle));
  Theorem closed=closed_rectangle_member(h,vertical,p);
  left=topology_chain(left,proof_congruence(boolean.And,proof_refl(set_in(p,require_complex_set(topology_state))),proof_diagonal_congruence(boolean.Not,closed)));
  unsigned directions[]={0,2,1,3};Theorem members[4];Symbol atoms[5]={set_in(p,require_complex_set(topology_state))};
  for(unsigned i=0;i<4;++i){
    members[i]=halfplane_member(halfplane_operation(directions[i]),bounds[i],p);ThmBody conjunction=topology_application(get_thm(members[i])->f,boolean.And),order=topology_application(conjunction.y,lt);
    Theorem negated=topology_opened(lt,order.x,order.y);atoms[i+1]=topology_application(get_thm(negated)->f,boolean.Not).x;
    members[i]=topology_chain(members[i],proof_congruence(boolean.And,proof_refl(conjunction.x),negated));
  }
  Theorem right=topology_chain(set_union2_membership(p,set_union2(sides[0],sides[1]),set_union2(sides[2],sides[3])),proof_congruence(boolean.Or,set_union2_membership(p,sides[0],sides[1]),set_union2_membership(p,sides[2],sides[3])));
  right=topology_chain(right,proof_congruence(boolean.Or,proof_congruence(boolean.Or,members[0],members[1]),proof_congruence(boolean.Or,members[2],members[3])));
  return topology_chain(topology_chain(left,boolean_equation(get_thm(left)->f,get_thm(right)->f,5,atoms)),proof_symm(right));
}
static void exterior_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold grid[5],FolFold extra[5],FolFold named[7]) {
  cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol ops[]={require_rectangle_exterior(topology_state),require_closed_rectangle(topology_state),require_plane_complement(topology_state),require_right_halfplane(topology_state),require_left_halfplane(topology_state),require_upper_halfplane(topology_state),require_lower_halfplane(topology_state)};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
}
static void exterior_end(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold grid[5],FolFold extra[5],FolFold named[7]) {
  for(int i=6;i>=0;--i)fol_fold_end(named+i);
  cell_end_scopes(folds,coordinates,axis,grid,extra);
}
static Theorem rectangle_exterior_halfplanes(void) {
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];exterior_scopes(folds,coordinates,axis,grid,extra,named);
  Symbol sides[4],bounds[4],v[]={X,Y};exterior_sides(X,Y,sides,bounds);
  Theorem result=set_equal_membership_fact(term(require_rectangle_exterior(topology_state),X,Y),set_union2(set_union2(sides[0],sides[1]),set_union2(sides[2],sides[3])),exterior_halfplanes_member,v);
  exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}
static Theorem halfplane_pair_coordinates(unsigned direction,Symbol bound,Symbol u,Symbol v) {
  Symbol pair=term(require_complex_pair(topology_state),u,v),op=halfplane_operation(direction),lt=require_real_less(topology_state),coordinate=direction/2?v:u;bool upper=direction%2;
  Theorem result=halfplane_member(op,bound,pair);Symbol remainder=topology_application(get_thm(result)->f,boolean.And).y;
  Theorem typed=topology_chain(complex_truth(topology_state,"cpx-pair-valid",u,v),proof_symm(complex_equation(topology_state,"cpx-set-membership",pair,pair)));
  result=topology_chain(result,proof_congruence(boolean.And,proof_symm(typed),proof_refl(remainder)));
  result=topology_chain(result,boolean_equation(get_thm(result)->f,remainder,1,&remainder));
  Theorem axis=complex_equation(topology_state,direction/2?"cpx-pair-imag":"cpx-pair-real",u,v);
  Theorem change=upper?proof_congruence(lt,axis,proof_refl(bound)):proof_congruence(lt,proof_refl(bound),axis);
  change=topology_chain(change,upper?lt_first_normalized(coordinate,bound):comparison_second_normalized(lt,bound,coordinate));
  return topology_chain(result,change);
}
static Theorem connected_union_at(Symbol a,Symbol b,Symbol p,Theorem ca,Theorem cb,Theorem pa,Theorem pb) {
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(pa,pb),set_intersection_membership(p,a,b));
  Theorem nonempty=set_member_nonempty(set_intersect2(a,b),p,member);
  return topology_implication("connected-union",a,b,bool_implications_conjoin(bool_implications_conjoin(ca,cb),nonempty));
}
static Theorem rectangle_exterior_connected(void) {
  const char *deps[]={"rectangle-exterior-halfplanes","right-halfplane-path-connected","upper-halfplane-path-connected","left-halfplane-path-connected","lower-halfplane-path-connected","path-connected","connected-union"};
  for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],conn;exterior_scopes(folds,coordinates,axis,grid,extra,named);fol_fold_begin(&conn,require_plane_connected(topology_state));
  Symbol sides[4],bounds[4];exterior_sides(X,Y,sides,bounds);Theorem connected[4];unsigned directions[]={0,2,1,3};
  for(unsigned i=0;i<4;++i)connected[i]=topology_implication("path-connected",sides[i],sides[i],logic_from_truth(boolean.True,topology_truth(deps[i+1],bounds[i],bounds[i])));
  Symbol corners[3];Theorem memberships[3][2];unsigned indices[3][2]={{0,1},{2,3},{0,3}};
  for(unsigned j=0;j<3;++j){
    unsigned a=indices[j][0],b=indices[j][1];Symbol radius=coordinate_enclosure_radius(bounds[a],bounds[b]),negative=unary(require_real_neg(topology_state),radius),u=directions[a]%2?negative:radius,v=directions[b]%2?negative:radius;
    corners[j]=term(require_complex_pair(topology_state),u,v);Theorem enclosure=logic_from_truth(boolean.True,coordinate_enclosure(bounds[a],bounds[b])),each[]={logic_and_left(enclosure),logic_and_right(enclosure)};
    for(unsigned k=0;k<2;++k){unsigned i=indices[j][k];Theorem order=directions[i]%2?logic_and_left(each[k]):logic_and_right(each[k]);memberships[j][k]=logic_rewrite_reverse(order,halfplane_pair_coordinates(directions[i],bounds[i],u,v));}
  }
  Symbol first=set_union2(sides[0],sides[1]),second=set_union2(sides[2],sides[3]);
  Theorem a=connected_union_at(sides[0],sides[1],corners[0],connected[0],connected[1],memberships[0][0],memberships[0][1]);
  Theorem b=connected_union_at(sides[2],sides[3],corners[1],connected[2],connected[3],memberships[1][0],memberships[1][1]);
  Theorem pa=logic_rewrite_reverse(logic_or_intro(memberships[2][0],set_in(corners[2],sides[1]),false),set_union2_membership(corners[2],sides[0],sides[1]));
  Theorem pb=logic_rewrite_reverse(logic_or_intro(memberships[2][1],set_in(corners[2],sides[2]),true),set_union2_membership(corners[2],sides[2],sides[3]));
  Theorem result=connected_union_at(first,second,corners[2],a,b,pa,pb),equal=logic_from_truth(boolean.True,topology_truth("rectangle-exterior-halfplanes",X,Y));
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(equal),unary(require_plane_connected(topology_state),context.Bvar0));
  result=logic_eq_rewrite(topology_matched(result,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  result=logic_close(result);fol_fold_end(&conn);exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}

static Theorem rectangle_exterior_nonempty(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-exterior-halfplanes"));
  coordinate_enclosure_prepare();
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];exterior_scopes(folds,coordinates,axis,grid,extra,named);
  Symbol sides[4],bounds[4];exterior_sides(X,Y,sides,bounds);Symbol radius=coordinate_enclosure_radius(bounds[0],bounds[0]),p=term(require_complex_pair(topology_state),radius,boolean.False),first=set_union2(sides[0],sides[1]),second=set_union2(sides[2],sides[3]),exterior=term(require_rectangle_exterior(topology_state),X,Y);
  Theorem order=logic_and_right(logic_and_left(logic_from_truth(boolean.True,coordinate_enclosure(bounds[0],bounds[0]))));
  Theorem member=logic_rewrite_reverse(order,halfplane_pair_coordinates(0,bounds[0],radius,boolean.False));
  member=logic_rewrite_reverse(logic_or_intro(member,set_in(p,sides[1]),false),set_union2_membership(p,sides[0],sides[1]));
  member=logic_rewrite_reverse(logic_or_intro(member,set_in(p,second),false),set_union2_membership(p,first,second));
  Theorem equal=logic_from_truth(boolean.True,topology_truth("rectangle-exterior-halfplanes",X,Y)),change=topology_guarded_argument(sets.In,logic_eq_symmetry(equal),p,true);
  member=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem result=logic_close(set_member_nonempty(exterior,p,topology_matched(member,set_in(p,exterior))));
  exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}

static Theorem rectangle_exterior_component(void) {
  const char *deps[]={"rectangle-exterior-connected","rectangle-exterior-nonempty","plane-complement-antitone","connected-subset-component"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],componentFold;exterior_scopes(folds,coordinates,axis,grid,extra,named);fol_fold_begin(&componentFold,require_path_component(topology_state));
  Symbol exterior=term(require_rectangle_exterior(topology_state),boolean.P0,boolean.P1),rectangle=term(require_closed_rectangle(topology_state),boolean.P0,boolean.P1),outside=unary(require_plane_complement(topology_state),Y),open=require_plane_open(topology_state);
  Symbol g=term(boolean.And,unary(open,outside),set_subset(Y,rectangle));Theorem given=logic_assume(g);
  Theorem inclusion=topology_implication("plane-complement-antitone",Y,rectangle,logic_and_right(given));
  inclusion=logic_rewrite(inclusion,proof_congruence(sets.Subset,proof_symm(topology_opened(require_rectangle_exterior(topology_state),boolean.P0,boolean.P1)),proof_refl(outside)));
  Theorem nonempty=logic_from_truth(g,topology_truth("rectangle-exterior-nonempty",boolean.P0,boolean.P1));
  Symbol p=set_nonempty_witness(exterior);Theorem member=bool_implication_transitive(topology_matched(nonempty,unary(boolean.Not,eq_value(exterior,boolean.False))),set_nonempty_member(exterior));
  Theorem connected=logic_from_truth(g,topology_truth("rectangle-exterior-connected",boolean.P0,boolean.P1));
  Theorem result=topology_implication("connected-subset-component",term(boolean.Pair,p,exterior),outside,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(connected,bool_implications_conjoin(inclusion,member))));
  Theorem outsideMember=topology_subset_member(p,exterior,outside,inclusion,member);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("rectangle-exterior-component")->recipe),goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  result=fol_exists_intro(goal,p,bool_implications_conjoin(outsideMember,result));result=walk_finish("rectangle-exterior-component",result);
  fol_fold_end(&componentFold);exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}
static Theorem rectangle_other_components_inside(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-component-common-point"));require_topology_theorem(topology_state,jordan_challenge("path-component-subset"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],componentFold;exterior_scopes(folds,coordinates,axis,grid,extra,named);
  Symbol component=require_path_component(topology_state);fol_fold_begin(&componentFold,component);
  Symbol exterior=term(require_rectangle_exterior(topology_state),boolean.P0,boolean.P1),rectangle=term(require_closed_rectangle(topology_state),boolean.P0,boolean.P1),set=unary(boolean.P0,Y),outside=unary(require_plane_complement(topology_state),set),p=unary(boolean.P0,unary(boolean.P1,Y)),q=unary(boolean.P1,unary(boolean.P1,Y)),first=term(component,p,outside),second=term(component,q,outside);
  Symbol g=term(boolean.And,set_subset(exterior,first),unary(boolean.Not,eq_value(first,second))),w=set_subset_witness(second,rectangle),h=term(boolean.And,g,set_in(w,second)),k=term(boolean.And,h,unary(boolean.Not,set_in(w,rectangle)));
  Theorem member=logic_extract(k,set_in(w,second)),sub=logic_from_truth(k,topology_truth("path-component-subset",q,outside));
  /* Older saved derivations may expose the component's select body. */
  Theorem aligned=fol_match(get_thm(sub)->y,set_subset(second,outside));
  if(aligned)sub=logic_rewrite(sub,aligned);
  else {
    Theorem foldComponent=proof_congruence(sets.Subset,proof_symm(topology_opened(component,q,outside)),proof_refl(outside));
    sub=logic_rewrite(topology_matched(sub,get_thm(foldComponent)->out),foldComponent);
  }
  Theorem outsideMember=topology_subset_member(w,second,outside,sub,member),typed=logic_and_left(logic_rewrite(outsideMember,plane_complement_member(w,set)));
  Theorem exteriorMember=logic_rewrite_reverse(bool_implications_conjoin(typed,logic_and_right(logic_assume(k))),plane_complement_member(w,rectangle));
  exteriorMember=logic_rewrite(exteriorMember,proof_congruence(sets.In,proof_refl(w),proof_symm(topology_opened(require_rectangle_exterior(topology_state),boolean.P0,boolean.P1))));
  Theorem firstMember=topology_subset_member(w,exterior,first,logic_extract(k,set_subset(exterior,first)),exteriorMember);
  Theorem equal=topology_implication("path-component-common-point",term(boolean.Pair,p,q),term(boolean.Pair,outside,w),bool_implications_conjoin(firstMember,member));
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(equal,logic_extract(k,unary(boolean.Not,eq_value(first,second))),boolean.False));
  Symbol claim=set_in(w,rectangle);Theorem inside=logic_rewrite(denied,boolean_equation(get_thm(denied)->y,claim,1,&claim));
  Theorem result=set_subset_intro(second,rectangle,logic_curry(inside));result=walk_finish("rectangle-other-components-inside",result);
  fol_fold_end(&componentFold);exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}

/* A single strict coordinate inequality has the same local ball proof as an
 * open rectangle; sharing this proof avoids four copies of radius arithmetic. */
static Theorem halfplane_open(unsigned direction,Symbol bound) {
  Symbol op=halfplane_operation(direction),set=unary(op,bound),sub=require_real_sub(topology_state),neg=require_real_neg(topology_state),lt=require_real_less(topology_state),abs=require_real_abs(topology_state);
  OpenGoal goal=open_goal(set);Symbol p=goal.point,g=term(boolean.And,boolean.True,set_in(p,set)),c=unary(direction/2?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p);
  Theorem member=fol_rewrite(logic_and_right(logic_assume(g)),halfplane_member(op,bound,p));bool upper=direction%2;
  Symbol small=upper?c:bound,large=upper?bound:c,radius=term(sub,large,small),ball=term(require_plane_ball(topology_state),p,radius);
  Theorem positive=strict_add(small,large,unary(neg,small),logic_and_right(member));
  positive=fol_rewrite(positive,proof_congruence(lt,real_eq("real-add-inverse",small,small),proof_symm(topology_opened(sub,large,small))));
  Symbol w=set_subset_witness(ball,set),h=term(boolean.And,g,set_in(w,ball)),q=unary(direction/2?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),w),difference=term(sub,q,c);
  Theorem inBall=logic_and_right(logic_assume(h)),near=topology_implication("ball-point-coordinates",w,term(boolean.Pair,p,radius),inBall),close=direction/2?logic_and_right(near):logic_and_left(near);
  Theorem signedBound=topology_weak_strict(upper?difference:unary(neg,difference),unary(abs,difference),radius,logic_from_truth(h,abs_bound(difference,!upper)),close),order;
  if(upper)order=difference_cancel(q,bound,c,signedBound);
  else {
    signedBound=fol_rewrite(signedBound,proof_congruence(lt,subtract_swap(q,c),proof_refl(radius)));
    signedBound=strict_negation(term(sub,c,q),term(sub,c,bound),signedBound);
    signedBound=fol_rewrite(signedBound,proof_congruence(lt,subtract_swap(c,bound),subtract_swap(c,q)));
    order=difference_cancel(bound,q,c,signedBound);
  }
  Theorem typed=logic_and_left(fol_rewrite(inBall,ball_membership(w,p,radius))),at=fol_rewrite_reverse(bool_implications_conjoin(typed,order),halfplane_member(op,bound,w));
  Theorem subset=set_subset_intro(ball,set,logic_curry(at)),valid=logic_from_truth(g,real_truth(topology_state,"real-sub-valid",large,small));
  Theorem local=fol_exists_intro(goal.local,radius,bool_implications_conjoin(bool_implications_conjoin(valid,positive),subset));
  Theorem def=topology_opened(op,bound,bound);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem ambient=topology_chain(proof_equation(set_select_subset(sel.x,sel.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(sel.x)));
  return logic_close(open_finish(goal,logic_from_truth(boolean.True,ambient),local));
}
static Theorem closed_rectangle_closed(void) {
  const char *deps[]={"ball-point-coordinates","rectangle-exterior-halfplanes","open-union"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *rd[]={"real-sub-valid","real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-neg-valid","real-le-transitive"};for(unsigned i=0;i<sizeof(rd)/sizeof(*rd);++i)require_real_theorem(topology_state,real_challenge(rd[i]));
  (void)real_order_negated(topology_state,X,Y,logic_assume(term(require_real_le(topology_state),X,Y)));
  FolFold base[12],coordinates[8],axis[3],grid[5],extra[5],named[7],opens[4],more[4];exterior_scopes(base,coordinates,axis,grid,extra,named);open_scopes(opens);
  FolOperator ops[]={{require_real_sub(topology_state),0,2},{require_real_neg(topology_state),0,1},{require_real_abs(topology_state),0,1},{require_plane_closed(topology_state),0,1}};fol_operators_begin(more,4,ops);
  Symbol sides[4],bounds[4];exterior_sides(X,Y,sides,bounds);unsigned directions[]={0,2,1,3};Theorem opened[4];for(unsigned i=0;i<4;++i)opened[i]=logic_from_truth(boolean.True,halfplane_open(directions[i],bounds[i]));
  Theorem first=topology_implication("open-union",sides[0],sides[1],bool_implications_conjoin(opened[0],opened[1])),second=topology_implication("open-union",sides[2],sides[3],bool_implications_conjoin(opened[2],opened[3]));
  Theorem all=topology_implication("open-union",set_union2(sides[0],sides[1]),set_union2(sides[2],sides[3]),bool_implications_conjoin(first,second));
  all=fol_eq_rewrite_bounded(all,topology_guarded_argument(require_plane_open(topology_state),logic_eq_symmetry(logic_from_truth(boolean.True,topology_truth("rectangle-exterior-halfplanes",X,Y))),X,false),NULL);
  Symbol rectangle=term(require_closed_rectangle(topology_state),X,Y);all=fol_rewrite(all,proof_diagonal_congruence(require_plane_open(topology_state),topology_opened(require_rectangle_exterior(topology_state),X,Y)));
  Theorem def=topology_opened(require_closed_rectangle(topology_state),X,Y);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));Theorem typed=topology_chain(proof_equation(set_select_subset(sel.x,sel.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(sel.x)));
  Theorem result=logic_close(fol_rewrite_reverse(bool_implications_conjoin(logic_from_truth(boolean.True,typed),all),topology_opened(require_plane_closed(topology_state),rectangle,rectangle)));
  fol_operators_end(more,4);close_open_scopes(opens);exterior_end(base,coordinates,axis,grid,extra,named);return result;
}
