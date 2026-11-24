static void rectangle_bounds_prepare(void) {
  coordinate_enclosure_prepare();require_topology_theorem(topology_state,jordan_challenge("absolute-strict-upper"));require_topology_theorem(topology_state,jordan_challenge("maximum-strict-upper"));
  const char *complexDeps[]={"cpx-real-projection","cpx-real-imag-zero","cpx-pair-valid","cpx-set-membership","cpx-pair-real"};
  for(unsigned i=0;i<5;++i)require_complex_theorem(topology_state,complex_challenge(complexDeps[i]));
  require_real_theorem(topology_state,real_challenge("real-max-valid"));
}
static Theorem origin_ball_member_schema(Symbol p,Symbol r,Symbol unused) {
  (void)unused;Symbol z=boolean.False,re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state),max=require_real_max(topology_state),lt=require_real_less(topology_state);
  Theorem realZero=topology_chain(proof_diagonal_congruence(re,proof_symm(zero_normalized())),complex_equation(topology_state,"cpx-real-projection",z,z));realZero=topology_chain(realZero,zero_normalized());
  Theorem imagZero=topology_chain(proof_diagonal_congruence(im,proof_symm(zero_normalized())),complex_equation(topology_state,"cpx-real-imag-zero",z,z));
  Theorem axes[2];Symbol coords[]={unary(re,p),unary(im,p)};
  for(unsigned i=0;i<2;++i){Theorem delta=topology_chain(proof_congruence(sub,proof_refl(coords[i]),i?imagZero:realZero),real_subtract_zero(topology_state,coords[i]));axes[i]=topology_chain(proof_diagonal_congruence(abs,delta),abs_input_normalized(coords[i]));}
  Theorem distance=topology_chain(distance_coordinates(p,z),proof_congruence(max,axes[0],axes[1]));
  Theorem bound=topology_chain(proof_congruence(lt,distance,proof_refl(r)),maximum_strict_upper(unary(abs,coords[0]),unary(abs,coords[1]),r));
  return topology_chain(ball_membership(p,z,r),proof_congruence(boolean.And,proof_refl(set_in(p,require_complex_set(topology_state))),bound));
}
static Theorem origin_ball_member(Symbol p,Symbol r) {
  static const ProofRecipe recipe={.library=true,.name="topology origin ball membership.v1",.arity=2,.equation=true,.derive=origin_ball_member_schema};
  return proof_recipe_apply(&recipe,p,r,Y);
}
static Theorem symmetric_interval_absolute(Symbol value,Symbol r,Theorem lower,Theorem upper) {
  Symbol neg=require_real_neg(topology_state),lt=require_real_less(topology_state);
  Theorem reverse=strict_negation(unary(neg,r),value,lower);
  reverse=logic_rewrite(reverse,proof_congruence(lt,proof_refl(unary(neg,value)),real_negation_twice(topology_state,r)));
  reverse=logic_rewrite(reverse,comparison_second_normalized(lt,unary(neg,value),r));
  return logic_rewrite_reverse(bool_implications_conjoin(upper,reverse),topology_exact_truth(topology_truth("absolute-strict-upper",value,r)));
}
static Theorem closed_rectangle_bounded(void) {
  rectangle_bounds_prepare();FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],boundFold;exterior_scopes(folds,coordinates,axis,grid,extra,named);fol_fold_begin(&boundFold,require_plane_bounded(topology_state));
  Symbol a[]={boolean.P0,unary(boolean.P0,Y)},b[]={boolean.P1,unary(boolean.P1,Y)},r[2],neg=require_real_neg(topology_state),abs=require_real_abs(topology_state),max=require_real_max(topology_state),rectangle=term(require_closed_rectangle(topology_state),X,Y);Theorem enclosure[2];
  for(unsigned i=0;i<2;++i){r[i]=coordinate_enclosure_radius(a[i],b[i]);enclosure[i]=logic_from_truth(boolean.True,coordinate_enclosure(a[i],b[i]));}
  Symbol radius=term(max,r[0],r[1]),ball=term(require_plane_ball(topology_state),boolean.False,radius),p=set_subset_witness(rectangle,ball),g=term(boolean.And,boolean.True,set_in(p,rectangle));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(g)),closed_rectangle_member(X,Y,p)),coords=logic_and_right(parts),bounds[2];
  for(unsigned i=0;i<2;++i){
    Symbol c=unary(i?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p);Theorem sides=i?logic_and_right(coords):logic_and_left(coords),interval=logic_weaken(g,enclosure[i]);
    Theorem lower=topology_strict_weak(unary(neg,r[i]),a[i],c,logic_and_left(logic_and_left(interval)),logic_and_left(sides));
    Theorem upper=topology_weak_strict(c,b[i],r[i],logic_and_right(sides),logic_and_right(logic_and_right(interval)));
    Theorem absolute=symmetric_interval_absolute(c,r[i],lower,upper);
    bounds[i]=topology_strict_weak(unary(abs,c),r[i],radius,absolute,logic_from_truth(g,max_bound(r[0],r[1],i)));
  }
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(bounds[0],bounds[1])),origin_ball_member(p,radius));
  Theorem inclusion=set_subset_intro(rectangle,ball,logic_curry(member));
  Theorem first=logic_and_left(enclosure[0]),absolute=symmetric_interval_absolute(a[0],r[0],logic_and_left(first),logic_and_right(first));
  Theorem positive=topology_weak_strict(boolean.False,unary(abs,a[0]),r[0],logic_from_truth(boolean.True,abs_nonnegative(a[0])),absolute);
  positive=topology_strict_weak(boolean.False,r[0],radius,positive,logic_from_truth(boolean.True,max_bound(r[0],r[1],false)));
  Theorem real=logic_from_truth(boolean.True,real_truth(topology_state,"real-max-valid",r[0],r[1]));
  Theorem result=logic_close(bounded_intro(rectangle,radius,real,positive,inclusion));
  fol_fold_end(&boundFold);exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}
static Theorem rectangle_exterior_unbounded(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-exterior-halfplanes"));rectangle_bounds_prepare();
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],boundFold;exterior_scopes(folds,coordinates,axis,grid,extra,named);Symbol bounded=require_plane_bounded(topology_state);fol_fold_begin(&boundFold,bounded);
  Symbol exterior=term(require_rectangle_exterior(topology_state),X,Y),g=term(boolean.And,boolean.True,unary(bounded,exterior));
  Theorem ex=logic_rewrite(logic_and_right(logic_assume(g)),topology_opened(bounded,exterior,exterior));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem facts=fol_exists_eliminate(ex),inclusion=logic_and_right(facts);
  Symbol sides[4],limits[4];exterior_sides(X,Y,sides,limits);Symbol t=coordinate_enclosure_radius(limits[0],r),p=term(require_complex_pair(topology_state),t,boolean.False),ball=term(require_plane_ball(topology_state),boolean.False,r);
  Theorem enclosure=logic_from_truth(g,coordinate_enclosure(limits[0],r)),above=logic_and_right(logic_and_right(enclosure));
  Theorem member=logic_rewrite_reverse(logic_and_right(logic_and_left(enclosure)),halfplane_pair_coordinates(0,limits[0],t,boolean.False));
  Symbol first=set_union2(sides[0],sides[1]),second=set_union2(sides[2],sides[3]);
  member=logic_rewrite_reverse(logic_or_intro(member,set_in(p,sides[1]),false),set_union2_membership(p,sides[0],sides[1]));
  member=logic_rewrite_reverse(logic_or_intro(member,set_in(p,second),false),set_union2_membership(p,first,second));
  Theorem equal=logic_from_truth(g,topology_truth("rectangle-exterior-halfplanes",X,Y)),change=topology_guarded_argument(sets.In,logic_eq_symmetry(equal),p,true);
  member=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem inBall=topology_subset_member(p,exterior,ball,topology_matched(inclusion,set_subset(exterior,ball)),topology_matched(member,set_in(p,exterior)));
  Theorem upper=logic_and_left(logic_and_right(logic_rewrite(inBall,origin_ball_member(p,r))));
  Symbol abs=require_real_abs(topology_state),lt=require_real_less(topology_state);
  Theorem value=topology_chain(proof_diagonal_congruence(abs,complex_equation(topology_state,"cpx-pair-real",t,boolean.False)),abs_input_normalized(t));
  upper=logic_rewrite(upper,proof_congruence(lt,value,proof_refl(r)));
  upper=topology_weak_strict(t,unary(abs,t),r,logic_from_truth(g,abs_bound(t,false)),upper);
  Theorem impossible=logic_contradiction(topology_strict_to_weak(r,t,above),logic_rewrite(upper,topology_opened(lt,t,r)),boolean.False);
  Theorem result=logic_close(topology_negate_after_contradiction(impossible));fol_fold_end(&boundFold);exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}

static Theorem rectangle_unbounded_component(void) {
  const char *deps[]={"rectangle-exterior-component","rectangle-other-components-inside","closed-rectangle-bounded","rectangle-exterior-unbounded","bounded-subset"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],componentFold,boundFold;exterior_scopes(folds,coordinates,axis,grid,extra,named);
  Symbol component=require_path_component(topology_state),bounded=require_plane_bounded(topology_state);fol_fold_begin(&componentFold,component);fol_fold_begin(&boundFold,bounded);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("rectangle-unbounded-component")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x,outside=unary(require_plane_complement(topology_state),Y),exterior=term(require_rectangle_exterior(topology_state),boolean.P0,boolean.P1),rectangle=term(require_closed_rectangle(topology_state),boolean.P0,boolean.P1);
  Theorem ex=topology_implication("rectangle-exterior-component",X,Y,logic_assume(g));Symbol p=fol_witness(get_thm(ex)->y,true),first=term(component,p,outside);Theorem chosen=fol_exists_eliminate(ex),included=logic_and_right(chosen);
  Theorem unbounded=logic_from_truth(g,topology_truth("rectangle-exterior-unbounded",boolean.P0,boolean.P1));
  Symbol h=term(boolean.And,g,unary(bounded,first));
  Theorem impossible=topology_implication("bounded-subset",first,exterior,bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,included)));
  Theorem firstUnbounded=topology_negate_after_contradiction(logic_contradiction(impossible,topology_matched(logic_weaken(h,unbounded),unary(boolean.Not,unary(bounded,exterior))),boolean.False));
  ThmBody goalBody=topology_application(get_thm(fol_evaluate(p,fol_body(law.y,true)))->f,boolean.And),tail=topology_application(goalBody.y,boolean.And);Symbol all=tail.y,q=fol_witness(all,false),second=term(component,q,outside);ThmBody at=topology_application(get_thm(fol_evaluate(q,fol_body(all,false)))->f,boolean.Impl);
  h=term(boolean.And,g,at.x);Symbol unequal=unary(boolean.Not,eq_value(first,second)),k=term(boolean.And,h,unequal);
  Theorem inside=topology_implication("rectangle-other-components-inside",X,term(boolean.Pair,Y,term(boolean.Pair,p,q)),bool_implications_conjoin(logic_weaken(k,included),logic_and_right(logic_assume(k))));
  Theorem rectangleBounded=logic_from_truth(k,topology_truth("closed-rectangle-bounded",boolean.P0,boolean.P1));
  Theorem otherBounded=topology_implication("bounded-subset",rectangle,second,bool_implications_conjoin(rectangleBounded,inside));
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(otherBounded,topology_matched(logic_extract(k,at.x),unary(boolean.Not,unary(bounded,second))),boolean.False));
  Symbol equality=eq_value(first,second);Theorem equal=logic_rewrite(denied,boolean_equation(get_thm(denied)->y,equality,1,&equality));
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(equal,at.y)));
  Theorem result=fol_exists_intro(law.y,p,bool_implications_conjoin(logic_and_left(chosen),bool_implications_conjoin(firstUnbounded,every)));
  fol_fold_end(&boundFold);fol_fold_end(&componentFold);exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}

static Theorem origin_ball_square(bool closed) {
  rectangle_bounds_prepare();FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];exterior_scopes(folds,coordinates,axis,grid,extra,named);
  Symbol neg=require_real_neg(topology_state),lt=require_real_less(topology_state),radius=X,minus=unary(neg,radius),span=term(boolean.Pair,minus,radius),square=term(closed?require_closed_rectangle(topology_state):require_open_rectangle(topology_state),span,span),ball=term(require_plane_ball(topology_state),boolean.False,radius);
  Symbol p=set_subset_witness(ball,square),g=term(boolean.And,boolean.True,set_in(p,ball));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(g)),origin_ball_member(p,radius)),bounds[2],absolute=logic_and_right(parts);
  for(unsigned i=0;i<2;++i){
    Symbol c=unary(i?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p),ac=unary(require_real_abs(topology_state),c);
    Theorem upper=i?logic_and_right(absolute):logic_and_left(absolute);
    Theorem lo=topology_weak_strict(unary(neg,c),ac,radius,logic_from_truth(g,abs_bound(c,true)),upper);
    lo=strict_negation(unary(neg,c),radius,lo);
    lo=logic_rewrite(lo,proof_congruence(lt,proof_refl(minus),real_negation_twice(topology_state,c)));
    lo=logic_rewrite(lo,comparison_second_normalized(lt,minus,c));
    Theorem hi=topology_weak_strict(c,ac,radius,logic_from_truth(g,abs_bound(c,false)),upper);
    bounds[i]=bool_implications_conjoin(closed?topology_strict_to_weak(minus,c,lo):lo,closed?topology_strict_to_weak(c,radius,hi):hi);
  }
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(bounds[0],bounds[1])),closed?closed_rectangle_member(span,span,p):rectangle_member(span,span,p));
  Theorem result=logic_close(set_subset_intro(ball,square,logic_curry(member)));
  exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}
static Theorem origin_ball_closed_square(void){return origin_ball_square(true);}
static Theorem origin_ball_open_square(void){return origin_ball_square(false);}
static Theorem bounded_square_enclosure_common(bool closed) {
  const char *source=closed?"origin-ball-closed-square":"origin-ball-open-square";
  require_topology_theorem(topology_state,jordan_challenge(source));
  FolFold negFold;fol_fold_begin(&negFold,require_real_neg(topology_state));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],boundFold;exterior_scopes(folds,coordinates,axis,grid,extra,named);Symbol bounded=require_plane_bounded(topology_state);fol_fold_begin(&boundFold,bounded);
  Symbol g=unary(bounded,X);Theorem ex=logic_rewrite(logic_assume(g),topology_opened(bounded,X,X));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem facts=fol_exists_eliminate(ex);
  Symbol span=term(boolean.Pair,unary(require_real_neg(topology_state),r),r),square=term(closed?require_closed_rectangle(topology_state):require_open_rectangle(topology_state),span,span),ball=term(require_plane_ball(topology_state),boolean.False,r);
  Theorem inclusion=topology_subset_chain(X,ball,square,logic_and_right(facts),logic_from_truth(g,topology_truth(source,r,r)));
  Symbol challenge=definition_require(topology_state,&jordan_challenge(closed?"bounded-square-enclosure":"bounded-open-square-enclosure")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Theorem body=bool_implications_conjoin(logic_and_left(facts),inclusion);
  body=topology_matched(body,get_thm(fol_evaluate(r,fol_body(law.y,true)))->f);
  Theorem result=fol_exists_intro(law.y,r,body);
  fol_fold_end(&boundFold);exterior_end(folds,coordinates,axis,grid,extra,named);fol_fold_end(&negFold);return result;
}
static Theorem bounded_square_enclosure(void){return bounded_square_enclosure_common(true);}
static Theorem bounded_open_square_enclosure(void){return bounded_square_enclosure_common(false);}
static Theorem grid_polygon_enclosure(void) {
  const char *deps[]={"grid-polygon-compact","compact-bounded","bounded-open-square-enclosure"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  Symbol g=term(require_grid_polygon(topology_state),X,Y),trace=unary(require_polygon_trace(topology_state),X);
  Theorem compact=topology_implication("grid-polygon-compact",X,Y,logic_assume(g));
  Theorem bounded=topology_implication("compact-bounded",trace,Y,compact);
  return topology_implication("bounded-open-square-enclosure",trace,Y,bounded);
}
static Theorem bounded_unbounded_component(void) {
  require_topology_theorem(topology_state,jordan_challenge("bounded-square-enclosure"));require_topology_theorem(topology_state,jordan_challenge("rectangle-unbounded-component"));
  FolFold negFold;fol_fold_begin(&negFold,require_real_neg(topology_state));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],componentFold,boundFold;exterior_scopes(folds,coordinates,axis,grid,extra,named);fol_fold_begin(&componentFold,require_path_component(topology_state));fol_fold_begin(&boundFold,require_plane_bounded(topology_state));
  Symbol outside=unary(require_plane_complement(topology_state),X),g=term(boolean.And,unary(require_plane_open(topology_state),outside),unary(require_plane_bounded(topology_state),X));
  Theorem ex=topology_implication("bounded-square-enclosure",X,Y,logic_and_right(logic_assume(g)));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem facts=fol_exists_eliminate(ex);
  Symbol span=term(boolean.Pair,unary(require_real_neg(topology_state),r),r);
  Theorem result=topology_implication("rectangle-unbounded-component",term(boolean.Pair,span,span),X,bool_implications_conjoin(logic_and_left(logic_assume(g)),logic_and_right(facts)));
  fol_fold_end(&boundFold);fol_fold_end(&componentFold);exterior_end(folds,coordinates,axis,grid,extra,named);fol_fold_end(&negFold);return result;
}
static Theorem compact_unbounded_component(void) {
  const char *deps[]={"compact-closed","compact-bounded","bounded-unbounded-component"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],compactFold;exterior_scopes(folds,coordinates,axis,grid,extra,named);Symbol compact=require_plane_compact(topology_state),closed=require_plane_closed(topology_state);fol_fold_begin(&compactFold,compact);
  Symbol g=unary(compact,X);Theorem c=topology_implication("compact-closed",X,Y,logic_assume(g));
  Theorem open=logic_and_right(fol_rewrite(c,topology_opened(closed,X,X))),bounded=topology_implication("compact-bounded",X,Y,logic_assume(g));
  Theorem result=topology_implication("bounded-unbounded-component",X,Y,bool_implications_conjoin(open,bounded));
  fol_fold_end(&compactFold);exterior_end(folds,coordinates,axis,grid,extra,named);return result;
}
static Theorem grid_polygon_unbounded_component(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-compact"));require_topology_theorem(topology_state,jordan_challenge("compact-unbounded-component"));
  Symbol g=term(require_grid_polygon(topology_state),X,Y),trace=unary(require_polygon_trace(topology_state),X);
  return topology_implication("compact-unbounded-component",trace,Y,topology_implication("grid-polygon-compact",X,Y,logic_assume(g)));
}

static Theorem closed_rectangle_open_square_enclosure(void) {
  require_topology_theorem(topology_state,jordan_challenge("closed-rectangle-bounded"));
  require_topology_theorem(topology_state,jordan_challenge("bounded-open-square-enclosure"));
  Symbol rectangle=term(require_closed_rectangle(topology_state),X,Y);
  Theorem bounded=logic_from_truth(boolean.True,topology_truth("closed-rectangle-bounded",X,Y));
  return logic_close(topology_implication("bounded-open-square-enclosure",rectangle,Y,bounded));
}

static Theorem bounded_nested_squares(void) {
  require_topology_theorem(topology_state,jordan_challenge("bounded-square-enclosure"));
  require_topology_theorem(topology_state,jordan_challenge("closed-rectangle-open-square-enclosure"));
  FolFold base[12],coordinates[8],axis[3],grid[5],extra[5],named[7];exterior_scopes(base,coordinates,axis,grid,extra,named);
  Symbol ops[]={require_real_neg(topology_state),require_closed_rectangle(topology_state),require_open_rectangle(topology_state),require_plane_bounded(topology_state)};FolFold folds[4];
  for(unsigned i=0;i<4;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol g=unary(require_plane_bounded(topology_state),X);Theorem first=topology_implication("bounded-square-enclosure",X,Y,logic_assume(g));Symbol r=fol_witness(get_thm(first)->y,true);Theorem inner=fol_exists_eliminate(first);
  Symbol span=term(boolean.Pair,unary(require_real_neg(topology_state),r),r);
  Theorem second=logic_from_truth(g,topology_truth("closed-rectangle-open-square-enclosure",span,span));Symbol outer=fol_witness(get_thm(second)->y,true);Theorem enclosing=fol_exists_eliminate(second);
  Symbol pair=term(boolean.Pair,r,outer),challenge=definition_require(topology_state,&jordan_challenge("bounded-nested-squares")->recipe),goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem body=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(inner),logic_and_left(enclosing)),bool_implications_conjoin(logic_and_right(inner),logic_and_right(enclosing)));
  Theorem result=fol_exists_intro(goal,pair,topology_matched(body,get_thm(fol_evaluate(pair,fol_body(goal,true)))->f));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  exterior_end(base,coordinates,axis,grid,extra,named);return result;
}
