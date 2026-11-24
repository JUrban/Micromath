/* An interior point has a ball with radius the minimum of its four gaps.
 * All arithmetic is handled by the existing strict-order recipes. */
static Theorem open_rectangle_open(void) {
  require_topology_theorem(topology_state,jordan_challenge("ball-point-coordinates"));
  const char *deps[]={"real-min-valid","real-min-comm","real-le-min","real-le-linear","real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-neg-valid","real-le-transitive"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],op[4],arithmetic[4];
  cell_scopes(folds,coordinates,axis,grid,extra);open_scopes(op);
  Symbol rectangle=require_open_rectangle(topology_state),set=term(rectangle,X,Y),ball=require_plane_ball(topology_state),sub=require_real_sub(topology_state),neg=require_real_neg(topology_state),lt=require_real_less(topology_state),min=require_real_min(topology_state),abs=require_real_abs(topology_state);
  Symbol arithmeticOps[]={min,sub,neg,abs};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(arithmeticOps[i]);fol_fold_begin(arithmetic+i,arithmeticOps[i]);}
  OpenGoal goal=open_goal(set);Symbol p=goal.point,g=term(boolean.And,boolean.True,set_in(p,set));
  Theorem member=logic_rewrite(logic_and_right(logic_assume(g)),rectangle_member(X,Y,p));
  Theorem bounds=logic_and_right(member),positive[4],side[4]={logic_and_left(logic_and_left(bounds)),logic_and_right(logic_and_left(bounds)),logic_and_left(logic_and_right(bounds)),logic_and_right(logic_and_right(bounds))};
  Symbol coord[]={unary(require_complex_real_part(topology_state),p),unary(require_complex_imag_part(topology_state),p)},ends[]={boolean.P0,boolean.P1,unary(boolean.P0,Y),unary(boolean.P1,Y)},gaps[4];
  for(unsigned i=0;i<4;++i){
    Symbol small=i%2?coord[i/2]:ends[i],large=i%2?ends[i]:coord[i/2];gaps[i]=term(sub,large,small);
    positive[i]=strict_add(small,large,unary(neg,small),side[i]);
    positive[i]=logic_rewrite(positive[i],proof_congruence(lt,real_eq("real-add-inverse",small,small),proof_symm(topology_opened(sub,large,small))));
  }
  Symbol first=term(min,gaps[0],gaps[1]),second=term(min,gaps[2],gaps[3]),radius=term(min,first,second),smallBall=term(ball,p,radius);
  Theorem pos=min_positive(first,second,min_positive(gaps[0],gaps[1],positive[0],positive[1]),min_positive(gaps[2],gaps[3],positive[2],positive[3]));
  Theorem valid=logic_from_truth(g,real_truth(topology_state,"real-min-valid",first,second));
  Symbol w=set_subset_witness(smallBall,set),h=term(boolean.And,g,set_in(w,smallBall));
  Theorem inside=logic_and_right(logic_assume(h)),near=topology_implication("ball-point-coordinates",w,term(boolean.Pair,p,radius),inside),resultBounds[4];
  for(unsigned i=0;i<4;++i){
    Symbol q=unary(i/2?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),w),c=coord[i/2],difference=term(sub,q,c),m=i/2?second:first;
    Theorem close=i/2?logic_and_right(near):logic_and_left(near);
    close=topology_strict_weak(unary(abs,difference),radius,m,close,logic_from_truth(h,min_bound(first,second,i/2)));
    close=topology_strict_weak(unary(abs,difference),m,gaps[i],close,logic_from_truth(h,min_bound(gaps[i&~1u],gaps[(i&~1u)+1],i%2)));
    Theorem signedBound=topology_weak_strict(i%2?difference:unary(neg,difference),unary(abs,difference),gaps[i],logic_from_truth(h,abs_bound(difference,!(i%2))),close);
    if(i%2)resultBounds[i]=difference_cancel(q,ends[i],c,signedBound);
    else {
      signedBound=logic_rewrite(signedBound,proof_congruence(lt,subtract_swap(q,c),proof_refl(gaps[i])));
      signedBound=strict_negation(term(sub,c,q),term(sub,c,ends[i]),signedBound);
      signedBound=logic_rewrite(signedBound,proof_congruence(lt,subtract_swap(c,ends[i]),subtract_swap(c,q)));
      resultBounds[i]=difference_cancel(ends[i],q,c,signedBound);
    }
  }
  Theorem complex=logic_and_left(logic_rewrite(inside,ball_membership(w,p,radius)));
  Theorem membership=rectangle_member(X,Y,w);
  Theorem at=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(complex,bool_implications_conjoin(bool_implications_conjoin(resultBounds[0],resultBounds[1]),bool_implications_conjoin(resultBounds[2],resultBounds[3]))),get_thm(membership)->f),membership);
  Theorem subset=set_subset_intro(smallBall,set,logic_curry(at));
  Theorem local=fol_exists_intro(goal.local,radius,bool_implications_conjoin(bool_implications_conjoin(valid,pos),subset));
  Theorem def=topology_opened(rectangle,X,Y);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem typed=topology_chain(proof_equation(set_select_subset(sel.x,sel.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(sel.x)));
  Theorem result=logic_close(open_finish(goal,logic_from_truth(boolean.True,typed),local));
  for(int i=3;i>=0;--i)fol_fold_end(arithmetic+i);
  close_open_scopes(op);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem closed_rectangle_member(Symbol horizontal,Symbol vertical,Symbol point);
static Theorem rectangle_pair_coordinates(bool closed,Symbol horizontal,Symbol vertical,Symbol coordinates) {
  Symbol a=unary(boolean.P0,coordinates),b=unary(boolean.P1,coordinates),p=term(require_complex_pair(topology_state),a,b),lt=closed?require_real_le(topology_state):require_real_less(topology_state);
  Theorem result=closed?closed_rectangle_member(horizontal,vertical,p):rectangle_member(horizontal,vertical,p);
  Theorem typed=topology_chain(complex_truth(topology_state,"cpx-pair-valid",a,b),proof_symm(complex_equation(topology_state,"cpx-set-membership",p,p)));
  Symbol remainder=topology_application(get_thm(result)->f,boolean.And).y;
  result=topology_chain(result,proof_congruence(boolean.And,proof_symm(typed),proof_refl(remainder)));
  result=topology_chain(result,proof_equation(proof_instantiate(boolean.commutative,boolean.True,remainder)));
  result=topology_chain(result,proof_symm(proof_equation(proof_instantiate(boolean.identity,remainder,Y))));
  Theorem axes[2];Symbol limits[]={horizontal,vertical},values[]={a,b};
  for(unsigned i=0;i<2;++i){
    Symbol lo=unary(boolean.P0,limits[i]),hi=unary(boolean.P1,limits[i]);
    Theorem coordinate=complex_equation(topology_state,i?"cpx-pair-imag":"cpx-pair-real",a,b);
    Theorem lower=topology_chain(proof_congruence(lt,proof_refl(lo),coordinate),comparison_second_normalized(lt,lo,values[i]));
    Theorem upper=topology_chain(proof_congruence(lt,coordinate,proof_refl(hi)),closed?le_first_normalized(values[i],hi):lt_first_normalized(values[i],hi));
    axes[i]=proof_congruence(boolean.And,lower,upper);
  }
  return topology_chain(result,proof_congruence(boolean.And,axes[0],axes[1]));
}
static Theorem rectangle_coordinates_schema(Symbol horizontal,Symbol vertical,Symbol coordinates) {
  return rectangle_pair_coordinates(false,horizontal,vertical,coordinates);
}
static Theorem rectangle_coordinates_at(Symbol horizontal,Symbol vertical,Symbol coordinates) {
  static const ProofRecipe r={.library=true,.name="topology rectangle pair coordinates.v2",.arity=3,.equation=true,.derive=rectangle_coordinates_schema};
  return proof_recipe_apply(&r,horizontal,vertical,coordinates);
}
static Theorem rectangle_coordinates(void) {
  const char *deps[]={"cpx-pair-valid","cpx-set-membership","cpx-pair-real","cpx-pair-imag"};
  for(unsigned i=0;i<4;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Theorem result=eq_introduce(rectangle_coordinates_at(unary(boolean.P0,Y),unary(boolean.P1,Y),X));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem coordinate_segment_rectangle(bool vertical,bool closed) {
  const char *value_name=vertical?"vertical-segment-value":"horizontal-segment-value";
  const char *deps[]={value_name,"segment-parameter-range",closed?"interval-weak-bounds":"interval-strict-bounds",closed?"closed-rectangle-coordinates":"rectangle-coordinates"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  path_context_prepare();
  FolFold folds[12],extra[8],images[3];topology_coordinate_segment_scopes(folds,extra);
  Symbol on=require_curve_image_on(topology_state),image=require_curve_image(topology_state),rectangle=closed?require_closed_rectangle(topology_state):require_open_rectangle(topology_state),ops[]={on,image,rectangle};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(images+i,ops[i]);}
  Symbol a=boolean.P0,b=boolean.P1,fixed=unary(boolean.P0,Y),limits=unary(boolean.P1,Y),horizontal=unary(boolean.P0,limits),vert=unary(boolean.P1,limits),set=term(rectangle,horizontal,vert),op=vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),curve=term(op,X,fixed),unit=require_real_unit_interval(topology_state),from=term(on,curve,unit),pair=require_complex_pair(topology_state),apply=require_graph_apply(topology_state);
  Symbol first=term(pair,vertical?fixed:a,vertical?a:fixed),second=term(pair,vertical?fixed:b,vertical?b:fixed),g=term(boolean.And,set_in(first,set),set_in(second,set)),w=set_subset_witness(from,set),h=term(boolean.And,g,set_in(w,from));
  Theorem ex=logic_rewrite(logic_and_right(logic_assume(h)),curve_image_member(w,curve,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,set_in(t,unit),eq_value(w,term(apply,curve,t))));
  Theorem valid=logic_and_left(logic_rewrite(logic_and_left(parts),unit_interval_membership(t)));
  Theorem range=topology_implication("segment-parameter-range",X,t,logic_and_left(parts));Symbol value=term(apply,term(require_segment_parameter(topology_state),a,b),t);
  Theorem ends[2];Symbol coords[]={a,b};
  for(unsigned i=0;i<2;++i){
    Theorem equation=topology_exact_truth(topology_truth(closed?"closed-rectangle-coordinates":"rectangle-coordinates",term(boolean.Pair,vertical?fixed:coords[i],vertical?coords[i]:fixed),term(boolean.Pair,horizontal,vert)));
    ends[i]=logic_rewrite(i?logic_and_right(logic_extract(h,g)):logic_and_left(logic_extract(h,g)),equation);
  }
  Theorem varyingEnds[2]={vertical?logic_and_right(ends[0]):logic_and_left(ends[0]),vertical?logic_and_right(ends[1]):logic_and_left(ends[1])};
  Theorem bounds=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(varyingEnds[0]),logic_and_left(varyingEnds[1])),bool_implications_conjoin(logic_and_right(varyingEnds[0]),logic_and_right(varyingEnds[1])));
  Theorem varying=topology_implication(closed?"interval-weak-bounds":"interval-strict-bounds",X,term(boolean.Pair,value,vertical?vert:horizontal),bool_implications_conjoin(range,bounds));
  Theorem stationary=vertical?logic_and_left(ends[0]):logic_and_right(ends[0]);
  Theorem boxed=topology_exact_truth(topology_truth(closed?"closed-rectangle-coordinates":"rectangle-coordinates",term(boolean.Pair,vertical?fixed:value,vertical?value:fixed),term(boolean.Pair,horizontal,vert)));
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(vertical?stationary:varying,vertical?varying:stationary),boxed);
  Theorem evaluated=topology_implication(value_name,term(boolean.Pair,X,fixed),t,valid),same=topology_equal_chain(logic_and_right(parts),evaluated);
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),set,false));
  Theorem result=set_subset_intro(from,set,logic_curry(member));
  Theorem definition=topology_chain(topology_opened(image,curve,curve),proof_symm(topology_opened(on,curve,unit)));
  result=logic_rewrite(result,proof_congruence(sets.Subset,proof_symm(definition),proof_refl(set)));
  for(int i=2;i>=0;--i)fol_fold_end(images+i);
  topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_segment_rectangle(void){return coordinate_segment_rectangle(false,false);}
static Theorem vertical_segment_rectangle(void){return coordinate_segment_rectangle(true,false);}
static Theorem horizontal_segment_closed_rectangle(void){return coordinate_segment_rectangle(false,true);}
static Theorem vertical_segment_closed_rectangle(void){return coordinate_segment_rectangle(true,true);}
static Theorem coordinate_path_rectangle(bool vertical) {
  const char *image=vertical?"vertical-segment-rectangle":"horizontal-segment-rectangle",*continuous=vertical?"vertical-segment-continuous":"horizontal-segment-continuous",*name=vertical?"vertical-path-rectangle":"horizontal-path-rectangle";
  require_topology_theorem(topology_state,jordan_challenge(image));require_topology_theorem(topology_state,jordan_challenge(continuous));
  FolFold folds[12],extra[8],rect;topology_coordinate_segment_scopes(folds,extra);fol_fold_begin(&rect,require_open_rectangle(topology_state));
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x,fixed=unary(boolean.P0,Y),limits=unary(boolean.P1,Y),set=term(require_open_rectangle(topology_state),unary(boolean.P0,limits),unary(boolean.P1,limits)),curve=term(vertical?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),X,fixed);
  Theorem subset=topology_implication(image,X,Y,logic_assume(g)),cont=logic_from_truth(g,topology_truth(continuous,X,fixed));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(cont,subset),topology_opened(require_path_in(topology_state),curve,set));
  fol_fold_end(&rect);topology_coordinate_segment_end(folds,extra);return result;
}
static Theorem horizontal_path_rectangle(void){return coordinate_path_rectangle(false);}
static Theorem vertical_path_rectangle(void){return coordinate_path_rectangle(true);}

static Theorem rectangle_corner(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-coordinates"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),p=boolean.P0,q=boolean.P1,set=term(require_open_rectangle(topology_state),a,b),g=term(boolean.And,set_in(p,set),set_in(q,set));
  Theorem first=logic_and_right(logic_rewrite(logic_and_left(logic_assume(g)),rectangle_member(a,b,p)));
  Theorem second=logic_and_right(logic_rewrite(logic_and_right(logic_assume(g)),rectangle_member(a,b,q)));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(second),logic_and_right(first)),rectangle_coordinates_at(a,b,term(boolean.Pair,unary(require_complex_real_part(topology_state),q),unary(require_complex_imag_part(topology_state),p))));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem rectangle_path_joined(void) {
  const char *deps[]={"rectangle-corner","horizontal-path-rectangle","vertical-path-rectangle","horizontal-segment-endpoints","vertical-segment-endpoints","path-joined-transitive"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *cdeps[]={"cpx-pair-roundtrip","cpx-normalize","cpx-set-membership"};
  for(unsigned i=0;i<3;++i)require_complex_theorem(topology_state,complex_challenge(cdeps[i]));
  path_context_prepare();
  FolFold folds[12],coordinate[8],paths[4],rect;ball_path_scopes(folds,coordinate,paths);fol_fold_begin(&rect,require_open_rectangle(topology_state));
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),c=unary(boolean.P0,Y),r=unary(boolean.P1,Y),set=term(require_open_rectangle(topology_state),c,r),pair=require_complex_pair(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),g=term(boolean.And,set_in(p,set),set_in(q,set));
  Symbol rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),corner=term(pair,rq,ip),endpoints[]={p,q};
  Theorem members[]={logic_and_left(logic_assume(g)),logic_and_right(logic_assume(g))},roundtrip[2],normal_members[2];
  for(unsigned i=0;i<2;++i){
    Theorem typed=logic_and_left(logic_rewrite(members[i],rectangle_member(c,r,endpoints[i])));
    roundtrip[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",endpoints[i],endpoints[i])),complex_fixed(endpoints[i],typed));
    normal_members[i]=logic_eq_rewrite(members[i],topology_guarded_argument(sets.In,logic_eq_symmetry(roundtrip[i]),set,false));
  }
  Theorem middle=topology_implication("rectangle-corner",X,Y,logic_assume(g)),joined[2];
  Symbol coords[]={term(boolean.Pair,rp,rq),term(boolean.Pair,ip,iq)},fixed[]={ip,rq},starts[]={p,corner},ends[]={corner,q};
  for(unsigned i=0;i<2;++i){
    Symbol curve=term(i?require_vertical_segment(topology_state):require_horizontal_segment(topology_state),coords[i],fixed[i]);
    Theorem path=topology_implication(i?"vertical-path-rectangle":"horizontal-path-rectangle",coords[i],term(boolean.Pair,fixed[i],Y),bool_implications_conjoin(i?middle:normal_members[0],i?normal_members[1]:middle));
    Theorem values=logic_from_truth(g,topology_truth(i?"vertical-segment-endpoints":"horizontal-segment-endpoints",coords[i],fixed[i]));
    Theorem first=logic_and_left(values),last=logic_and_right(values);
    if(i)last=topology_equal_chain(last,roundtrip[1]);else first=topology_equal_chain(first,roundtrip[0]);
    joined[i]=path_join_witness(curve,term(boolean.Pair,starts[i],ends[i]),set,bool_implications_conjoin(path,bool_implications_conjoin(first,last)));
  }
  Theorem result=topology_implication("path-joined-transitive",term(boolean.Pair,term(boolean.Pair,p,corner),q),set,bool_implications_conjoin(joined[0],joined[1]));
  /* Pair need not be onto: only the endpoint projections of X are used. */
  Theorem alias=topology_chain(topology_opened(require_path_joined(topology_state),term(boolean.Pair,p,q),set),proof_symm(topology_opened(require_path_joined(topology_state),X,set)));
  result=logic_rewrite(result,alias);fol_fold_end(&rect);ball_path_end(folds,coordinate,paths);return result;
}
static Theorem rectangle_path_connected(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-path-joined"));path_context_prepare();
  FolFold folds[8],extra[2];path_scopes(folds);Symbol pc=require_path_connected(topology_state),rectangle=require_open_rectangle(topology_state),ops[]={pc,rectangle};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol set=term(rectangle,X,Y);Theorem def=topology_opened(pc,set,set);Symbol every=topology_application(get_thm(def)->f,boolean.And).y,points=fol_witness(every,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(points,fol_body(every,false)))->f,boolean.Impl);Symbol g=term(boolean.And,boolean.True,at.x);
  Theorem joined=topology_implication("rectangle-path-joined",points,term(boolean.Pair,X,Y),logic_extract(g,at.x));
  Theorem all=fol_all_intro(every,logic_curry(joined));
  Theorem rectangle_def=topology_opened(rectangle,X,Y);ThmBody selection=topology_application(get_thm(rectangle_def)->f,require_select(topology_state));
  Theorem typed=topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(rectangle_def),proof_refl(selection.x)));
  Theorem result=topology_chain(logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,typed),all)),proof_symm(def));
  fol_fold_end(extra+1);fol_fold_end(extra);path_end(folds);return result;
}
static Theorem rectangle_connected(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-path-connected"));require_topology_theorem(topology_state,jordan_challenge("path-connected"));
  Symbol set=term(require_open_rectangle(topology_state),X,Y);
  return logic_close(topology_implication("path-connected",set,set,logic_from_truth(boolean.True,topology_truth("rectangle-path-connected",X,Y))));
}
