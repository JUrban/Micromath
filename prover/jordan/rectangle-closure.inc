/* Approximate the two coordinates independently; no endpoint case split. */
static Theorem interval_interior_approximation(void) {
  require_topology_theorem(topology_state,jordan_challenge("absolute-strict-upper"));
  const char *deps[]={"real-rational-density","real-min-comm","real-le-min","real-le-linear","real-le-transitive","real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-normalize-valid"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[6],rat;ball_segment_scopes(folds,extra);fol_fold_begin(&rat,require_rational(topology_state));
  Symbol a=boolean.P0,b=boolean.P1,p=unary(boolean.P0,Y),r=unary(boolean.P1,Y),lt=require_real_less(topology_state),le=require_real_le(topology_state),add=require_real_add(topology_state),sub=require_real_sub(topology_state),max=require_real_max(topology_state),min=require_real_min(topology_state);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("interval-interior-approximation")->recipe);ThmBody implication=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=implication.x,lower=term(sub,p,r),upper=term(add,p,r),lo=term(max,a,lower),hi=term(min,b,upper);
  Theorem given=logic_assume(g),rest=logic_and_right(given),bounds=logic_and_left(rest),positive=logic_and_right(rest);
  Theorem shift=strict_add(boolean.False,r,p,positive);
  Theorem zero=topology_chain(real_eq("real-add-comm",boolean.False,p),real_eq("real-add-zero",p,p));
  shift=logic_rewrite(shift,proof_congruence(lt,zero,real_eq("real-add-comm",r,p)));
  Theorem right=logic_rewrite(shift,lt_first_normalized(p,upper));
  Theorem exchanged=logic_rewrite(right,proof_congruence(lt,proof_refl(p),real_eq("real-add-comm",p,r)));
  Theorem left=logic_rewrite_reverse(exchanged,subtract_compare(p,r,p));
  Theorem aUpper=topology_weak_strict(a,p,upper,logic_and_left(bounds),right),lowerB=topology_strict_weak(lower,p,b,left,logic_and_right(bounds));
  Theorem lowerUpper=topology_weak_strict(lower,p,upper,topology_strict_to_weak(lower,p,left),right);
  Theorem loB=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(given),lowerB),maximum_strict_upper(a,lower,b));
  Theorem loUpper=logic_rewrite_reverse(bool_implications_conjoin(aUpper,lowerUpper),maximum_strict_upper(a,lower,upper));
  Theorem gap=min_lower_strict(lo,b,upper,loB,loUpper),ex=real_use("real-rational-density",lo,hi,gap);
  Symbol w=fol_witness(get_thm(ex)->y,true),t=unary(require_to_real(topology_state),w);Theorem between=logic_and_right(fol_exists_eliminate(ex));
  Theorem l=logic_and_left(between),u=logic_and_right(between);
  Theorem inA=topology_weak_strict(a,lo,w,logic_from_truth(g,max_bound(a,lower,false)),l);
  Theorem inB=topology_strict_weak(w,hi,b,u,logic_from_truth(g,min_bound(b,upper,false)));
  Theorem nearL=topology_weak_strict(lower,lo,w,logic_from_truth(g,max_bound(a,lower,true)),l);
  Theorem nearU=topology_strict_weak(w,hi,upper,u,logic_from_truth(g,min_bound(b,upper,true)));
  inA=logic_rewrite_reverse(inA,comparison_second_normalized(lt,a,w));inB=logic_rewrite_reverse(inB,lt_first_normalized(w,b));
  nearL=logic_rewrite_reverse(nearL,comparison_second_normalized(lt,lower,w));nearU=logic_rewrite_reverse(nearU,lt_first_normalized(w,upper));
  Theorem near=logic_rewrite_reverse(bool_implications_conjoin(nearL,nearU),real_ball_bounds(t,p,r));
  Theorem typed=logic_from_truth(g,real_truth(topology_state,"real-normalize-valid",w,w));
  Theorem result=fol_exists_intro(implication.y,t,bool_implications_conjoin(typed,bool_implications_conjoin(bool_implications_conjoin(inA,inB),near)));
  (void)le;fol_fold_end(&rat);ball_segment_end(folds,extra);return result;
}
static Theorem rectangle_closure_point(void) {
  const char *deps[]={"interval-interior-approximation","rectangle-coordinates","ball-coordinates"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],cl;cell_scopes(folds,coordinates,axis,grid,extra);fol_prove_unary(require_plane_closure(topology_state));fol_fold_begin(&cl,require_plane_closure(topology_state));
  Symbol a=boolean.P0,b=boolean.P1,p=Y,rectangle=term(require_open_rectangle(topology_state),a,b),challenge=definition_require(topology_state,&jordan_challenge("rectangle-closure-point")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),strict=logic_and_left(given),rest=logic_and_right(given),typed=logic_and_left(rest),bounds=logic_and_right(rest),definition=closure_member(p,rectangle);
  Symbol all=topology_application(get_thm(definition)->f,boolean.And).y,r=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(r,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x),values[2],spans[]={a,b};Theorem interior[2],close[2];
  for(unsigned i=0;i<2;++i){
    Symbol coordinate=unary(i?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p);
    Theorem premise=bool_implications_conjoin(logic_weaken(h,i?logic_and_right(strict):logic_and_left(strict)),bool_implications_conjoin(logic_weaken(h,i?logic_and_right(bounds):logic_and_left(bounds)),logic_and_right(logic_and_right(logic_assume(h)))));
    Theorem ex=topology_implication("interval-interior-approximation",spans[i],term(boolean.Pair,coordinate,r),premise);values[i]=fol_witness(get_thm(ex)->y,true);Theorem witness=logic_and_right(fol_exists_eliminate(ex));interior[i]=logic_and_left(witness);close[i]=logic_and_right(witness);
  }
  Symbol pair=term(boolean.Pair,values[0],values[1]),q=term(require_complex_pair(topology_state),values[0],values[1]);
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(interior[0],interior[1]),rectangle_coordinates_at(a,b,pair));
  Theorem ball=logic_rewrite_reverse(bool_implications_conjoin(close[0],close[1]),topology_exact_truth(topology_truth("ball-coordinates",pair,term(boolean.Pair,p,r))));
  Theorem meet=fol_exists_intro(at.y,q,bool_implications_conjoin(ball,member));Theorem every=fol_all_intro(all,logic_curry(meet));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(typed,every),definition);
  fol_fold_end(&cl);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem closed_rectangle_member_schema(Symbol horizontal,Symbol vertical,Symbol point) {
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Theorem def=topology_opened(require_closed_rectangle(topology_state),horizontal,vertical);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(point),def),set_select_membership(point,sel.x,sel.y));
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(point,sel.x)),fol_evaluate(point,sel.y)));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
static Theorem closed_rectangle_member(Symbol horizontal,Symbol vertical,Symbol point) {
  static const ProofRecipe r={.library=true,.name="topology closed rectangle membership.v2",.arity=3,.equation=true,.derive=closed_rectangle_member_schema};
  return proof_recipe_apply(&r,horizontal,vertical,point);
}
static Theorem rectangle_closed_closure(void) {
  require_topology_theorem(topology_state,jordan_challenge("rectangle-closure-point"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[2];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol closed=require_closed_rectangle(topology_state),closure=require_plane_closure(topology_state),ops[]={closed,closure};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(named+i,ops[i]);}
  Symbol lt=require_real_less(topology_state),source=term(closed,X,Y),target=unary(closure,term(require_open_rectangle(topology_state),X,Y)),g=term(boolean.And,term(lt,boolean.P0,boolean.P1),term(lt,unary(boolean.P0,Y),unary(boolean.P1,Y))),p=set_subset_witness(source,target),h=term(boolean.And,g,set_in(p,source));
  Theorem member=logic_rewrite(logic_and_right(logic_assume(h)),closed_rectangle_member(X,Y,p));
  Theorem result=topology_implication("rectangle-closure-point",term(boolean.Pair,X,Y),p,bool_implications_conjoin(logic_and_left(logic_assume(h)),member));
  result=set_subset_intro(source,target,logic_curry(result));
  fol_fold_end(named+1);fol_fold_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

static Theorem rectangle_open_in_closed(void) {
  require_real_theorem(topology_state,real_challenge("real-le-linear"));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5];cell_scopes(folds,coordinates,axis,grid,extra);
  Symbol open=term(require_open_rectangle(topology_state),X,Y),closed=term(require_closed_rectangle(topology_state),X,Y),p=set_subset_witness(open,closed),g=term(boolean.And,boolean.True,set_in(p,open));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(g)),rectangle_member(X,Y,p)),bounds=logic_and_right(parts),weak[2];
  Symbol spans[]={X,Y},coords[]={unary(require_complex_real_part(topology_state),p),unary(require_complex_imag_part(topology_state),p)};
  for(unsigned i=0;i<2;++i){
    Theorem sides=i?logic_and_right(bounds):logic_and_left(bounds);
    weak[i]=bool_implications_conjoin(topology_strict_to_weak(unary(boolean.P0,spans[i]),coords[i],logic_and_left(sides)),topology_strict_to_weak(coords[i],unary(boolean.P1,spans[i]),logic_and_right(sides)));
  }
  Theorem law=closed_rectangle_member(X,Y,p),member=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(weak[0],weak[1]));
  member=logic_rewrite_reverse(topology_matched(member,get_thm(law)->f),law);
  Theorem result=logic_close(set_subset_intro(open,closed,logic_curry(member)));
  cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

Theorem topology_closed_rectangle_member(Symbol h,Symbol v,Symbol p){return closed_rectangle_member(h,v,p);}
