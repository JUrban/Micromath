/* Preimages use the named graphApply operation. Only epsilon--delta continuity
 * and the local-open criterion are needed; the function graph stays opaque. */
Theorem topology_curve_preimage_member(Symbol p,Symbol f,Symbol a) {
  Theorem def=topology_opened(require_curve_preimage(topology_state),f,a);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem t=topology_chain(proof_congruence(sets.In,proof_refl(p),def),set_select_membership(p,sel.x,sel.y));
  return topology_chain(t,proof_congruence(boolean.And,proof_refl(set_in(p,sel.x)),fol_evaluate(p,sel.y)));
}
static Theorem curve_preimage_subset(Symbol f,Symbol a) {
  Theorem def=topology_opened(require_curve_preimage(topology_state),f,a);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  return topology_chain(proof_equation(set_select_subset(sel.x,sel.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(sel.x)));
}
static Theorem actual_real_distance(Symbol a,Symbol b,Theorem reala,Theorem realb) {
  Symbol d=require_plane_distance(topology_state),to=require_to_real(topology_state),g=get_thm(reala)->x;
  Theorem t=topology_guarded_argument(d,logic_eq_symmetry(real_fixed(a,reala)),b,false);
  t=topology_equal_chain(t,topology_guarded_argument(d,logic_eq_symmetry(real_fixed(b,realb)),unary(to,a),true));
  return topology_equal_chain(t,topology_exact_under(g,topology_exact_truth(topology_truth("distance-real-axis",a,b))));
}
static Theorem continuous_preimage_open(void) {
  const char *deps[]={"relative-open-local","distance-real-axis"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  require_complex_theorem(topology_state,complex_challenge("cpx-real"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold basic[4];open_scopes(basic);
  Symbol continuous=require_real_complex_continuous(topology_state),atop=require_real_complex_continuous_at(topology_state),apply=require_graph_apply(topology_state),pre=require_curve_preimage(topology_state);
  Symbol ops[]={atop,apply,pre,require_plane_distance(topology_state),require_real_abs(topology_state),require_real_sub(topology_state),require_plane_open_in(topology_state),require_intersection(topology_state),require_select(topology_state),require_to_real(topology_state)};
  FolFold folds[10];for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol c=require_complex_set(topology_state),reals=require_real_set(topology_state),a=term(pre,X,Y),open=require_plane_open(topology_state),ball=require_plane_ball(topology_state),lt=require_real_less(topology_state);
  Symbol g=term(boolean.And,unary(continuous,X),unary(open,Y));
  Theorem cont=logic_rewrite(logic_extract(g,unary(continuous,X)),topology_opened(continuous,X,X)),every=logic_and_right(cont);
  Theorem criterion=topology_exact_truth(topology_truth("relative-open-local",a,reals));
  Symbol all=topology_application(topology_application(get_thm(criterion)->f,boolean.And).y,boolean.And).y,p=fol_witness(all,false),h=term(boolean.And,g,set_in(p,a));
  Theorem pm=logic_rewrite(logic_extract(h,set_in(p,a)),topology_curve_preimage_member(p,X,Y));
  Theorem pr=logic_rewrite(logic_and_left(pm),real_eq("real-set-membership",p,p));
  Symbol image=term(apply,X,p);
  Theorem radius=open_radius(Y,image,logic_extract(h,unary(open,Y)),logic_and_right(pm));
  Symbol e=fol_witness(get_thm(radius)->y,true);Theorem eps=fol_exists_eliminate(radius);
  Theorem at=logic_apply(fol_all_eliminate(logic_weaken(h,every),p),pr);
  at=logic_rewrite(at,topology_opened(atop,X,p));
  Theorem delta=logic_apply(fol_all_eliminate(at,e),logic_and_left(eps));
  Symbol r=fol_witness(get_thm(delta)->y,true);Theorem dr=fol_exists_eliminate(delta);
  Symbol neighborhood=term(ball,p,r),small=set_intersect2(neighborhood,reals),w=set_subset_witness(small,a),k=term(boolean.And,h,set_in(w,small));
  Theorem wm=logic_rewrite(logic_extract(k,set_in(w,small)),set_intersection_membership(w,neighborhood,reals));
  Theorem wr=logic_rewrite(logic_and_right(wm),real_eq("real-set-membership",w,w));
  Theorem close=logic_and_right(logic_rewrite(logic_and_left(wm),ball_membership(w,p,r)));
  close=logic_eq_rewrite(close,topology_guarded_argument(lt,actual_real_distance(w,p,wr,logic_weaken(k,pr)),r,false));
  Theorem bound=logic_apply(fol_all_eliminate(logic_weaken(k,logic_and_right(dr)),w),bool_implications_conjoin(wr,close));
  /* Continuity's map typing supplies that the output is a complex point. */
  Theorem map=logic_and_left(cont);Symbol mapop=require_real_complex_map(topology_state);
  Theorem map_parts=logic_rewrite(logic_weaken(k,map),topology_opened(mapop,X,X));
  Symbol range=fun_image(X),value=term(apply,X,w);
  Theorem domain_eq=logic_and_left(logic_and_right(map_parts));
  Theorem wd=logic_eq_rewrite(logic_and_right(wm),topology_guarded_argument(sets.In,logic_eq_symmetry(domain_eq),w,true));
  Theorem edge_law=fun_apply_edge(X,w);
  Theorem edge=bool_implication_transitive(topology_matched(bool_implications_conjoin(logic_and_left(map_parts),wd),get_thm(edge_law)->x),edge_law);
  Theorem inrange=fun_projection_member(X,term(boolean.Pair,w,fun_apply(X,w)),true,edge);
  inrange=topology_matched(inrange,set_in(fun_apply(X,w),range));
  inrange=logic_rewrite(inrange,proof_congruence(sets.In,proof_symm(topology_opened(apply,X,w)),proof_refl(range)));
  Theorem vc=topology_subset_member(value,range,c,topology_matched(logic_and_right(logic_and_right(map_parts)),set_subset(range,c)),inrange);
  Theorem vb=logic_rewrite_reverse(bool_implications_conjoin(vc,bound),ball_membership(value,image,e));
  Theorem vy=topology_subset_member(value,term(ball,image,e),Y,logic_weaken(k,logic_and_right(eps)),vb);
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_right(wm),vy),topology_curve_preimage_member(w,X,Y));
  Theorem sub=set_subset_intro(small,a,logic_curry(member));
  ThmBody instance=topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Theorem local=fol_exists_intro(instance.y,r,bool_implications_conjoin(logic_and_left(dr),sub));
  Theorem universal=fol_all_intro(all,logic_curry(local));
  Theorem subset=logic_from_truth(g,curve_preimage_subset(X,Y));
  Theorem typed=topology_subset_chain(a,reals,c,subset,logic_from_truth(g,reals_subset_complexes()));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(subset,bool_implications_conjoin(typed,universal)),get_thm(criterion)->f),criterion);
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  close_open_scopes(basic);return result;
}

Theorem curve_image_member(Symbol p,Symbol f,Symbol s) {
  Theorem def=topology_opened(require_curve_image_on(topology_state),f,s);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  return topology_chain(proof_congruence(sets.In,proof_refl(p),def),set_image_membership(p,image.x,image.y));
}
static Theorem curve_image_intro(Symbol f,Symbol s,Symbol p,Theorem member) {
  Symbol value=term(require_graph_apply(topology_state),f,p);
  Theorem form=curve_image_member(value,f,s);
  Theorem reflexive=logic_from_truth(get_thm(member)->x,proof_equation(eq_introduce(proof_refl(value))));
  return logic_rewrite_reverse(fol_exists_intro(get_thm(form)->f,p,bool_implications_conjoin(member,reflexive)),form);
}
static Symbol curve_pullback(Symbol f,Symbol a,Symbol s) {
  return set_intersect2(term(require_curve_preimage(topology_state),f,a),s);
}
/* Under S subset R, membership in the restricted preimage is simply
 * membership in S together with membership of the value in A. */
static Theorem pullback_into(Symbol f,Symbol a,Symbol s,Symbol p,Theorem pm,Theorem value,Theorem subset) {
  Symbol pre=term(require_curve_preimage(topology_state),f,a);
  Theorem realmember=topology_subset_member(p,s,require_real_set(topology_state),subset,pm);
  Theorem inpre=logic_rewrite_reverse(bool_implications_conjoin(realmember,value),topology_curve_preimage_member(p,f,a));
  return logic_rewrite_reverse(bool_implications_conjoin(inpre,pm),set_intersection_membership(p,pre,s));
}
static Theorem pullback_parts(Symbol f,Symbol a,Symbol s,Symbol p,Theorem member) {
  Symbol pre=term(require_curve_preimage(topology_state),f,a);
  Theorem parts=logic_rewrite(member,set_intersection_membership(p,pre,s));
  Theorem values=logic_rewrite(logic_and_left(parts),topology_curve_preimage_member(p,f,a));
  return bool_implications_conjoin(logic_and_right(parts),logic_and_right(values));
}
static Theorem map_curve_output(Symbol f,Symbol p,Theorem map,Theorem realmember) {
  Symbol apply=require_graph_apply(topology_state),c=require_complex_set(topology_state),range=fun_image(f),value=term(apply,f,p);
  Theorem parts=logic_rewrite(map,topology_opened(require_real_complex_map(topology_state),f,f));
  Theorem domain=logic_and_left(logic_and_right(parts));
  Theorem in_domain=logic_eq_rewrite(realmember,topology_guarded_argument(sets.In,logic_eq_symmetry(domain),p,true));
  /* The graph application interface uses projection images. Transport from
   * the named map projections explicitly, even when a caller folds them. */
  Theorem domain_view=topology_opened(require_function_domain(topology_state),f,f);
  in_domain=logic_rewrite(in_domain,proof_congruence(sets.In,proof_refl(p),domain_view));
  Theorem law=fun_apply_edge(f,p);
  Theorem edge=bool_implication_transitive(topology_matched(bool_implications_conjoin(logic_and_left(parts),in_domain),get_thm(law)->x),law);
  Theorem inrange=fun_projection_member(f,term(boolean.Pair,p,fun_apply(f,p)),true,edge);
  inrange=topology_matched(inrange,set_in(fun_apply(f,p),range));
  inrange=logic_rewrite(inrange,proof_congruence(sets.In,proof_symm(topology_opened(apply,f,p)),proof_refl(range)));
  Theorem range_view=topology_opened(require_function_image(topology_state),f,f);
  Theorem subset=logic_rewrite(logic_and_right(logic_and_right(parts)),proof_congruence(sets.Subset,range_view,proof_refl(c)));
  return topology_subset_member(value,range,c,subset,inrange);
}
Theorem topology_curve_map_output(Symbol f,Symbol p,Theorem continuous,Theorem realmember) {
  Theorem map=logic_and_left(logic_rewrite(continuous,topology_opened(require_real_complex_continuous(topology_state),f,f)));
  return map_curve_output(f,p,map,realmember);
}
/* Pull back the ambient open witness of A, then restrict it to S. This
 * three-parameter recipe is shared by both halves of every image separation. */
static Theorem pullback_open_schema(Symbol f,Symbol a,Symbol s) {
  Symbol continuous=require_real_complex_continuous(topology_state),relative=require_plane_open_in(topology_state),image=term(require_curve_image_on(topology_state),f,s),reals=require_real_set(topology_state);
  Symbol ca=unary(continuous,f),sub=set_subset(s,reals),oa=term(relative,a,image),g=term(boolean.And,ca,term(boolean.And,sub,oa));
  Theorem definition=logic_rewrite(logic_extract(g,oa),topology_opened(relative,a,image)),ex=logic_and_right(definition);
  Symbol u=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex),equation=logic_and_right(witness);
  Theorem preopen=topology_implication("continuous-preimage-open",f,u,bool_implications_conjoin(logic_extract(g,ca),logic_and_left(witness)));
  Symbol pre=term(require_curve_preimage(topology_state),f,u),left=curve_pullback(f,u,s),right=curve_pullback(f,a,s);
  Theorem relative_open=topology_implication("relative-open-restrict",term(boolean.Pair,pre,reals),s,bool_implications_conjoin(preopen,logic_extract(g,sub)));
  Theorem directions[2];
  for(unsigned i=0;i<2;++i) {
    Symbol from=i?right:left,to=i?left:right,p=set_subset_witness(from,to),h=term(boolean.And,g,set_in(p,from)),value=term(require_graph_apply(topology_state),f,p);
    Theorem parts=pullback_parts(f,i?a:u,s,p,logic_extract(h,set_in(p,from))),pm=logic_and_left(parts),vm=logic_and_right(parts);
    if(i) {
      vm=logic_eq_rewrite(vm,topology_guarded_argument(sets.In,logic_weaken(h,equation),value,true));
      vm=logic_and_left(logic_rewrite(vm,set_intersection_membership(value,u,image)));
    } else {
      Theorem inimage=curve_image_intro(f,s,p,pm);
      vm=logic_rewrite_reverse(bool_implications_conjoin(vm,inimage),set_intersection_membership(value,u,image));
      vm=logic_eq_rewrite(vm,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(h,equation)),value,true));
    }
    Theorem member=pullback_into(f,i?u:a,s,p,pm,vm,logic_extract(h,sub));
    directions[i]=set_subset_intro(from,to,logic_curry(member));
  }
  Theorem eq=logic_rewrite(topology_matched(bool_implications_conjoin(directions[0],directions[1]),term(boolean.And,set_subset(left,right),set_subset(right,left))),set_extensionality(left,right));
  return logic_eq_rewrite(relative_open,topology_guarded_argument(relative,eq,s,false));
}
static Theorem pullback_open(Symbol f,Symbol a,Symbol s,Theorem continuous,Theorem subset,Theorem open) {
  const ProofRecipe r={.library=true,.name="topology relative open curve pullback.v2",.arity=3,.derive=pullback_open_schema};
  Theorem law=proof_recipe_apply(&r,f,a,s);
  return bool_implication_transitive(topology_matched(bool_implications_conjoin(continuous,bool_implications_conjoin(subset,open)),get_thm(law)->x),law);
}
static Theorem continuous_image_connected(void) {
  const char *deps[]={"continuous-preimage-open","relative-open-restrict"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold basic[4];open_scopes(basic);
  Symbol continuous=require_real_complex_continuous(topology_state),connected=require_plane_connected(topology_state),relative=require_plane_open_in(topology_state),imageop=require_curve_image_on(topology_state),reals=require_real_set(topology_state),c=require_complex_set(topology_state),apply=require_graph_apply(topology_state);
  Symbol ops[]={continuous,relative,imageop,apply,require_curve_preimage(topology_state),require_intersection(topology_state),require_select(topology_state),sets.Disjoint};FolFold folds[8];
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol f=X,s=Y,image=term(imageop,f,s),cont=unary(continuous,f),sub=set_subset(s,reals),conn=unary(connected,s),g=term(boolean.And,cont,term(boolean.And,sub,conn));
  /* Map typing gives the image's ambient type. */
  Symbol w=set_subset_witness(image,c),h=term(boolean.And,g,set_in(w,image));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,image)),curve_image_member(w,f,s));
  Symbol p=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem pr=topology_subset_member(p,s,reals,logic_extract(h,sub),logic_and_left(witness));
  Theorem vc=topology_curve_map_output(f,p,logic_extract(h,cont),pr);
  Theorem eq=topology_matched(logic_and_right(witness),term(equality_axioms.Eq,w,term(apply,f,p)));
  Theorem wc=logic_eq_rewrite(vc,topology_guarded_argument(sets.In,logic_eq_symmetry(eq),c,false));
  Theorem typed=set_subset_intro(image,c,logic_curry(wc));
  ConnectedGoal goal=connected_goal_under(image,g);Symbol a=goal.left,b=goal.right,k=goal.guard;
  Symbol aa=curve_pullback(f,a,s),bb=curve_pullback(f,b,s),sum=set_union2(aa,bb);Theorem opens[2];
  for(unsigned i=0;i<2;++i)opens[i]=pullback_open(f,i?b:a,s,logic_extract(k,cont),logic_extract(k,sub),logic_extract(k,term(relative,i?b:a,image)));
  /* The pullbacks are disjoint. */
  Theorem ddef=set_disjoint_definition(aa,bb);Symbol all=get_thm(ddef)->f;
  p=fol_witness(all,false);h=term(boolean.And,k,set_in(p,aa));Symbol j=term(boolean.And,h,set_in(p,bb)),value=term(apply,f,p);
  Theorem am=logic_and_right(pullback_parts(f,a,s,p,logic_extract(j,set_in(p,aa))));
  Theorem bm=logic_and_right(pullback_parts(f,b,s,p,logic_extract(j,set_in(p,bb))));
  Theorem absent=set_disjoint_member(a,b,value,logic_extract(j,set_disjoint(a,b)),am);
  Theorem negative=topology_negate_after_contradiction(logic_contradiction(bm,absent,boolean.False));
  Theorem disjoint=logic_rewrite_reverse(fol_all_intro(all,logic_curry(negative)),ddef);
  /* Every input lies in one pullback, because its value lies in the image. */
  Theorem directions[2];
  p=set_subset_witness(s,sum);h=term(boolean.And,k,set_in(p,s));value=term(apply,f,p);
  Theorem pm=logic_extract(h,set_in(p,s)),im=curve_image_intro(f,s,p,pm);
  Theorem cover=logic_extract(h,term(equality_axioms.Eq,set_union2(a,b),image));
  im=logic_eq_rewrite(im,topology_guarded_argument(sets.In,logic_eq_symmetry(cover),value,true));
  Theorem choices=logic_rewrite(im,set_union2_membership(value,a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol side=i?b:a,vm=set_in(value,side),l=term(boolean.And,h,vm);
    Theorem member=pullback_into(f,side,s,p,logic_weaken(l,pm),logic_extract(l,vm),logic_extract(l,sub));
    member=logic_or_intro(member,set_in(p,i?aa:bb),i);
    branches[i]=logic_rewrite_reverse(member,set_union2_membership(p,aa,bb));
  }
  directions[0]=set_subset_intro(s,sum,logic_curry(logic_or_cases(choices,branches[0],branches[1])));
  p=set_subset_witness(sum,s);h=term(boolean.And,k,set_in(p,sum));
  choices=logic_rewrite(logic_extract(h,set_in(p,sum)),set_union2_membership(p,aa,bb));
  for(unsigned i=0;i<2;++i){Symbol side=i?bb:aa,l=term(boolean.And,h,set_in(p,side));branches[i]=logic_and_left(pullback_parts(f,i?b:a,s,p,logic_extract(l,set_in(p,side))));}
  directions[1]=set_subset_intro(sum,s,logic_curry(logic_or_cases(choices,branches[0],branches[1])));
  cover=logic_rewrite(topology_matched(bool_implications_conjoin(directions[1],directions[0]),term(boolean.And,set_subset(sum,s),set_subset(s,sum))),set_extensionality(sum,s));
  Theorem sep=bool_implications_conjoin(bool_implications_conjoin(opens[0],opens[1]),bool_implications_conjoin(disjoint,cover));
  choices=connected_no_separation(s,aa,bb,logic_extract(k,conn),sep);
  /* An empty preimage half forces the corresponding image half to be empty. */
  for(unsigned i=0;i<2;++i) {
    Symbol side=i?b:a,pull=i?bb:aa,empty=term(equality_axioms.Eq,pull,boolean.False),l=term(boolean.And,k,empty);
    w=set_subset_witness(side,boolean.False);h=term(boolean.And,l,set_in(w,side));
    Theorem wi=topology_subset_member(w,side,image,relatively_contained(h,side,image),logic_extract(h,set_in(w,side)));
    ex=logic_rewrite(wi,curve_image_member(w,f,s));p=fol_witness(get_thm(ex)->y,true);witness=fol_exists_eliminate(ex);
    eq=topology_matched(logic_and_right(witness),term(equality_axioms.Eq,w,term(apply,f,p)));
    Theorem vm=logic_eq_rewrite(logic_extract(h,set_in(w,side)),topology_guarded_argument(sets.In,eq,side,false));
    Theorem member=pullback_into(f,side,s,p,logic_and_left(witness),vm,logic_extract(h,sub));
    member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_extract(h,empty),p,true));
    Theorem impossible=logic_rewrite(member,set_empty(p));
    Theorem target=logic_contradiction(impossible,logic_from_truth(h,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)))),set_in(w,boolean.False));
    Theorem subset=set_subset_intro(side,boolean.False,logic_curry(target));
    Theorem reverse=logic_from_truth(l,proof_equation(set_empty_subset(side)));
    Theorem ez=logic_rewrite(topology_matched(bool_implications_conjoin(subset,reverse),term(boolean.And,set_subset(side,boolean.False),set_subset(boolean.False,side))),set_extensionality(side,boolean.False));
    branches[i]=logic_or_intro(ez,term(equality_axioms.Eq,i?a:b,boolean.False),i);
  }
  Theorem result=connected_finish_under(goal,typed,logic_or_cases(choices,branches[0],branches[1]));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  close_open_scopes(basic);return result;
}
static Theorem continuous_interval_image(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-image-connected"));
  require_topology_theorem(topology_state,jordan_challenge("interval-connected"));
  FolFold folds[4];interval_scopes(folds);
  Symbol a=term(boolean.P0,Y,Y),b=term(boolean.P1,Y,Y),interval=term(require_real_interval(topology_state),a,b),g=unary(require_real_complex_continuous(topology_state),X);
  Theorem subset=logic_from_truth(g,interval_subset_reals(a,b));
  Theorem connected=logic_from_truth(g,topology_truth("interval-connected",a,b));
  Theorem result=topology_implication("continuous-image-connected",X,interval,bool_implications_conjoin(logic_assume(g),bool_implications_conjoin(subset,connected)));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem continuous_curve_image(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-interval-image"));
  FolFold folds[4];interval_scopes(folds);
  Symbol image=require_curve_image_on(topology_state),curve=require_curve_image(topology_state),unit=require_real_unit_interval(topology_state),interval=require_real_interval(topology_state),connected=require_plane_connected(topology_state);
  proof_recipes_add_constructor(image);proof_recipes_add_constructor(connected);
  FolFold fi,fc;fol_fold_begin(&fi,image);fol_fold_begin(&fc,connected);
  Theorem unit_eq=topology_chain(topology_opened(unit,X,Y),proof_symm(topology_opened(interval,boolean.False,boolean.True)));
  Theorem image_eq=topology_chain(topology_opened(curve,X,X),proof_symm(topology_opened(image,X,unit)));
  image_eq=topology_chain(image_eq,proof_congruence(image,proof_refl(X),unit_eq));
  Symbol g=unary(require_real_complex_continuous(topology_state),X);
  Theorem result=topology_implication("continuous-interval-image",X,term(boolean.Pair,boolean.False,boolean.True),logic_assume(g));
  result=logic_rewrite(result,proof_diagonal_congruence(connected,proof_symm(image_eq)));
  fol_fold_end(&fc);fol_fold_end(&fi);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
