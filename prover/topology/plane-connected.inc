/* Pairwise connected subsets suffice. Only one paired quantifier is needed,
 * and the same separation restriction lemma serves all applications. */
static void connection_scopes(FolFold folds[5]) {
  Symbol ops[]={require_plane_connected(topology_state),require_plane_open_in(topology_state),require_intersection(topology_state),require_select(topology_state),sets.Disjoint};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static void connection_end(FolFold folds[5]){for(int i=4;i>=0;--i)fol_fold_end(folds+i);}
static Theorem connected_by_subsets(void) {
  require_topology_theorem(topology_state,jordan_challenge("relative-open-restrict"));
  FolFold folds[5];connection_scopes(folds);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("connected-by-subsets")->recipe);
  Symbol g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),typed=logic_and_left(given),all=logic_and_right(given);
  ConnectedGoal goal=connected_goal_under(X,g);Symbol a=goal.left,b=goal.right,k=goal.guard,z=boolean.False;
  Symbol az=term(equality_axioms.Eq,a,z),bz=term(equality_axioms.Eq,b,z),na=unary(boolean.Not,az),nb=unary(boolean.Not,bz);
  Symbol h=term(boolean.And,k,na),j=term(boolean.And,h,nb),p=set_nonempty_witness(a),q=set_nonempty_witness(b);
  Theorem pm=bool_implication_transitive(logic_extract(j,na),set_nonempty_member(a)),qm=bool_implication_transitive(logic_extract(j,nb),set_nonempty_member(b));
  Theorem px=topology_subset_member(p,a,X,relatively_contained(j,a,X),pm),qx=topology_subset_member(q,b,X,relatively_contained(j,b,X),qm);
  Theorem law=fol_all_eliminate(logic_weaken(j,all),term(boolean.Pair,p,q));
  ThmBody shape=topology_application(get_thm(law)->y,boolean.Impl);
  Theorem ex=logic_apply(law,topology_matched(bool_implications_conjoin(px,qx),shape.x));
  Symbol s=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex),parts=logic_and_right(witness);
  Theorem sep=topology_matched(logic_extract(j,topology_application(k,boolean.And).y),topology_separation(a,b,X));
  Theorem restricted=separation_restrict(a,b,X,s,sep,logic_and_left(parts));
  Theorem choices=connected_no_separation(s,set_intersect2(a,s),set_intersect2(b,s),logic_and_left(witness),restricted),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol empty=term(equality_axioms.Eq,set_intersect2(i?b:a,s),z),l=term(boolean.And,j,empty);
    Theorem inside=i?logic_and_right(logic_and_right(parts)):logic_and_left(logic_and_right(parts));
    branches[i]=empty_membership_contradiction(i?q:p,i?b:a,s,logic_weaken(l,i?qm:pm),logic_weaken(l,inside),logic_extract(l,empty),goal.target);
  }
  Theorem impossible=logic_or_cases(choices,branches[0],branches[1]);
  Theorem be=logic_or_intro(logic_extract(term(boolean.And,h,bz),bz),az,true);
  Theorem bc=logic_from_truth(h,proof_symm(bool_or_complement(bz)));
  Theorem second=logic_or_cases(bc,be,impossible);
  Theorem ae=logic_or_intro(logic_extract(term(boolean.And,k,az),az),bz,false);
  Theorem ac=logic_from_truth(k,proof_symm(bool_or_complement(az)));
  Theorem result=connected_finish_under(goal,typed,logic_or_cases(ac,ae,second));
  connection_end(folds);return result;
}
static Theorem real_axis_connected(void) {
  const char *deps[]={"connected-by-subsets","interval-connected","interval-endpoints"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-real"));require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold folds[5];connection_scopes(folds);FolFold intervals[4];interval_scopes(intervals);
  Symbol reals=require_real_set(topology_state),le=require_real_le(topology_state),to=require_to_real(topology_state);
  Theorem law=topology_truth("connected-by-subsets",reals,reals);ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  Symbol all=topology_application(shape.x,boolean.And).y,w=fol_witness(all,false),p=term(boolean.P0,w,w),q=term(boolean.P1,w,w);
  ThmBody instance=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=term(boolean.And,boolean.True,instance.x);Theorem branches[2];
  Theorem cases=logic_from_truth(g,real_truth(topology_state,"real-le-linear",p,q));
  for(unsigned i=0;i<2;++i) {
    Symbol a=i?q:p,b=i?p:q,order=term(le,a,b),h=term(boolean.And,g,order),s=term(require_real_interval(topology_state),a,b);
    Theorem endpoints=topology_implication("interval-endpoints",a,b,logic_extract(h,order));
    Theorem members[2];
    for(unsigned j=0;j<2;++j) {
      Symbol x=j?b:a;Theorem realx=logic_rewrite(logic_extract(h,set_in(x,reals)),real_eq("real-set-membership",x,x));
      Theorem member=topology_matched(j?logic_and_right(endpoints):logic_and_left(endpoints),set_in(unary(to,x),s));
      members[j]=logic_eq_rewrite(member,topology_guarded_argument(sets.In,real_fixed(x,realx),s,false));
    }
    Theorem points=bool_implications_conjoin(members[i?1:0],members[i?0:1]);
    Theorem subset=logic_from_truth(h,interval_subset_reals(a,b)),connected=logic_from_truth(h,topology_truth("interval-connected",a,b));
    branches[i]=fol_exists_intro(instance.y,s,bool_implications_conjoin(connected,bool_implications_conjoin(subset,points)));
  }
  Theorem every=fol_all_intro(all,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem premise=topology_matched(bool_implications_conjoin(logic_from_truth(boolean.True,reals_subset_complexes()),every),shape.x);
  Theorem result=logic_close(bool_implication_transitive(premise,proof_as_application(law,boolean.Impl,shape.x,shape.y)));
  for(int i=3;i>=0;--i)fol_fold_end(intervals+i);
  connection_end(folds);return result;
}
/* Isometries of the coordinate axes. The proof varies only which coordinate
 * is fixed; projections and metric algebra are shared. */
static Theorem coordinate_distance(Symbol p,Symbol q,Symbol fixed,bool vertical) {
  Symbol pair=require_complex_pair(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state),max=require_real_max(topology_state),lt=require_real_le(topology_state);
  Symbol a=term(pair,vertical?fixed:p,vertical?p:fixed),b=term(pair,vertical?fixed:q,vertical?q:fixed),delta=term(sub,p,q),ad=unary(abs,delta);
  Theorem coordinates[2];
  for(unsigned i=0;i<2;++i) {
    const char *name=i?"cpx-pair-imag":"cpx-pair-real";
    Theorem first=complex_equation(topology_state,name,vertical?fixed:p,vertical?p:fixed),second=complex_equation(topology_state,name,vertical?fixed:q,vertical?q:fixed);
    Theorem difference=proof_congruence(sub,first,second);
    if(i==(unsigned)vertical)difference=topology_chain(difference,real_sub_inputs_normalized(topology_state,p,q));
    else {
      difference=topology_chain(difference,real_sub_inputs_normalized(topology_state,fixed,fixed));
      difference=topology_chain(difference,topology_chain(topology_opened(sub,fixed,fixed),real_eq("real-add-inverse",fixed,fixed)));
    }
    coordinates[i]=proof_diagonal_congruence(abs,difference);
    if(i!=(unsigned)vertical)coordinates[i]=topology_chain(coordinates[i],abs_zero_value());
  }
  Theorem t=topology_chain(distance_coordinates(a,b),proof_congruence(max,coordinates[0],coordinates[1]));
  if(!vertical)t=topology_chain(t,real_eq("real-max-comm",ad,boolean.False));
  Theorem chosen=topology_exact_truth(topology_chain(abs_nonnegative(delta),topology_opened(lt,boolean.False,ad)));
  chosen=topology_chain(chosen,abs_normalized(delta));
  return topology_chain(t,chosen);
}
static Theorem horizontal_distance_schema(Symbol p,Symbol q,Symbol fixed){return coordinate_distance(p,q,fixed,false);}
static Theorem vertical_distance_schema(Symbol p,Symbol q,Symbol fixed){return coordinate_distance(p,q,fixed,true);}
static Theorem coordinate_distance_law(Symbol p,Symbol q,Symbol fixed,bool vertical) {
  const ProofRecipe r={.library=true,.name=vertical?"topology vertical coordinate distance.v1":"topology horizontal coordinate distance.v1",.arity=3,.equation=true,.derive=vertical?vertical_distance_schema:horizontal_distance_schema};
  return proof_recipe_apply(&r,p,q,fixed);
}
static Theorem coordinate_map(Symbol body,Symbol fixed,bool vertical) {
  Symbol reals=require_real_set(topology_state),c=require_complex_set(topology_state),pair=require_complex_pair(topology_state),graph=fun_graph(topology_state,reals,body),image=set_image(reals,body);
  Symbol w=set_subset_witness(image,c),g=term(boolean.And,boolean.True,set_in(w,image));
  Theorem ex=logic_rewrite(logic_extract(g,set_in(w,image)),set_image_membership(w,reals,body));
  Symbol q=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Symbol value=term(pair,vertical?fixed:q,vertical?q:fixed);
  Theorem eq=topology_matched(logic_and_right(witness),term(equality_axioms.Eq,w,value));
  Theorem valid=topology_chain(complex_truth(topology_state,"cpx-pair-valid",vertical?fixed:q,vertical?q:fixed),proof_symm(complex_equation(topology_state,"cpx-set-membership",value,value)));
  Theorem member=logic_eq_rewrite(logic_from_truth(g,valid),topology_guarded_argument(sets.In,logic_eq_symmetry(eq),c,false));
  Theorem subset=logic_close(set_subset_intro(image,c,logic_curry(member)));
  subset=topology_chain(subset,proof_congruence(sets.Subset,proof_symm(topology_exact_truth(fun_graph_range(topology_state,reals,body))),proof_refl(c)));
  Theorem result=bool_implications_conjoin(logic_from_truth(boolean.True,fun_graph_function(topology_state,reals,body)),bool_implications_conjoin(logic_from_truth(boolean.True,fun_graph_domain(topology_state,reals,body)),logic_from_truth(boolean.True,subset)));
  return topology_chain(logic_close(result),proof_symm(topology_opened(require_real_complex_map(topology_state),graph,graph)));
}
static Theorem nonexpansive_coordinate(bool vertical) {
  const char *deps[]={"cpx-pair-valid","cpx-set-membership","cpx-pair-real","cpx-pair-imag"};
  for(unsigned i=0;i<4;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  require_real_theorem(topology_state,real_challenge("real-add-inverse"));
  /* Prepare order prerequisites before keeping metric operators opaque. */
  (void)abs_nonnegative(X);
  Symbol pair=require_complex_pair(topology_state),nonexp=require_real_complex_nonexpansive(topology_state),curve=vertical?require_vertical_curve(topology_state):require_horizontal_curve(topology_state),d=require_plane_distance(topology_state),apply=require_graph_apply(topology_state),le=require_real_le(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  Symbol ops[]={pair,require_real(topology_state),d,apply,le,abs,sub,require_to_real(topology_state)};FolFold folds[8];
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol body=term(pair,vertical?ctx_lift(X):context.Bvar0,vertical?context.Bvar0:ctx_lift(X)),graph=fun_graph(topology_state,require_real_set(topology_state),body);
  Theorem typed=coordinate_map(body,X,vertical),def=topology_opened(nonexp,graph,graph);
  Symbol all=topology_application(get_thm(def)->f,boolean.And).y,w=fol_witness(all,false),p=term(boolean.P0,w,w),q=term(boolean.P1,w,w);
  ThmBody instance=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);Symbol g=term(boolean.And,boolean.True,instance.x);
  Theorem pv=real_graph_value(body,p,logic_extract(g,unary(require_real(topology_state),p))),qv=real_graph_value(body,q,logic_extract(g,unary(require_real(topology_state),q)));
  Symbol vp=term(pair,vertical?X:p,vertical?p:X),input=unary(abs,term(sub,p,q));
  Theorem eq=topology_guarded_argument(d,pv,term(apply,graph,q),false);
  eq=topology_equal_chain(eq,topology_guarded_argument(d,qv,vp,true));
  eq=topology_equal_chain(eq,topology_exact_under(g,coordinate_distance_law(p,q,X,vertical)));
  Theorem bound=logic_eq_rewrite(logic_from_truth(g,le_reflexive(input)),topology_guarded_argument(le,logic_eq_symmetry(eq),input,false));
  Theorem every=fol_all_intro(all,logic_curry(bound));
  Theorem result=topology_chain(logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,typed),every)),proof_symm(def));
  result=topology_chain(result,proof_diagonal_congruence(nonexp,proof_symm(topology_opened(curve,X,X))));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem nonexpansive_horizontal(void){return nonexpansive_coordinate(false);}
static Theorem nonexpansive_vertical(void){return nonexpansive_coordinate(true);}
static Theorem continuous_coordinate(bool vertical) {
  const char *name=vertical?"nonexpansive-vertical":"nonexpansive-horizontal";
  require_topology_theorem(topology_state,jordan_challenge(name));require_topology_theorem(topology_state,jordan_challenge("continuous-nonexpansive"));
  Symbol curve=unary(vertical?require_vertical_curve(topology_state):require_horizontal_curve(topology_state),X);
  return logic_close(topology_implication("continuous-nonexpansive",curve,curve,logic_from_truth(boolean.True,topology_truth(name,X,Y))));
}
static Theorem continuous_horizontal(void){return continuous_coordinate(false);}
static Theorem continuous_vertical(void){return continuous_coordinate(true);}
static Symbol coordinate_line(Symbol fixed,bool vertical) {
  Symbol curve=unary(vertical?require_vertical_curve(topology_state):require_horizontal_curve(topology_state),fixed);
  return term(require_curve_image_on(topology_state),curve,require_real_set(topology_state));
}
static Theorem coordinate_line_connected(Symbol fixed,bool vertical,Symbol guard) {
  Symbol reals=require_real_set(topology_state),curve=unary(vertical?require_vertical_curve(topology_state):require_horizontal_curve(topology_state),fixed);
  Theorem continuous=logic_from_truth(guard,topology_truth(vertical?"continuous-vertical":"continuous-horizontal",fixed,fixed));
  Theorem subset=logic_from_truth(guard,proof_equation(set_subset_reflexive(reals)));
  Theorem connected=logic_from_truth(guard,topology_truth("real-axis-connected",X,Y));
  return topology_implication("continuous-image-connected",curve,reals,bool_implications_conjoin(continuous,bool_implications_conjoin(subset,connected)));
}
static Theorem coordinate_line_member_direct(Symbol fixed,Symbol p,bool vertical,Theorem realp) {
  Symbol curveop=vertical?require_vertical_curve(topology_state):require_horizontal_curve(topology_state),curve=unary(curveop,fixed),reals=require_real_set(topology_state),pair=require_complex_pair(topology_state),apply=require_graph_apply(topology_state);
  Symbol body=term(pair,vertical?ctx_lift(fixed):context.Bvar0,vertical?context.Bvar0:ctx_lift(fixed));
  Theorem value=real_graph_value(body,p,realp);
  value=topology_equal_chain(topology_exact_under(get_thm(realp)->x,proof_congruence(apply,topology_opened(curveop,fixed,fixed),proof_refl(p))),value);
  Theorem member=curve_image_intro(curve,reals,p,real_member(realp,p));
  return logic_eq_rewrite(member,topology_guarded_argument(sets.In,value,coordinate_line(fixed,vertical),false));
}
static Theorem horizontal_line_member_schema(Symbol fixed,Symbol p,Symbol unused) {
  (void)unused;return coordinate_line_member_direct(fixed,p,false,logic_assume(unary(require_real(topology_state),p)));
}
static Theorem vertical_line_member_schema(Symbol fixed,Symbol p,Symbol unused) {
  (void)unused;return coordinate_line_member_direct(fixed,p,true,logic_assume(unary(require_real(topology_state),p)));
}
static Theorem coordinate_line_member(Symbol fixed,Symbol p,bool vertical,Theorem realp) {
  const ProofRecipe r={.library=true,.name=vertical?"topology vertical line contains coordinate.v1":"topology horizontal line contains coordinate.v1",.arity=3,.derive=vertical?vertical_line_member_schema:horizontal_line_member_schema};
  Theorem law=proof_recipe_apply(&r,fixed,p,Y);
  return bool_implication_transitive(topology_matched(realp,get_thm(law)->x),law);
}
Theorem complex_fixed(Symbol p,Theorem member) {
  Theorem valid=logic_rewrite(member,complex_equation(topology_state,"cpx-set-membership",p,p));
  Theorem law=complex_truth(topology_state,"cpx-normalize",p,p);ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(topology_matched(valid,shape.x),proof_as_application(law,boolean.Impl,shape.x,shape.y));
}
/* Reconstruct once; geometric proofs can use this without opening cpxPair. */
static Theorem complex_coordinate_equality(void) {
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-roundtrip"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),pair=require_complex_pair(topology_state),complexes=require_complex_set(topology_state);
  FolFold folds[3];Symbol ops[]={re,im,pair};for(unsigned i=0;i<3;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol g=term(boolean.And,term(boolean.And,set_in(X,complexes),set_in(Y,complexes)),term(boolean.And,eq_value(unary(re,X),unary(re,Y)),eq_value(unary(im,X),unary(im,Y))));
  Theorem parts=logic_and_right(logic_assume(g)),types=logic_and_left(logic_assume(g));
  Theorem rebuilt=topology_equal_chain(topology_guarded_argument(pair,logic_and_left(parts),unary(im,X),false),topology_guarded_argument(pair,logic_and_right(parts),unary(re,Y),true));
  Theorem from=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",X,X)),complex_fixed(X,logic_and_left(types)));
  Theorem to=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",Y,Y)),complex_fixed(Y,logic_and_right(types)));
  Theorem result=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(from),rebuilt),to);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem plane_connected(void) {
  const char *deps[]={"connected-by-subsets","real-axis-connected","continuous-horizontal","continuous-vertical","continuous-image-connected","connected-union"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *cdeps[]={"cpx-real-valid","cpx-imag-valid","cpx-pair-roundtrip","cpx-normalize","cpx-set-membership"};
  for(unsigned i=0;i<5;++i)require_complex_theorem(topology_state,complex_challenge(cdeps[i]));
  FolFold basic[5];connection_scopes(basic);
  Symbol c=require_complex_set(topology_state),reals=require_real_set(topology_state),pair=require_complex_pair(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),conn=require_plane_connected(topology_state);
  Symbol ops[]={require_horizontal_curve(topology_state),require_vertical_curve(topology_state),require_curve_image_on(topology_state),require_graph_apply(topology_state),pair,re,im,require_real(topology_state),require_to_cpx(topology_state)};FolFold folds[9];
  fol_prove_constant(c);fol_prove_constant(reals);
  for(unsigned i=0;i<9;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem law=topology_truth("connected-by-subsets",c,c);ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  Symbol all=topology_application(shape.x,boolean.And).y,w=fol_witness(all,false),p=term(boolean.P0,w,w),q=term(boolean.P1,w,w);
  ThmBody instance=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=term(boolean.And,boolean.True,instance.x),px=unary(re,p),py=unary(im,p),qx=unary(re,q),qy=unary(im,q);
  Symbol horizontal=coordinate_line(py,false),vertical=coordinate_line(qx,true),join=set_union2(horizontal,vertical),common=term(pair,qx,py);
  Theorem types[]={logic_from_truth(g,complex_truth(topology_state,"cpx-real-valid",p,p)),logic_from_truth(g,complex_truth(topology_state,"cpx-imag-valid",p,p)),logic_from_truth(g,complex_truth(topology_state,"cpx-real-valid",q,q)),logic_from_truth(g,complex_truth(topology_state,"cpx-imag-valid",q,q))};
  Theorem hp=coordinate_line_member(py,px,false,types[0]),vq=coordinate_line_member(qx,qy,true,types[3]);
  Theorem roundp=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",p,p)),complex_fixed(p,logic_extract(g,set_in(p,c))));
  Theorem roundq=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",q,q)),complex_fixed(q,logic_extract(g,set_in(q,c))));
  hp=logic_eq_rewrite(hp,topology_guarded_argument(sets.In,roundp,horizontal,false));
  vq=logic_eq_rewrite(vq,topology_guarded_argument(sets.In,roundq,vertical,false));
  Theorem first=coordinate_line_member(py,qx,false,types[2]),second=coordinate_line_member(qx,py,true,types[1]);
  Theorem intersect=logic_rewrite_reverse(bool_implications_conjoin(first,second),set_intersection_membership(common,horizontal,vertical));
  Theorem nonempty=set_member_nonempty(set_intersect2(horizontal,vertical),common,intersect);
  Theorem hc=coordinate_line_connected(py,false,g),vc=coordinate_line_connected(qx,true,g);
  Theorem connected=topology_implication("connected-union",horizontal,vertical,bool_implications_conjoin(bool_implications_conjoin(hc,vc),nonempty));
  Theorem subset=topology_matched(logic_and_left(logic_rewrite(connected,topology_opened(conn,join,join))),set_subset(join,c));
  Theorem pj=logic_rewrite_reverse(logic_or_intro(hp,set_in(p,vertical),false),set_union2_membership(p,horizontal,vertical));
  Theorem qj=logic_rewrite_reverse(logic_or_intro(vq,set_in(q,horizontal),true),set_union2_membership(q,horizontal,vertical));
  Theorem ex=fol_exists_intro(instance.y,join,bool_implications_conjoin(connected,bool_implications_conjoin(subset,bool_implications_conjoin(pj,qj))));
  Theorem every=fol_all_intro(all,logic_curry(ex));
  Theorem premise=topology_matched(bool_implications_conjoin(logic_from_truth(boolean.True,proof_equation(set_subset_reflexive(c))),every),shape.x);
  Theorem result=logic_close(bool_implication_transitive(premise,proof_as_application(law,boolean.Impl,shape.x,shape.y)));
  for(int i=8;i>=0;--i)fol_fold_end(folds+i);
  connection_end(basic);return result;
}
