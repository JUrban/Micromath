/* The finite other-edge family turns pairwise exclusion into one neighborhood. */
static Theorem polygon_edge_trace_compact(void) {
  require_topology_theorem(topology_state,jordan_challenge("axis-trace-compact"));
  FolFold folds[12],coordinates[8],axis[3];topology_axis_scopes(folds,coordinates,axis);
  Symbol edge=term(require_polygon_edge(topology_state),X,Y),compact=require_plane_compact(topology_state);
  Theorem def=topology_indexed_trace_definition(X,Y);
  Theorem result=topology_truth("axis-trace-compact",unary(boolean.P0,edge),unary(boolean.P1,edge));
  result=topology_chain(result,proof_diagonal_congruence(compact,proof_symm(def)));
  topology_axis_end(folds,coordinates,axis);return result;
}
static Theorem polygon_other_edges_finite(void) {
  const char *deps[]={"natural-cardinality","finite-subset","finite-image"};for(unsigned k=0;k<3;++k)require_cardinal_theorem(topology_state,cardinal_challenge(deps[k]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));
  Symbol n=topology_walk_count(X),d=unary(require_natural_successor(topology_state),n),family=require_polygon_other_edges(topology_state),finite=require_finite(topology_state),card=require_cardinality(topology_state),nat=require_natural(topology_state);
  Theorem nextNatural=topology_walk_natural_next(n);
  FolFold folds[5];Symbol ops[]={finite,card,nat,require_polygon_edge_trace(topology_state),require_polygon_edge(topology_state)};for(unsigned k=0;k<5;++k)fol_fold_begin(folds+k,ops[k]);
  Theorem fixed=topology_exact_truth(logic_close(topology_walk_fixed_natural(d,logic_from_truth(boolean.True,nextNatural))));
  Theorem size=topology_exact_truth(topology_cardinal_truth("natural-cardinality",d,d));
  size=topology_chain(proof_symm(proof_diagonal_congruence(card,fixed)),topology_chain(size,fixed));
  Theorem finiteD=topology_chain(nextNatural,proof_diagonal_congruence(nat,proof_symm(size)));finiteD=topology_chain(finiteD,proof_symm(topology_opened(finite,d,d)));
  Theorem def=topology_opened(family,X,Y);ThmBody image=topology_application(get_thm(def)->f,sets.Image),select=topology_application(image.x,require_select(topology_state));
  Theorem subset=proof_equation(set_select_subset(select.x,select.y)),law=topology_cardinal_truth("finite-subset",image.x,select.x);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem selected=logic_apply(logic_from_truth(boolean.True,law),topology_matched(bool_implications_conjoin(logic_from_truth(boolean.True,finiteD),logic_from_truth(boolean.True,subset)),arrow.x));
  law=topology_cardinal_truth("finite-image",image.x,image.y);arrow=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem result=logic_close(logic_apply(logic_from_truth(boolean.True,law),topology_matched(selected,arrow.x)));
  result=topology_chain(result,proof_diagonal_congruence(finite,proof_symm(def)));
  for(int k=4;k>=0;--k)fol_fold_end(folds+k);
  return result;
}
static Theorem polygon_edge_local_isolation(void) {
  const char *deps[]={"polygon-other-edges-finite","polygon-edge-trace-compact","polygon-indexed-interior-disjoint","edge-interior-membership","axis-trace-complex","compact-point-separation","point-separated-finite"};for(unsigned k=0;k<7;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[7];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol edge=require_polygon_edge(topology_state),trace=require_polygon_edge_trace(topology_state),familyOp=require_polygon_other_edges(topology_state),other=require_polygon_other_trace(topology_state),interior=require_grid_edge_interior(topology_state),sep=require_plane_point_separated(topology_state),compact=require_plane_compact(topology_state),ops[]={edge,trace,familyOp,other,interior,sep,compact};
  fol_prove_unary(interior);proof_recipes_add_constructor(interior);for(unsigned k=0;k<7;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol grid=unary(boolean.P0,Y),pair=unary(boolean.P1,Y),index=unary(boolean.P0,pair),point=unary(boolean.P1,pair),family=term(familyOp,X,index),chosen=term(edge,X,index),inside=unary(interior,chosen),challenge=definition_require(topology_state,&jordan_challenge("polygon-edge-local-isolation")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),polygon=logic_and_left(given),rest=logic_and_right(given),bound=logic_and_left(rest),member=logic_and_right(rest);
  Theorem membership=topology_exact_truth(topology_truth("edge-interior-membership",chosen,point)),parts=logic_rewrite(topology_matched(member,get_thm(membership)->out),membership);
  Theorem typed=topology_subset_member(point,term(require_axis_trace(topology_state),unary(boolean.P0,chosen),unary(boolean.P1,chosen)),require_complex_set(topology_state),logic_from_truth(g,topology_truth("axis-trace-complex",unary(boolean.P0,chosen),unary(boolean.P1,chosen))),logic_and_left(parts));
  Symbol every=separated_family(point,family),u=fol_witness(every,false),h=term(boolean.And,g,set_in(u,family));
  Theorem familyDef=topology_opened(familyOp,X,index);ThmBody image=topology_application(get_thm(familyDef)->f,sets.Image),select=topology_application(image.x,require_select(topology_state));
  Theorem origin=logic_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(u),familyDef));origin=logic_rewrite(origin,set_image_membership(u,image.x,image.y));
  Symbol j=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  origin=topology_matched(origin,term(boolean.And,set_in(j,image.x),eq_value(u,term(trace,X,j))));
  Theorem condition=topology_chain(set_select_membership(j,select.x,select.y),proof_congruence(boolean.And,proof_refl(set_in(j,select.x)),fol_evaluate(j,select.y))),indices=logic_rewrite(logic_and_left(origin),condition);
  Theorem disjoint=topology_implication("polygon-indexed-interior-disjoint",X,term(boolean.Pair,grid,term(boolean.Pair,j,index)),bool_implications_conjoin(logic_weaken(h,polygon),bool_implications_conjoin(bool_implications_conjoin(logic_and_left(indices),logic_weaken(h,bound)),logic_and_right(indices))));
  Symbol edgeTrace=term(trace,X,j);disjoint=topology_matched(disjoint,set_disjoint(edgeTrace,inside));disjoint=logic_rewrite(disjoint,set_disjoint_symmetric(edgeTrace,inside));
  Theorem absent=set_disjoint_member(inside,edgeTrace,point,disjoint,topology_matched(logic_weaken(h,member),set_in(point,inside)));
  Theorem comp=logic_from_truth(h,topology_truth("polygon-edge-trace-compact",X,j));
  if(get_thm(comp)->y!=unary(compact,edgeTrace)) {
    Theorem traceDef=topology_opened(trace,X,j),foldCompact=proof_diagonal_congruence(compact,proof_symm(traceDef));
    comp=logic_rewrite(topology_matched(comp,get_thm(foldCompact)->out),foldCompact);
  }
  Theorem topology_separation=topology_implication("compact-point-separation",point,edgeTrace,bool_implications_conjoin(comp,bool_implications_conjoin(logic_weaken(h,typed),absent)));
  if(get_thm(topology_separation)->y!=term(sep,point,edgeTrace)) {
    Theorem sepDef=topology_opened(sep,point,edgeTrace);
    topology_separation=logic_rewrite_reverse(topology_matched(topology_separation,get_thm(sepDef)->f),sepDef);
  }
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(logic_and_right(origin)),term(sep,ctx_lift(point),context.Bvar0));
  topology_separation=logic_eq_rewrite(topology_matched(topology_separation,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem all=fol_all_intro(every,logic_curry(topology_matched(topology_separation,term(sep,point,u)))),finite=logic_from_truth(g,topology_truth("polygon-other-edges-finite",X,index));
  Theorem result=topology_implication("point-separated-finite",point,family,bool_implications_conjoin(typed,bool_implications_conjoin(finite,all)));
  result=logic_rewrite(result,proof_congruence(sep,proof_refl(point),proof_symm(topology_opened(other,X,index))));
  for(int k=6;k>=0;--k)fol_fold_end(named+k);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

static Theorem polygon_other_trace_inclusion(void) {
  FolFold folds[12],named[4];topology_uniform_scopes(folds);
  Symbol trace=require_polygon_edge_trace(topology_state),familyOp=require_polygon_other_edges(topology_state),other=require_polygon_other_trace(topology_state),edge=require_polygon_edge(topology_state),ops[]={trace,familyOp,other,edge};for(unsigned k=0;k<4;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol j=unary(boolean.P0,Y),k=unary(boolean.P1,Y),value=term(trace,X,j),family=term(familyOp,X,k),joined=term(other,X,k),challenge=definition_require(topology_state,&jordan_challenge("polygon-other-trace-inclusion")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem def=topology_opened(familyOp,X,k);ThmBody image=topology_application(get_thm(def)->f,sets.Image),select=topology_application(image.x,require_select(topology_state));
  Theorem membership=topology_chain(set_select_membership(j,select.x,select.y),proof_congruence(boolean.And,proof_refl(set_in(j,select.x)),fol_evaluate(j,select.y)));
  Theorem index=logic_rewrite_reverse(topology_matched(logic_assume(g),get_thm(membership)->f),membership);
  Theorem familyMember=image_value_member(image.x,image.y,j,value,index);
  familyMember=logic_rewrite_reverse(familyMember,proof_congruence(sets.In,proof_refl(value),def));
  Symbol z=set_subset_witness(value,joined),h=term(boolean.And,g,set_in(z,value));Theorem unionMember=bigunion_membership(z,family);
  Theorem included=fol_exists_intro(get_thm(unionMember)->f,value,bool_implications_conjoin(logic_weaken(h,familyMember),logic_and_right(logic_assume(h))));
  included=logic_rewrite_reverse(included,unionMember);
  Theorem unionDef=topology_opened(other,X,k);included=logic_rewrite_reverse(included,proof_congruence(sets.In,proof_refl(z),unionDef));
  Theorem result=set_subset_intro(value,joined,logic_curry(included));
  for(int q=3;q>=0;--q)fol_fold_end(named+q);
  topology_uniform_end(folds);return result;
}
static Theorem polygon_parity_other_trace_crossing(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-other-trace-inclusion"));require_topology_theorem(topology_state,jordan_challenge("polygon-parity-isolated-crossing"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[6];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state),trace=require_polygon_edge_trace(topology_state),other=require_polygon_other_trace(topology_state),cross=require_ray_crossing(topology_state),parity=require_polygon_parity(topology_state),ops[]={indexed,trace,other,cross,parity,sets.Disjoint};for(unsigned k=0;k<6;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol w=boolean.P0,k=boolean.P1,a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),unionTrace=term(other,w,k),move=term(require_axis_trace(topology_state),a,b),challenge=definition_require(topology_state,&jordan_challenge("polygon-parity-other-trace-crossing")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),same=logic_and_left(given),rest=logic_and_right(given),bound=logic_and_left(rest),remaining=logic_and_right(rest),first=logic_and_left(remaining),tail=logic_and_right(remaining),absent=logic_and_left(tail),disjoint=logic_and_right(tail);
  Theorem rule=topology_truth("polygon-parity-isolated-crossing",X,Y);ThmBody arrow=topology_application(get_thm(rule)->f,boolean.Impl),outer=topology_application(arrow.x,boolean.And),inner=topology_application(outer.y,boolean.And),next=topology_application(inner.y,boolean.And),last=topology_application(next.y,boolean.And);Symbol all=last.y,j=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl),away=topology_application(at.y,boolean.Impl);Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,away.x),edgeTrace=term(trace,w,j);
  Theorem inclusion=topology_implication("polygon-other-trace-inclusion",w,term(boolean.Pair,j,k),bool_implications_conjoin(logic_extract(local,at.x),logic_and_right(logic_assume(local))));
  Theorem reverse=logic_rewrite(topology_matched(logic_weaken(local,disjoint),set_disjoint(unionTrace,move)),set_disjoint_symmetric(unionTrace,move));
  Theorem law=set_disjoint_subset(move,unionTrace,edgeTrace);
  Theorem reduced=bool_implication_transitive(topology_matched(bool_implications_conjoin(reverse,inclusion),get_thm(law)->x),law);
  reduced=logic_rewrite(reduced,set_disjoint_symmetric(move,edgeTrace));
  Theorem every=fol_all_intro(all,logic_curry(logic_curry(topology_matched(reduced,away.y))));
  Theorem premises=bool_implications_conjoin(same,bool_implications_conjoin(bound,bool_implications_conjoin(first,bool_implications_conjoin(absent,every))));
  Theorem result=logic_apply(logic_from_truth(g,rule),topology_matched(premises,arrow.x));
  for(int q=5;q>=0;--q)fol_fold_end(named+q);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

static Theorem polygon_edge_isolating_ball(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-edge-local-isolation"));require_topology_theorem(topology_state,jordan_challenge("point-separated-ball"));
  FolFold folds[12],named[3];topology_uniform_scopes(folds);
  Symbol sep=require_plane_point_separated(topology_state),other=require_polygon_other_trace(topology_state),polygon=require_grid_polygon(topology_state),ops[]={sep,other,polygon};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol pair=unary(boolean.P1,Y),index=unary(boolean.P0,pair),point=unary(boolean.P1,pair),challenge=definition_require(topology_state,&jordan_challenge("polygon-edge-isolating-ball")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem separated=topology_implication("polygon-edge-local-isolation",X,Y,logic_assume(g));
  Theorem result=topology_implication("point-separated-ball",point,term(other,X,index),separated);
  for(int k=2;k>=0;--k)fol_fold_end(named+k);
  topology_uniform_end(folds);return result;
}

static Theorem axis_trace_avoiding_ball(void) {
  require_topology_theorem(topology_state,jordan_challenge("axis-trace-ball"));
  FolFold folds[12],coordinates[8],axis[3],disjointFold;topology_axis_scopes(folds,coordinates,axis);fol_fold_begin(&disjointFold,sets.Disjoint);
  Symbol a=boolean.P0,b=boolean.P1,set=unary(boolean.P0,Y),data=unary(boolean.P1,Y),ball=term(require_plane_ball(topology_state),unary(boolean.P0,data),unary(boolean.P1,data)),trace=term(require_axis_trace(topology_state),a,b),challenge=definition_require(topology_state,&jordan_challenge("axis-trace-avoiding-ball")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),subset=topology_implication("axis-trace-ball",X,data,logic_and_right(given)),law=set_disjoint_subset(set,ball,trace);
  Theorem result=bool_implication_transitive(topology_matched(bool_implications_conjoin(logic_and_left(given),subset),get_thm(law)->x),law);
  fol_fold_end(&disjointFold);topology_axis_end(folds,coordinates,axis);return result;
}

static Theorem horizontal_ball_straddle(void) {
  require_topology_theorem(topology_state,jordan_challenge("ball-coordinates"));require_topology_theorem(topology_state,jordan_challenge("absolute-strict-upper"));
  const char *deps[]={"real-rational-density","real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-neg-valid","real-le-transitive","real-normalize-valid"};for(unsigned k=0;k<9;++k)require_real_theorem(topology_state,real_challenge(deps[k]));
  FolFold folds[12],coordinates[8],ratFold;topology_coordinate_segment_scopes(folds,coordinates);fol_fold_begin(&ratFold,require_rational(topology_state));
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),s=unary(re,X),t=unary(im,X),r=Y,lt=require_real_less(topology_state),add=require_real_add(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state),to=require_to_real(topology_state),real=require_real(topology_state),g=term(lt,boolean.False,r),lower=term(sub,s,r),upper=term(add,s,r);
  Theorem positive=logic_assume(g),right=strict_add(boolean.False,r,s,positive);
  Theorem zeroadd=topology_chain(real_eq("real-add-comm",boolean.False,s),real_eq("real-add-zero",s,s));
  right=logic_rewrite(right,proof_congruence(lt,zeroadd,real_eq("real-add-comm",r,s)));
  right=logic_rewrite(right,lt_first_normalized(s,upper));
  Theorem left=logic_rewrite_reverse(logic_rewrite(right,proof_congruence(lt,proof_refl(s),real_eq("real-add-comm",s,r))),subtract_compare(s,r,s));
  Theorem ex[2]={real_use("real-rational-density",lower,s,left),real_use("real-rational-density",s,upper,right)},bounds[2],typed[2],inside[2],side[2];Symbol values[2];
  for(unsigned k=0;k<2;++k) {
    Symbol q=fol_witness(get_thm(ex[k])->y,true);values[k]=unary(to,q);Theorem at=logic_and_right(fol_exists_eliminate(ex[k]));
    Symbol lo=k?s:lower,hi=k?upper:s;
    Theorem below=logic_rewrite_reverse(logic_and_left(at),comparison_second_normalized(lt,lo,q)),above=logic_rewrite_reverse(logic_and_right(at),lt_first_normalized(q,hi));
    side[k]=k?below:above;
    if(k)below=topology_weak_strict(lower,s,values[k],topology_strict_to_weak(lower,s,left),below);
    else above=topology_strict_weak(values[k],s,upper,above,topology_strict_to_weak(s,upper,right));
    bounds[k]=logic_rewrite_reverse(bool_implications_conjoin(below,above),real_ball_bounds(values[k],s,r));
    typed[k]=logic_from_truth(g,real_truth(topology_state,"real-normalize-valid",q,q));
  }
  Theorem same=topology_chain(topology_opened(sub,t,t),real_eq("real-add-inverse",t,t));same=topology_chain(proof_diagonal_congruence(abs,same),abs_zero_value());
  Theorem height=logic_rewrite_reverse(positive,proof_congruence(lt,same,proof_refl(r)));
  for(unsigned k=0;k<2;++k) {
    Theorem coords=topology_exact_truth(topology_truth("ball-coordinates",term(boolean.Pair,values[k],t),term(boolean.Pair,X,r)));
    inside[k]=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(bounds[k],height),get_thm(coords)->f),coords);
  }
  Symbol challenge=definition_require(topology_state,&jordan_challenge("horizontal-ball-straddle")->recipe),target=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(target,term(boolean.Pair,values[0],values[1]),bool_implications_conjoin(bool_implications_conjoin(typed[0],typed[1]),bool_implications_conjoin(bool_implications_conjoin(side[0],side[1]),bool_implications_conjoin(inside[0],inside[1]))));
  (void)real;fol_fold_end(&ratFold);topology_coordinate_segment_end(folds,coordinates);return result;
}

static Theorem horizontal_avoiding_straddle(void) {
  require_topology_theorem(topology_state,jordan_challenge("horizontal-ball-straddle"));require_topology_theorem(topology_state,jordan_challenge("axis-trace-avoiding-ball"));require_complex_theorem(topology_state,complex_challenge("cpx-pair-imag"));
  FolFold folds[12],coordinates[8],axis[3],disjointFold;topology_axis_scopes(folds,coordinates,axis);fol_fold_begin(&disjointFold,sets.Disjoint);
  Symbol r=unary(boolean.P0,Y),obstacle=unary(boolean.P1,Y),height=unary(require_complex_imag_part(topology_state),X),pair=require_complex_pair(topology_state),aligned=require_axis_aligned(topology_state),challenge=definition_require(topology_state,&jordan_challenge("horizontal-avoiding-straddle")->recipe);ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x;
  Theorem given=logic_assume(g),ex=topology_implication("horizontal-ball-straddle",X,r,logic_and_left(given));Symbol witness=fol_witness(get_thm(ex)->y,true),a=unary(boolean.P0,witness),b=unary(boolean.P1,witness),left=term(pair,a,height),right=term(pair,b,height);Theorem at=fol_exists_eliminate(ex),rest=logic_and_right(at),members=logic_and_right(rest);
  Theorem same=topology_chain(complex_equation(topology_state,"cpx-pair-imag",a,height),proof_symm(complex_equation(topology_state,"cpx-pair-imag",b,height)));
  Theorem alignment=topology_opened(aligned,left,right);ThmBody options=topology_application(get_thm(alignment)->f,boolean.Or);
  Theorem direction=logic_or_intro(topology_matched(topology_exact_under(g,same),options.y),options.x,true);direction=logic_rewrite_reverse(direction,alignment);
  Theorem apart=topology_implication("axis-trace-avoiding-ball",term(boolean.Pair,left,right),term(boolean.Pair,obstacle,term(boolean.Pair,X,r)),bool_implications_conjoin(logic_and_right(given),bool_implications_conjoin(direction,members)));
  Theorem body=bool_implications_conjoin(logic_and_left(at),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(members,apart)));
  Theorem result=fol_exists_intro(statement.y,term(boolean.Pair,a,b),body);
  fol_fold_end(&disjointFold);topology_axis_end(folds,coordinates,axis);return result;
}

static Theorem vertical_isolated_crossing(void) {
  const char *deps[]={"point-separated-ball","horizontal-avoiding-straddle","vertical-ray-crossing-step"};for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-real"));require_complex_theorem(topology_state,complex_challenge("cpx-pair-imag"));
  FolFold folds[12],coordinates[8],axis[3],named[3];topology_axis_scopes(folds,coordinates,axis);
  Symbol pair=require_complex_pair(topology_state),lt=require_real_less(topology_state),sep=require_plane_point_separated(topology_state),cross=require_ray_crossing(topology_state),ops[]={sep,cross,sets.Disjoint};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol l=unary(boolean.P0,boolean.P0),u=unary(boolean.P1,boolean.P0),c=boolean.P1,t=unary(boolean.P0,Y),obstacle=unary(boolean.P1,Y),center=term(pair,c,t),challenge=definition_require(topology_state,&jordan_challenge("vertical-isolated-crossing")->recipe);ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x;
  Theorem given=logic_assume(g),heights=logic_and_left(given),ex=topology_implication("point-separated-ball",center,obstacle,logic_and_right(given));Symbol radius=fol_witness(get_thm(ex)->y,true);Theorem rp=fol_exists_eliminate(ex);
  ex=topology_implication("horizontal-avoiding-straddle",center,term(boolean.Pair,radius,obstacle),bool_implications_conjoin(logic_and_right(logic_and_left(rp)),logic_and_right(rp)));
  Symbol witness=fol_witness(get_thm(ex)->y,true),a=unary(boolean.P0,witness),b=unary(boolean.P1,witness);Theorem at=fol_exists_eliminate(ex),rest=logic_and_right(at),sides=logic_and_left(rest),apart=logic_and_right(logic_and_right(rest));
  Theorem cx=complex_equation(topology_state,"cpx-pair-real",c,t),cy=complex_equation(topology_state,"cpx-pair-imag",c,t);
  Theorem first=topology_chain(proof_congruence(lt,proof_refl(a),cx),comparison_second_normalized(lt,a,c)),second=topology_chain(proof_congruence(lt,cx,proof_refl(b)),lt_first_normalized(c,b));
  first=logic_rewrite(topology_matched(logic_and_left(sides),get_thm(first)->out),first);second=logic_rewrite(topology_matched(logic_and_right(sides),get_thm(second)->out),second);
  Theorem weak= topology_strict_to_weak(c,b,second),lower=topology_strict_to_weak(l,t,topology_matched(logic_and_left(heights),term(lt,l,t)));
  Theorem crossings=topology_implication("vertical-ray-crossing-step",X,term(boolean.Pair,term(boolean.Pair,a,b),t),bool_implications_conjoin(bool_implications_conjoin(lower,logic_and_right(heights)),bool_implications_conjoin(first,weak)));
  Theorem left=topology_chain(proof_congruence(pair,proof_refl(a),cy),complex_pair_input_normalized(topology_state,a,t,true)),right=topology_chain(proof_congruence(pair,proof_refl(b),cy),complex_pair_input_normalized(topology_state,b,t,true));
  Theorem move=proof_congruence(require_axis_trace(topology_state),left,right),transport=proof_congruence(sets.Disjoint,proof_refl(obstacle),move);
  apart=logic_rewrite(topology_matched(apart,get_thm(transport)->out),transport);
  Theorem body=bool_implications_conjoin(logic_and_left(at),bool_implications_conjoin(bool_implications_conjoin(first,second),bool_implications_conjoin(crossings,apart)));
  Theorem result=fol_exists_intro(statement.y,term(boolean.Pair,a,b),body);
  (void)u;for(int k=2;k>=0;--k)fol_fold_end(named+k);
  topology_axis_end(folds,coordinates,axis);return result;
}

static Theorem polygon_vertical_local_parity(void) {
  const char *deps[]={"vertical-isolated-crossing","vertical-edge-interior-point","polygon-edge-local-isolation","polygon-parity-other-trace-crossing"};for(unsigned k=0;k<4;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[7];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state),other=require_polygon_other_trace(topology_state),interior=require_grid_edge_interior(topology_state),sep=require_plane_point_separated(topology_state),cross=require_ray_crossing(topology_state),parity=require_polygon_parity(topology_state),ops[]={indexed,other,interior,sep,cross,parity,sets.Disjoint};fol_prove_unary(interior);for(unsigned k=0;k<7;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol w=boolean.P0,index=boolean.P1,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),levels=unary(boolean.P0,data),coords=unary(boolean.P1,data),c=unary(boolean.P0,coords),t=unary(boolean.P1,coords),pair=require_complex_pair(topology_state),point=term(pair,c,t),obstacle=term(other,w,index),challenge=definition_require(topology_state,&jordan_challenge("polygon-vertical-local-parity")->recipe);ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x;
  Theorem given=logic_assume(g),polygon=logic_and_left(given),rest=logic_and_right(given),bound=logic_and_left(rest),tail=logic_and_right(rest),types=logic_and_left(tail),last=logic_and_right(tail),between=logic_and_left(last),edgeEq=logic_and_right(last);
  Theorem member=topology_implication("vertical-edge-interior-point",levels,coords,bool_implications_conjoin(types,between));
  Theorem interiors=fol_object_congruence(logic_eq_symmetry(edgeEq),unary(interior,context.Bvar0)),change=topology_guarded_argument(sets.In,interiors,point,true);
  member=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem separated=topology_implication("polygon-edge-local-isolation",w,term(boolean.Pair,grid,term(boolean.Pair,index,point)),bool_implications_conjoin(polygon,bool_implications_conjoin(bound,member)));
  Theorem ex=topology_implication("vertical-isolated-crossing",term(boolean.Pair,levels,c),term(boolean.Pair,t,obstacle),bool_implications_conjoin(between,separated));
  Symbol witness=fol_witness(get_thm(ex)->y,true),a=unary(boolean.P0,witness),b=unary(boolean.P1,witness),left=term(pair,a,t),right=term(pair,b,t);Theorem at=fol_exists_eliminate(ex),body=logic_and_right(at),conclusions=logic_and_right(body),crossings=logic_and_left(conclusions),apart=logic_and_right(conclusions);
  Theorem leftCross=topology_guarded_argument(cross,logic_eq_symmetry(edgeEq),left,false),rightCross=topology_guarded_argument(cross,logic_eq_symmetry(edgeEq),right,false);
  rightCross=logic_eq_congruence(boolean.Not,rightCross,rightCross);change=logic_eq_congruence(boolean.And,leftCross,rightCross);
  crossings=logic_eq_rewrite(topology_matched(crossings,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem same=topology_exact_under(g,topology_chain(complex_equation(topology_state,"cpx-pair-imag",a,t),proof_symm(complex_equation(topology_state,"cpx-pair-imag",b,t))));
  Theorem premise=bool_implications_conjoin(same,bool_implications_conjoin(bound,bool_implications_conjoin(logic_and_left(crossings),bool_implications_conjoin(logic_and_right(crossings),apart))));
  Theorem opposite=topology_implication("polygon-parity-other-trace-crossing",term(boolean.Pair,w,index),term(boolean.Pair,left,right),premise);
  Theorem result=fol_exists_intro(statement.y,term(boolean.Pair,a,b),bool_implications_conjoin(logic_and_left(at),bool_implications_conjoin(logic_and_left(body),bool_implications_conjoin(apart,opposite))));
  for(int k=6;k>=0;--k)fol_fold_end(named+k);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
