/* Scalar coordinate chains reuse the finite complex graph-walk operations. */
void topology_coordinate_walk_scopes(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold edges[3],FolFold extra[5]) {
  walk_edge_scopes(folds,coordinates,axis,walk,edges);
  Symbol ops[]={require_coordinate_walk(topology_state),require_next_coordinate(topology_state),require_complex_imag_part(topology_state),require_complex_real_part(topology_state),require_to_real(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
void topology_coordinate_walk_end(FolFold folds[12],FolFold coordinates[8],FolFold axis[3],FolFold walk[6],FolFold edges[3],FolFold extra[5]) {
  for(int i=4;i>=0;--i)fol_fold_end(extra+i);
  walk_edge_end(folds,coordinates,axis,walk,edges);
}
static Theorem zero_coordinate_walk(void) {
  require_topology_theorem(topology_state,jordan_challenge("zero-walk-vertex-image"));
  require_topology_theorem(topology_state,jordan_challenge("zero-walk-valid"));require_topology_theorem(topology_state,jordan_challenge("zero-walk-edges"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol reals=require_real_set(topology_state),complexes=require_complex_set(topology_state),w=unary(require_zero_walk(topology_state),X),g=term(boolean.And,set_in(X,Y),set_subset(Y,reals));
  Theorem given=logic_assume(g),realMember=topology_subset_member(X,Y,reals,logic_and_right(given),logic_and_left(given));
  Theorem complexMember=topology_subset_member(X,reals,complexes,logic_from_truth(g,reals_subset_complexes()),realMember),fixed=complex_fixed(X,complexMember);
  Symbol value=unary(require_to_cpx(topology_state),X),image=set_singleton(value);
  Symbol z=set_subset_witness(image,Y),h=term(boolean.And,g,set_in(z,image));
  Theorem same=fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,value));same=topology_equal_chain(same,logic_weaken(h,fixed));
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(same),Y,false);
  Theorem member=logic_eq_rewrite(topology_matched(logic_weaken(h,logic_and_left(given)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem range=set_subset_intro(image,Y,logic_curry(member));
  Theorem rangeShape=topology_exact_truth(topology_truth("zero-walk-vertex-image",X,X));
  range=fol_rewrite_reverse(range,proof_congruence(sets.Subset,rangeShape,proof_refl(Y)));
  Symbol predicate=term(require_next_coordinate(topology_state),context.Bvar0,ctx_lift(Y));
  Theorem all=logic_from_truth(g,topology_truth("zero-walk-edges",X,predicate)),valid=logic_from_truth(g,topology_truth("zero-walk-valid",X,X));
  Theorem def=topology_opened(require_coordinate_walk(topology_state),w,Y),result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_right(given),bool_implications_conjoin(range,all))),get_thm(def)->f),def);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
static Theorem append_coordinate_walk(void) {
  const char *deps[]={"append-walk-valid","append-walk-edges","append-walk-vertex-image"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-real-imag-zero"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol w=unary(boolean.P0,X),v=unary(boolean.P1,X),op=require_coordinate_walk(topology_state),next=require_next_coordinate(topology_state),end=unary(require_walk_end(topology_state),w),pair=term(boolean.Pair,end,v),appended=term(require_append_walk(topology_state),w,v),to=require_to_cpx(topology_state),value=unary(to,v),im=require_complex_imag_part(topology_state);
  Symbol g=term(boolean.And,term(op,w,Y),term(next,pair,Y));
  Theorem given=logic_assume(g),parts=logic_rewrite(logic_and_left(given),topology_opened(op,w,Y)),valid=logic_and_left(parts),rest=logic_and_right(parts),range=logic_and_left(logic_and_right(rest)),oldEdges=logic_and_right(logic_and_right(rest));
  Theorem adjacent=logic_and_right(given),np=logic_rewrite(adjacent,topology_opened(next,pair,Y)),types=logic_and_left(np),members=logic_and_left(logic_and_right(np));
  Theorem coords[2];Symbol points[]={end,v};Theorem reals[]={logic_and_left(types),logic_and_right(types)};
  for(unsigned i=0;i<2;++i)coords[i]=topology_equal_chain(fol_object_congruence(logic_eq_symmetry(real_fixed(points[i],reals[i])),unary(im,context.Bvar0)),topology_exact_under(g,complex_equation(topology_state,"cpx-real-imag-zero",points[i],points[i])));
  Theorem equal=topology_equal_chain(coords[0],logic_eq_symmetry(coords[1]));
  Theorem aligned=logic_rewrite_reverse(logic_or_intro(equal,eq_value(unary(require_complex_real_part(topology_state),end),unary(require_complex_real_part(topology_state),v)),true),topology_opened(require_axis_aligned(topology_state),end,v));
  Theorem newValid=topology_implication("append-walk-valid",w,v,bool_implications_conjoin(valid,aligned));
  Theorem vr=topology_subset_member(v,Y,require_real_set(topology_state),logic_and_left(rest),logic_and_right(members));
  Theorem vc=topology_subset_member(v,require_real_set(topology_state),require_complex_set(topology_state),logic_from_truth(g,reals_subset_complexes()),vr),fixed=complex_fixed(v,vc);
  Theorem valueMember=logic_eq_rewrite(logic_and_right(members),topology_guarded_argument(sets.In,logic_eq_symmetry(fixed),Y,false));
  Symbol single=set_singleton(value),z=set_subset_witness(single,Y),h=term(boolean.And,g,set_in(z,single));
  Theorem same=logic_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,value));
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(same),Y,false);
  Theorem member=logic_eq_rewrite(topology_matched(logic_weaken(h,valueMember),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem singleSub=set_subset_intro(single,Y,logic_curry(member));
  Symbol old=(w);
  range=bool_implication_transitive(bool_implications_conjoin(topology_matched(range,set_subset(fun_image(old),Y)),singleSub),set_union_subset(fun_image(old),single,Y));
  Theorem image=topology_implication("append-walk-vertex-image",w,v,valid);
  range=fol_eq_rewrite_bounded(range,topology_guarded_argument(sets.Subset,logic_eq_symmetry(image),Y,false),NULL);
  Symbol predicate=term(next,context.Bvar0,ctx_lift(Y)),lastPair=term(boolean.Pair,end,value);
  transport=topology_guarded_argument(next,fol_object_congruence(logic_eq_symmetry(fixed),term(boolean.Pair,ctx_lift(end),context.Bvar0)),Y,false);
  Theorem last=logic_eq_rewrite(topology_matched(adjacent,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem evaluation=topology_chain(ite_round_definition(ctx_let(lastPair,predicate)),fol_evaluate(lastPair,predicate));
  last=logic_rewrite_reverse(topology_matched(last,get_thm(evaluation)->f),evaluation);
  Theorem all=topology_implication("append-walk-edges",X,predicate,bool_implications_conjoin(valid,bool_implications_conjoin(oldEdges,last)));
  Theorem def=topology_opened(op,appended,Y),result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(newValid,bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(range,all))),get_thm(def)->f),def);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
static Theorem walk_endpoints_range(void) {
  require_topology_theorem(topology_state,jordan_challenge("walk-vertex-range"));
  Symbol n=topology_walk_count(X),g=unary(require_rectilinear_walk(topology_state),X);
  Theorem valid=logic_assume(g),natural=logic_from_truth(g,topology_walk_count_natural(X));
  Theorem members[]={topology_natural_zero_successor(n,natural),topology_ordinal_self_successor_member(n,g)},results[2];
  Symbol indices[]={boolean.False,n},apply=require_graph_apply(topology_state);
  for(unsigned i=0;i<2;++i) {
    Theorem member=topology_implication("walk-vertex-range",X,indices[i],bool_implications_conjoin(valid,members[i]));
    Symbol op=i?require_walk_end(topology_state):require_walk_start(topology_state);
    FolFold raw;fol_unfold_begin(&raw,op);
    Theorem endpoint=topology_exact_under(g,topology_opened(op,X,X));
    if(i)endpoint=topology_equal_chain(endpoint,topology_guarded_argument(apply,topology_walk_fixed_natural(n,natural),X,true));
    Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(endpoint),fun_image(X),false);
    results[i]=fol_eq_rewrite_bounded(member,transport,NULL);
    fol_fold_end(&raw);
  }
  return bool_implications_conjoin(results[0],results[1]);
}
static Theorem coordinate_walk_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("walk-endpoints-range"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol g=term(require_coordinate_walk(topology_state),X,Y),range=fun_image((X));
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(require_coordinate_walk(topology_state),X,Y)),subset=logic_and_left(logic_and_right(logic_and_right(parts)));
  Theorem members=topology_implication("walk-endpoints-range",X,Y,logic_and_left(parts));
  Theorem start=topology_subset_member(unary(require_walk_start(topology_state),X),range,Y,topology_matched(subset,set_subset(range,Y)),topology_matched(logic_and_left(members),set_in(unary(require_walk_start(topology_state),X),range)));
  Theorem end=topology_subset_member(unary(require_walk_end(topology_state),X),range,Y,topology_matched(subset,set_subset(range,Y)),topology_matched(logic_and_right(members),set_in(unary(require_walk_end(topology_state),X),range)));
  Theorem result=bool_implications_conjoin(start,end);topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
static Theorem advance_coordinate_walk(void) {
  const char *deps[]={"coordinate-walk-endpoints","finite-next-coordinate","next-coordinate-cardinality","append-coordinate-walk","append-walk-start","append-walk-end"};for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5],more[4];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol ops[]={require_advance_coordinate_walk(topology_state),require_upper_coordinates(topology_state),require_following_coordinate(topology_state),require_cardinality(topology_state)};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol op=ops[0],upper=ops[1],start=require_walk_start(topology_state),end=require_walk_end(topology_state),next=require_next_coordinate(topology_state),coord=require_coordinate_walk(topology_state),a=unary(end,X),c=term(ops[2],a,Y),w=term(op,X,Y),b=unary(end,w);
  Symbol g=term(boolean.And,unary(require_finite(topology_state),Y),term(boolean.And,term(coord,X,Y),unary(boolean.Not,eq_value(term(upper,a,Y),boolean.False))));
  Theorem given=logic_assume(g),rest=logic_and_right(given),cw=logic_and_left(rest),parts=logic_rewrite(cw,topology_opened(coord,X,Y)),valid=logic_and_left(parts),typed=logic_and_left(logic_and_right(parts));
  Theorem endpoint=logic_and_right(topology_implication("coordinate-walk-endpoints",X,Y,cw));
  Theorem adjacent=topology_implication("finite-next-coordinate",a,Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(typed,bool_implications_conjoin(endpoint,logic_and_right(rest)))));
  Theorem pairparts=logic_rewrite(adjacent,topology_opened(next,term(boolean.Pair,a,c),Y));
  Theorem cm=logic_and_right(logic_and_left(logic_and_right(pairparts)));
  Theorem cr=topology_subset_member(c,Y,require_real_set(topology_state),typed,cm),cc=topology_subset_member(c,require_real_set(topology_state),require_complex_set(topology_state),logic_from_truth(g,reals_subset_complexes()),cr),fixed=complex_fixed(c,cc);
  Theorem shape=topology_opened(op,X,Y),newValid=topology_implication("append-coordinate-walk",term(boolean.Pair,X,c),Y,bool_implications_conjoin(cw,adjacent));
  /* Keep the following-coordinate and append definitions folded, but align
     their endpoint arguments explicitly: saved/fresh results can use either
     bare walkEnd or walkEnd(X,X). */
  ThmBody actual=topology_application(get_thm(newValid)->y,coord);
  if(actual.x!=get_thm(shape)->f){
    Symbol append=require_append_walk(topology_state);ThmBody left=topology_application(actual.x,append),right=topology_application(get_thm(shape)->f,append),lc=topology_application(left.y,ops[2]),rc=topology_application(right.y,ops[2]);
    Theorem value=proof_congruence(ops[2],fol_equal(lc.x,rc.x),fol_equal(lc.y,rc.y));
    Theorem same=proof_congruence(append,fol_equal(left.x,right.x),value);
    shape=topology_chain(shape,proof_symm(same));
  }
  Theorem transport=topology_guarded_argument(coord,topology_exact_under(g,proof_symm(shape)),Y,false);
  newValid=logic_eq_rewrite(topology_matched(newValid,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem startSame=topology_equal_chain(topology_exact_under(g,proof_diagonal_congruence(start,shape)),topology_implication("append-walk-start",X,c,valid));
  Theorem endSame=topology_equal_chain(topology_equal_chain(topology_exact_under(g,proof_diagonal_congruence(end,shape)),topology_implication("append-walk-end",X,c,valid)),fixed);
  Theorem pairEqual=fol_object_congruence(logic_eq_symmetry(endSame),term(boolean.Pair,ctx_lift(a),context.Bvar0));
  transport=topology_guarded_argument(next,pairEqual,Y,false);
  Theorem actualNext=logic_eq_rewrite(topology_matched(adjacent,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  /* Apply the measure theorem to the actual new endpoint, avoiding a second
     propagation of its cardinality expression through the endpoint equality. */
  Theorem measure=topology_implication("next-coordinate-cardinality",term(boolean.Pair,a,b),Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(typed,actualNext)));
  Theorem result=bool_implications_conjoin(newValid,bool_implications_conjoin(startSame,bool_implications_conjoin(actualNext,measure)));
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return result;
}
