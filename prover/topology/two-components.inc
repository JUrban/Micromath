static Theorem path_component_disjoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-component-outside"));path_context_prepare();
  FolFold opens[4],paths[8],extra[5];component_open_scopes(opens,paths,extra);
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),component=require_path_component(topology_state),a=term(component,p,Y),b=term(component,q,Y),joined=require_path_joined(topology_state),g=unary(boolean.Not,term(joined,X,Y));
  Symbol h=term(boolean.And,g,set_in(q,a));Theorem parts=logic_rewrite(logic_extract(h,set_in(q,a)),topology_component_member(q,p,Y));
  Theorem alias=topology_chain(topology_opened(joined,term(boolean.Pair,p,q),Y),proof_symm(topology_opened(joined,X,Y)));
  Theorem connection=logic_rewrite(logic_and_right(parts),alias);
  Theorem outside=topology_negate_after_contradiction(logic_contradiction(connection,logic_extract(h,g),boolean.False));
  Theorem subset=topology_implication("path-component-outside",X,Y,outside);
  Theorem def=set_disjoint_definition(b,a);Symbol all=get_thm(def)->f,w=fol_witness(all,false),k=term(boolean.And,g,set_in(w,b)),rest=set_difference(Y,a);
  Theorem member=topology_subset_member(w,b,rest,logic_weaken(k,subset),logic_extract(k,set_in(w,b)));
  Theorem absent=logic_and_right(logic_rewrite(member,set_difference_membership(w,Y,a)));
  Theorem result=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  result=logic_rewrite(result,set_disjoint_symmetric(b,a));component_open_end(opens,paths,extra);return result;
}
static void two_component_scopes(FolFold opens[4],FolFold paths[8],FolFold extra[5],FolFold two[2]) {
  component_open_scopes(opens,paths,extra);
  Symbol ops[]={require_two_path_components(topology_state),require_two_plane_components(topology_state)};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(two+i,ops[i]);}
}
static void two_component_end(FolFold opens[4],FolFold paths[8],FolFold extra[5],FolFold two[2]) {
  fol_fold_end(two+1);fol_fold_end(two);component_open_end(opens,paths,extra);
}
static Theorem two_path_components_challenge(void) {
  const char *deps[]={"path-component-disjoint","path-component-open","path-component-connected","path-component-self","path-component-subset"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  path_context_prepare();
  FolFold opens[4],paths[8],extra[5],two[2];two_component_scopes(opens,paths,extra,two);
  Symbol open=require_plane_open(topology_state),predicate=require_two_path_components(topology_state),component=require_path_component(topology_state),p=unary(boolean.P0,Y),q=unary(boolean.P1,Y),a=term(component,p,X),b=term(component,q,X),sum=set_union2(a,b),g=term(boolean.And,unary(open,X),term(predicate,X,Y)),c=require_complex_set(topology_state);
  Theorem op=logic_and_left(logic_assume(g)),typed=logic_and_left(logic_rewrite(op,topology_opened(open,X,X))),given=logic_rewrite(logic_and_right(logic_assume(g)),topology_opened(predicate,X,Y)),points=logic_and_left(given),parts=logic_and_right(given);
  Theorem os[2],cs[2],ns[2],subsets[2];Symbol roots[]={p,q},components[]={a,b};
  for(unsigned i=0;i<2;++i){
    Theorem member=i?logic_and_right(points):logic_and_left(points),valid=topology_subset_member(roots[i],X,c,typed,member);
    os[i]=topology_implication("path-component-open",roots[i],X,op);
    cs[i]=topology_implication("path-component-connected",roots[i],X,typed);
    Theorem self=topology_implication("path-component-self",roots[i],X,bool_implications_conjoin(valid,member));
    ns[i]=set_member_nonempty(components[i],roots[i],self);
    subsets[i]=logic_from_truth(g,topology_truth("path-component-subset",roots[i],X));
  }
  Theorem disjoint=topology_implication("path-component-disjoint",Y,X,logic_and_left(parts));
  Theorem contained=bool_implication_transitive(bool_implications_conjoin(subsets[0],subsets[1]),set_union_subset(a,b,X));
  Symbol w=set_subset_witness(X,sum),h=term(boolean.And,g,set_in(w,X));
  Theorem cases=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(parts)),w),logic_extract(h,set_in(w,X))),branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol join=term(require_path_joined(topology_state),term(boolean.Pair,roots[i],w),X),k=term(boolean.And,h,join);
    Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(k,set_in(w,X)),logic_extract(k,join)),topology_component_member(w,roots[i],X));
    branches[i]=logic_rewrite_reverse(logic_or_intro(member,set_in(w,components[1-i]),i),set_union2_membership(w,a,b));
  }
  Theorem cover=set_subset_intro(X,sum,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem equality=logic_rewrite(bool_implications_conjoin(contained,cover),set_extensionality(sum,X));
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(os[0],os[1]),bool_implications_conjoin(bool_implications_conjoin(cs[0],cs[1]),bool_implications_conjoin(bool_implications_conjoin(ns[0],ns[1]),bool_implications_conjoin(disjoint,equality))));
  Theorem def=topology_opened(require_two_plane_components(topology_state),X,term(boolean.Pair,a,b));result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  two_component_end(opens,paths,extra,two);return result;
}
static Theorem continuous_curve_compact(void) {
  require_topology_theorem(topology_state,jordan_challenge("interval-compact"));require_topology_theorem(topology_state,jordan_challenge("continuous-image-compact"));
  FolFold folds[12],extra[4];topology_uniform_scopes(folds);
  Symbol compact=require_plane_compact(topology_state),on=require_curve_image_on(topology_state),image=require_curve_image(topology_state),unit=require_real_unit_interval(topology_state),interval=require_real_interval(topology_state),ops[]={compact,on,image,interval};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol g=unary(require_real_complex_continuous(topology_state),X),z=boolean.False,one=boolean.True;
  Theorem definition=topology_chain(topology_opened(interval,z,one),proof_symm(topology_opened(unit,X,Y)));
  Theorem subset=topology_chain(interval_subset_reals(z,one),proof_congruence(sets.Subset,definition,proof_refl(require_real_set(topology_state))));
  Theorem comp=topology_chain(topology_truth("interval-compact",z,one),proof_diagonal_congruence(compact,definition));
  Theorem result=topology_implication("continuous-image-compact",X,unit,bool_implications_conjoin(logic_assume(g),bool_implications_conjoin(logic_from_truth(g,subset),logic_from_truth(g,comp))));
  Theorem named=topology_chain(topology_opened(image,X,X),proof_symm(topology_opened(on,X,unit)));
  result=logic_rewrite(result,proof_diagonal_congruence(compact,proof_symm(named)));
  for(int i=3;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);return result;
}
static Theorem continuous_curve_complement_open(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-curve-compact"));require_topology_theorem(topology_state,jordan_challenge("compact-closed"));
  FolFold folds[12];topology_uniform_scopes(folds);Symbol curve=unary(require_curve_image(topology_state),X),g=unary(require_real_complex_continuous(topology_state),X),closed=require_plane_closed(topology_state);
  Theorem compact=topology_implication("continuous-curve-compact",X,Y,logic_assume(g)),result=topology_implication("compact-closed",curve,curve,compact);
  result=logic_and_right(logic_rewrite(result,topology_opened(closed,curve,curve)));topology_uniform_end(folds);return result;
}
static Theorem jordan_from_path_components(void) {
  require_topology_theorem(topology_state,jordan_challenge("two-path-components"));require_topology_theorem(topology_state,jordan_challenge("continuous-curve-complement-open"));path_context_prepare();
  FolFold opens[4],paths[8],extra[5],two[2],simplefold,complementfold;two_component_scopes(opens,paths,extra,two);
  Symbol simple=require_simple_closed_curve(topology_state);proof_recipes_add_constructor(simple);fol_fold_begin(&simplefold,simple);
  proof_recipes_add_constructor(require_plane_complement(topology_state));fol_fold_begin(&complementfold,require_plane_complement(topology_state));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("jordan-from-path-components")->recipe);ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x;
  Theorem continuous=logic_and_left(fol_rewrite(logic_and_left(logic_assume(g)),topology_opened(simple,X,X)));
  Theorem op=topology_implication("continuous-curve-complement-open",X,Y,continuous);
  Symbol region=unary(require_plane_complement(topology_state),unary(require_curve_image(topology_state),X));
  Theorem existence=logic_and_right(logic_assume(g));Symbol points=fol_witness(get_thm(existence)->y,true);Theorem witness=fol_exists_eliminate(existence);
  Theorem pieces=topology_implication("two-path-components",region,points,bool_implications_conjoin(op,witness));
  Symbol a=term(require_path_component(topology_state),unary(boolean.P0,points),region),b=term(require_path_component(topology_state),unary(boolean.P1,points),region);
  Theorem result=fol_exists_intro(statement.y,term(boolean.Pair,a,b),pieces);
  fol_fold_end(&complementfold);fol_fold_end(&simplefold);two_component_end(opens,paths,extra,two);return result;
}
