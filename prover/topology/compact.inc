/* Compactness uses finite set-sized subfamilies. Cardinal prerequisites are
 * fetched before opening topology scopes and measured separately by the tests. */

static void compact_scopes(FolFold folds[4]) {
  Symbol ops[]={require_plane_compact(topology_state),require_plane_open_cover(topology_state),require_plane_finite_subcover(topology_state),require_finite(topology_state)};
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static void compact_end(FolFold folds[4]){for(int i=3;i>=0;--i)fol_fold_end(folds+i);}
static Theorem finite_subcover_intro(Symbol a,Symbol family,Symbol subfamily,Theorem finite,Theorem subset,Theorem covered) {
  Theorem def=topology_opened(require_plane_finite_subcover(topology_state),a,family);
  Theorem witness=bool_implications_conjoin(finite,bool_implications_conjoin(subset,covered));
  return logic_rewrite_reverse(fol_exists_intro(get_thm(def)->f,subfamily,witness),def);
}
typedef struct {Theorem definition;Symbol all,family,guard;} CompactGoal;
static CompactGoal compact_goal(Symbol a) {
  CompactGoal goal={0};goal.definition=topology_opened(require_plane_compact(topology_state),a,a);
  goal.all=topology_application(get_thm(goal.definition)->f,boolean.And).y;goal.family=fol_witness(goal.all,false);
  goal.guard=term(boolean.And,boolean.True,term(require_plane_open_cover(topology_state),a,goal.family));return goal;
}
static Theorem compact_finish(CompactGoal goal,Theorem typed,Theorem subcover) {
  Theorem every=fol_all_intro(goal.all,logic_curry(subcover));
  return topology_chain(logic_close(topology_matched(bool_implications_conjoin(logic_from_truth(boolean.True,typed),every),get_thm(goal.definition)->f)),proof_symm(goal.definition));
}
static Theorem compact_empty(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-empty"));
  FolFold folds[4];compact_scopes(folds);Symbol z=boolean.False;CompactGoal goal=compact_goal(z);
  Theorem finite=logic_from_truth(goal.guard,topology_cardinal_truth("finite-empty",X,Y));
  Theorem subset=logic_from_truth(goal.guard,proof_equation(set_empty_subset(goal.family)));
  Theorem covered=logic_from_truth(goal.guard,proof_equation(set_empty_subset(set_bigunion(z))));
  Theorem subcover=finite_subcover_intro(z,goal.family,z,finite,subset,covered);
  Theorem result=compact_finish(goal,proof_equation(set_empty_subset(require_complex_set(topology_state))),subcover);
  compact_end(folds);return result;
}
static Theorem singleton_subset_from_member(Symbol p,Symbol a,Theorem member) {
  Symbol s=set_singleton(p),w=set_subset_witness(s,a),g=get_thm(member)->x,h=term(boolean.And,g,set_in(w,s));
  Theorem eq=logic_rewrite(logic_extract(h,set_in(w,s)),set_singleton_membership(w,p));
  Theorem target=logic_eq_rewrite(logic_weaken(h,member),topology_guarded_argument(sets.In,logic_eq_symmetry(eq),a,false));
  return set_subset_intro(s,a,logic_curry(target));
}
static Theorem compact_singleton(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-singleton"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize-valid"));require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold folds[4];compact_scopes(folds);Symbol x=unary(require_to_cpx(topology_state),X),s=set_singleton(x),c=require_complex_set(topology_state);
  CompactGoal goal=compact_goal(s);Symbol family=goal.family,g=goal.guard;
  Theorem cover=logic_rewrite(logic_extract(g,term(require_plane_open_cover(topology_state),s,family)),topology_opened(require_plane_open_cover(topology_state),s,family));
  Theorem self=logic_from_truth(g,proof_symm(set_singleton_contains(x)));
  Theorem inside=topology_subset_member(x,s,set_bigunion(family),logic_and_left(cover),self);
  Theorem ex=logic_rewrite(inside,bigunion_membership(x,family));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Symbol chosen=set_singleton(u);Theorem subset=singleton_subset_from_member(u,family,logic_and_left(witness));
  Theorem in_chosen=logic_from_truth(g,proof_symm(set_singleton_contains(u)));
  Theorem in_union=topology_subset_member(x,u,set_bigunion(chosen),bigunion_contains(u,chosen,in_chosen),logic_and_right(witness));
  Theorem covered=singleton_subset_from_member(x,set_bigunion(chosen),in_union);
  Theorem finite=logic_from_truth(g,topology_cardinal_truth("finite-singleton",u,u));
  Theorem subcover=finite_subcover_intro(s,family,chosen,finite,subset,covered);
  Theorem valid=topology_chain(complex_truth(topology_state,"cpx-normalize-valid",X,X),proof_symm(complex_equation(topology_state,"cpx-set-membership",x,x)));
  Theorem typed=logic_close(singleton_subset_from_member(x,c,logic_from_truth(boolean.True,valid)));
  Theorem result=compact_finish(goal,typed,subcover);compact_end(folds);return result;
}
static Theorem finite_subcover_restrict(void) {
  FolFold folds[4];compact_scopes(folds);
  Symbol a=term(boolean.P0,X,X),b=term(boolean.P1,X,X),op=require_plane_finite_subcover(topology_state),prior=term(op,a,Y),subset=set_subset(b,a),g=term(boolean.And,prior,subset);
  Theorem ex=logic_rewrite(logic_extract(g,prior),topology_opened(op,a,Y));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem covered=topology_subset_chain(b,a,set_bigunion(u),logic_extract(g,subset),logic_and_right(logic_and_right(witness)));
  Theorem result=finite_subcover_intro(b,Y,u,logic_and_left(witness),logic_and_left(logic_and_right(witness)),covered);
  compact_end(folds);return result;
}
static Theorem finite_subcover_union(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-union"));
  FolFold folds[4];compact_scopes(folds);Symbol op=require_plane_finite_subcover(topology_state),a=term(boolean.P0,X,X),b=term(boolean.P1,X,X),family=Y;
  Symbol pa=term(op,a,family),pb=term(op,b,family),g=term(boolean.And,pa,pb),w[2];Theorem witnesses[2];
  for(unsigned i=0;i<2;++i) {
    Theorem ex=logic_rewrite(logic_extract(g,i?pb:pa),topology_opened(op,i?b:a,family));
    w[i]=fol_witness(get_thm(ex)->y,true);witnesses[i]=fol_exists_eliminate(ex);
  }
  Symbol joined=set_union2(w[0],w[1]);
  Theorem law=topology_cardinal_truth("finite-union",w[0],w[1]);ThmBody form=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem finite=bool_implication_transitive(topology_matched(bool_implications_conjoin(logic_and_left(witnesses[0]),logic_and_left(witnesses[1])),form.x),proof_as_application(law,boolean.Impl,form.x,form.y));
  Theorem subsets=bool_implications_conjoin(logic_and_left(logic_and_right(witnesses[0])),logic_and_left(logic_and_right(witnesses[1])));
  Theorem subset=bool_implication_transitive(subsets,set_union_subset(w[0],w[1],family)),covered[2];
  for(unsigned i=0;i<2;++i) {
    Theorem included=logic_from_truth(g,union_subset_side(w[0],w[1],i));
    Theorem union_inclusion=bool_implication_transitive(included,set_bigunion_monotone(w[i],joined));
    covered[i]=topology_subset_chain(i?b:a,set_bigunion(w[i]),set_bigunion(joined),logic_and_right(logic_and_right(witnesses[i])),union_inclusion);
  }
  Theorem covers=bool_implication_transitive(bool_implications_conjoin(covered[0],covered[1]),set_union_subset(a,b,set_bigunion(joined)));
  Theorem result=finite_subcover_intro(set_union2(a,b),family,joined,finite,subset,covers);
  compact_end(folds);return result;
}
static Theorem compact_union(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-subcover-union"));
  FolFold folds[4];compact_scopes(folds);
  Symbol compact=require_plane_compact(topology_state),coverop=require_plane_open_cover(topology_state),subcover=require_plane_finite_subcover(topology_state),u=set_union2(X,Y),c=require_complex_set(topology_state);
  Symbol g=term(boolean.And,unary(compact,X),unary(compact,Y));Theorem conditions[2];
  for(unsigned i=0;i<2;++i)conditions[i]=logic_rewrite(logic_extract(g,unary(compact,i?Y:X)),topology_opened(compact,i?Y:X,i?Y:X));
  Theorem typed=bool_implication_transitive(bool_implications_conjoin(logic_and_left(conditions[0]),logic_and_left(conditions[1])),set_union_subset(X,Y,c));
  Theorem def=topology_opened(compact,u,u);Symbol all=topology_application(get_thm(def)->f,boolean.And).y,family=fol_witness(all,false),cov=term(coverop,u,family),h=term(boolean.And,g,cov);
  Theorem cover=logic_rewrite(logic_extract(h,cov),topology_opened(coverop,u,family)),obtained[2];
  for(unsigned i=0;i<2;++i) {
    Symbol side=i?Y:X;Theorem inclusion=logic_from_truth(h,union_subset_side(X,Y,i));
    Theorem subset=topology_subset_chain(side,u,set_bigunion(family),inclusion,logic_and_left(cover));
    Theorem smaller=logic_rewrite_reverse(bool_implications_conjoin(subset,logic_and_right(cover)),topology_opened(coverop,side,family));
    Theorem choice=fol_all_eliminate(logic_weaken(h,logic_and_right(conditions[i])),family);
    obtained[i]=logic_apply(choice,smaller);
  }
  Theorem combined=topology_implication("finite-subcover-union",term(boolean.Pair,X,Y),family,bool_implications_conjoin(obtained[0],obtained[1]));
  combined=topology_matched(combined,term(subcover,u,family));
  Theorem every=fol_all_intro(all,logic_curry(combined));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,every),get_thm(def)->f),def);
  compact_end(folds);return result;
}
static Theorem finite_subcover_member(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-singleton"));
  FolFold folds[4];compact_scopes(folds);Symbol g=set_in(X,Y),one=set_singleton(X);
  Theorem finite=logic_from_truth(g,topology_cardinal_truth("finite-singleton",X,X));
  Theorem subset=singleton_subset_from_member(X,Y,logic_assume(g));
  Theorem member=logic_from_truth(g,proof_symm(set_singleton_contains(X)));
  Theorem covered=bigunion_contains(X,one,member);
  Theorem result=finite_subcover_intro(X,Y,one,finite,subset,covered);compact_end(folds);return result;
}
static Theorem finite_subcover_adjoin(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-subcover-member"));
  require_topology_theorem(topology_state,jordan_challenge("finite-subcover-union"));
  Symbol a=term(boolean.P0,X,X),b=term(boolean.P1,X,X),prior=term(require_plane_finite_subcover(topology_state),a,Y),member=set_in(b,Y),g=term(boolean.And,prior,member);
  Theorem second=topology_implication("finite-subcover-member",b,Y,logic_extract(g,member));
  return topology_implication("finite-subcover-union",X,Y,bool_implications_conjoin(logic_extract(g,prior),second));
}

static Theorem finite_subcover_indexed(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-image-section"));
  FolFold folds[4],image_fold;compact_scopes(folds);fol_fold_binder_begin(&image_fold,sets.Image,2);
  Symbol a=unary(boolean.P0,X),indices=unary(boolean.P1,X),family=set_image(indices,Y);
  Symbol g=term(require_plane_finite_subcover(topology_state),a,family);
  Theorem subcover=logic_rewrite(logic_assume(g),topology_opened(require_plane_finite_subcover(topology_state),a,family));
  Symbol chosen=fol_witness(get_thm(subcover)->y,true);Theorem parts=fol_exists_eliminate(subcover);
  Theorem section=topology_cardinal_truth("finite-image-section",term(boolean.Pair,chosen,indices),Y);
  ThmBody implication=topology_application(get_thm(section)->f,boolean.Impl);
  Theorem premise=bool_implications_conjoin(logic_and_left(parts),logic_and_left(logic_and_right(parts)));
  section=bool_implication_transitive(topology_matched(premise,implication.x),proof_as_application(section,boolean.Impl,implication.x,implication.y));
  Symbol selected=fol_witness(get_thm(section)->y,true);Theorem witness=fol_exists_eliminate(section);
  Symbol image=set_image(selected,Y);
  Theorem same=topology_matched(logic_and_right(logic_and_right(witness)),eq_value(image,chosen));
  /* Bigunion is unary: use its diagonal congruence rather than retaining a
   * spurious second argument in the transported subset equation. */
  Theorem unions=fol_object_congruence(logic_eq_symmetry(same),set_bigunion(context.Bvar0));
  Theorem covered=logic_eq_rewrite(logic_and_right(logic_and_right(parts)),
    topology_guarded_argument(sets.Subset,unions,a,true));
  const DefinitionChallenge *c=jordan_challenge("finite-subcover-indexed");
  Symbol statement=definition_require(topology_state,&c->recipe);
  ThmBody goal=topology_application(get_thm(topology_opened(statement,X,Y))->f,boolean.Impl);
  Theorem result=fol_exists_intro(goal.y,selected,bool_implications_conjoin(logic_and_left(witness),
    bool_implications_conjoin(logic_and_left(logic_and_right(witness)),covered)));
  fol_fold_end(&image_fold);compact_end(folds);return result;
}

static Theorem compact_relative_cover(void) {
  const char *deps[]={"open-envelope","relative-open-envelope","finite-subcover-indexed"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold basics[4];compact_scopes(basics);
  Symbol envelope=require_plane_open_envelope(topology_state),relative=require_plane_open_in(topology_state),compact=require_plane_compact(topology_state);
  Symbol ops[]={envelope,relative,require_intersection(topology_state),require_select(topology_state),require_plane_open(topology_state)};FolFold folds[5],imagefold;
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol a=X,f=Y,body=term(envelope,context.Bvar0,ctx_lift(a)),family=set_image(f,body);
  Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(f)),term(relative,context.Bvar0,ctx_lift(a)));
  Symbol g=term(boolean.And,unary(compact,a),term(boolean.And,set_subset(a,set_bigunion(f)),every));
  Theorem all=logic_extract(g,every);
  /* Replace each relative-open member by its canonical ambient envelope. */
  Symbol coverop=require_plane_open_cover(topology_state);Theorem coverdef=topology_opened(coverop,a,family);
  Symbol openall=topology_application(get_thm(coverdef)->f,boolean.And).y,w=fol_witness(openall,false),h=term(boolean.And,g,set_in(w,family));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,family)),set_image_membership(w,f,body));
  Symbol u=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Symbol env=term(envelope,u,a);at=topology_matched(at,term(boolean.And,set_in(u,f),eq_value(w,env)));
  Theorem op=logic_from_truth(h,topology_truth("open-envelope",u,a));
  op=logic_eq_rewrite(op,fol_object_congruence(logic_eq_symmetry(logic_and_right(at)),unary(require_plane_open(topology_state),context.Bvar0)));
  Theorem opens=fol_all_intro(openall,logic_curry(op));
  w=set_subset_witness(a,set_bigunion(family));h=term(boolean.And,g,set_in(w,a));
  Theorem covered=topology_subset_member(w,a,set_bigunion(f),logic_extract(h,set_subset(a,set_bigunion(f))),logic_extract(h,set_in(w,a)));
  ex=logic_rewrite(covered,bigunion_membership(w,f));u=fol_witness(get_thm(ex)->y,true);at=fol_exists_eliminate(ex);
  Theorem rel=logic_apply(fol_all_eliminate(logic_weaken(h,all),u),logic_and_left(at));
  Theorem trace=topology_implication("relative-open-envelope",u,a,rel);env=term(envelope,u,a);
  Theorem inside=logic_eq_rewrite(logic_and_right(at),topology_guarded_argument(sets.In,trace,w,true));
  inside=logic_and_left(logic_rewrite(inside,set_intersection_membership(w,env,a)));
  Theorem image_law=set_image_membership(env,f,body);
  Theorem refl=logic_from_truth(h,proof_equation(eq_introduce(proof_refl(env))));
  Theorem in_family=fol_exists_intro(get_thm(image_law)->f,u,bool_implications_conjoin(logic_and_left(at),refl));
  in_family=logic_rewrite_reverse(in_family,image_law);
  covered=fol_exists_intro(get_thm(bigunion_membership(w,family))->f,env,bool_implications_conjoin(in_family,inside));
  covered=logic_rewrite_reverse(covered,bigunion_membership(w,family));
  Theorem subset=set_subset_intro(a,set_bigunion(family),logic_curry(covered));
  Theorem cover=logic_rewrite_reverse(bool_implications_conjoin(subset,opens),coverdef);
  Theorem compactness=logic_rewrite(logic_extract(g,unary(compact,a)),topology_opened(compact,a,a));
  Theorem finite=logic_apply(fol_all_eliminate(logic_and_right(compactness),family),cover);
  /* Retain finite original indices, then transfer coverage using their traces. */
  Theorem selected=topology_implication("finite-subcover-indexed",term(boolean.Pair,a,f),body,finite);
  Symbol indices=fol_witness(get_thm(selected)->y,true);Theorem parts=fol_exists_eliminate(selected);
  Symbol selected_family=set_image(indices,body);
  parts=topology_matched(parts,term(boolean.And,unary(require_finite(topology_state),indices),term(boolean.And,set_subset(indices,f),set_subset(a,set_bigunion(selected_family)))));
  w=set_subset_witness(a,set_bigunion(indices));h=term(boolean.And,g,set_in(w,a));
  covered=topology_subset_member(w,a,set_bigunion(selected_family),logic_weaken(h,logic_and_right(logic_and_right(parts))),logic_extract(h,set_in(w,a)));
  ex=logic_rewrite(covered,bigunion_membership(w,selected_family));Symbol v=fol_witness(get_thm(ex)->y,true);at=fol_exists_eliminate(ex);
  ex=logic_rewrite(logic_and_left(at),set_image_membership(v,indices,body));u=fol_witness(get_thm(ex)->y,true);Theorem origin=fol_exists_eliminate(ex);
  env=term(envelope,u,a);origin=topology_matched(origin,term(boolean.And,set_in(u,indices),eq_value(v,env)));
  Theorem member=topology_subset_member(u,indices,f,logic_weaken(h,logic_and_left(logic_and_right(parts))),logic_and_left(origin));
  rel=logic_apply(fol_all_eliminate(logic_weaken(h,all),u),member);
  trace=topology_implication("relative-open-envelope",u,a,rel);
  inside=logic_eq_rewrite(logic_and_right(at),topology_guarded_argument(sets.In,logic_and_right(origin),w,true));
  inside=logic_rewrite_reverse(bool_implications_conjoin(inside,logic_extract(h,set_in(w,a))),set_intersection_membership(w,env,a));
  inside=logic_eq_rewrite(inside,topology_guarded_argument(sets.In,logic_eq_symmetry(trace),w,true));
  covered=fol_exists_intro(get_thm(bigunion_membership(w,indices))->f,u,bool_implications_conjoin(logic_and_left(origin),inside));
  covered=logic_rewrite_reverse(covered,bigunion_membership(w,indices));
  subset=set_subset_intro(a,set_bigunion(indices),logic_curry(covered));
  Theorem result=finite_subcover_intro(a,f,indices,logic_and_left(parts),logic_and_left(logic_and_right(parts)),subset);
  fol_fold_end(&imagefold);for(int i=4;i>=0;--i)fol_fold_end(folds+i);compact_end(basics);return result;
}

static Theorem compact_finite_union(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-union-closure"));
  require_topology_theorem(topology_state,jordan_challenge("compact-empty"));require_topology_theorem(topology_state,jordan_challenge("compact-union"));
  FolFold folds[4],finitefold;compact_scopes(folds);fol_fold_begin(&finitefold,require_finite(topology_state));
  Symbol compact=require_plane_compact(topology_state),predicate=unary(compact,context.Bvar0);
  Symbol finite=unary(require_finite(topology_state),X),every=quant_all_implies(set_in(context.Bvar0,ctx_lift(X)),predicate),g=term(boolean.And,finite,every);
  Theorem law=topology_cardinal_truth("finite-union-closure",X,predicate);
  ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And),rest=topology_application(premise.y,boolean.And),tail=topology_application(rest.y,boolean.And);
  Theorem empty=logic_from_truth(g,topology_truth("compact-empty",X,Y));
  Theorem evaluation=topology_chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
  empty=logic_rewrite_reverse(topology_matched(empty,get_thm(evaluation)->f),evaluation);
  Symbol pair=fol_witness(tail.x,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),both=term(boolean.And,unary(compact,a),unary(compact,b)),h=term(boolean.And,g,both);
  Theorem next=topology_implication("compact-union",a,b,logic_extract(h,both));
  Theorem closure=fol_all_intro(tail.x,logic_curry(next));
  Theorem assumptions=bool_implications_conjoin(logic_extract(g,finite),bool_implications_conjoin(empty,bool_implications_conjoin(closure,logic_extract(g,every))));
  Theorem result=bool_implication_transitive(topology_matched(assumptions,statement.x),proof_as_application(law,boolean.Impl,statement.x,statement.y));
  evaluation=topology_chain(ite_round_definition(ctx_let(set_bigunion(X),predicate)),fol_evaluate(set_bigunion(X),predicate));
  result=logic_rewrite(result,evaluation);fol_fold_end(&finitefold);compact_end(folds);return result;
}
