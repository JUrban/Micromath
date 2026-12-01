/* Changing the live anchor within its face leaves the arity and actual
 * charge premises of a presentation unchanged. */
static Theorem presentation_valid_same_face(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-permutations","orbit-equal","orbit-subset","map-discharge-charge-same-face"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol valid=four_color_presentation_scope_require(s,PS_VALID),orbit=require_map_face_orbit(s),
  finite_orbit=require_finite_orbit(s),darts=require_map_darts(s),face=require_map_face(s),
  card=require_nat_cardinality(s),le=require_integer_le(s),charge=require_map_discharge_charge(s),
  b=context.Bvar0,z=boolean.False;
 FolOperator ops[]={{valid,0,2},{orbit,0,2},{finite_orbit,0,2},{darts,0,1},{face,0,1},{card,0,1},{le,0,2},{charge,0,2},
  {require_to_nat(s),0,1},{require_map_minimal_counterexample(s),0,1},{require_permutation_on(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,hub=p0(X),data=p1(X),m=p0(data),old=p1(data),D=unary(darts,m);
 Theorem given=logic_assume(g),source=fol_rewrite(logic_and_left(given),opened(valid,hub,data));
 Theorem on_face=logic_and_right(given),old_view=opened(orbit,m,old),new_view=opened(orbit,m,Y);
 Theorem raw=fol_rewrite(on_face,proof_congruence(sets.In,proof_refl(Y),old_view));
 Symbol space=pair(D,unary(face,m));
 Theorem normalized=scope_law(s,"map-permutations",m,Y,g);
 Theorem finite=logic_and_left(normalized),perm=logic_and_right(logic_and_right(logic_and_right(normalized)));
 Theorem same=apply(scope_law(s,"orbit-equal",space,pair(old,Y),g),
  bool_implications_conjoin(finite,bool_implications_conjoin(perm,raw)));
 same=fol_rewrite_reverse(same,proof_congruence(equality_axioms.Eq,old_view,new_view));
 Theorem subset=scope_law(s,"orbit-subset",space,old,g);
 Theorem member=apply(apply(logic_from_truth(g,proof_equation(set_subset_eliminate(Y,get_thm(old_view)->f,D))),subset),raw);
 Theorem tails=logic_and_right(source),details=logic_and_right(tails);
 Theorem widths=fol_object_congruence(same,unary(card,b));
 Theorem arity=presentation_fit_chain(logic_eq_symmetry(widths),logic_and_left(details));
 Theorem amounts=apply(scope_law(s,"map-discharge-charge-same-face",pair(m,old),Y,g),
  bool_implications_conjoin(logic_and_left(tails),bool_implications_conjoin(member,same)));
 Theorem positive=fol_object_congruence(amounts,unary(boolean.Not,term(le,b,z)));
 positive=fol_eq_rewrite_bounded(logic_and_right(details),positive,NULL);
 Theorem record=bool_implications_conjoin(logic_and_left(source),
  bool_implications_conjoin(member,bool_implications_conjoin(arity,positive)));
 Theorem out=fol_rewrite_reverse(record,opened(valid,hub,pair(m,Y)));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return fol_align_conclusion(out,goal.y);
}
