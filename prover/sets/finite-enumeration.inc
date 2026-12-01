/* The computational matching factor enumerates to natCard(A), rather than
 * to the arbitrary ordinal choiceLength(A). Close that exact interface using
 * finite cardinality, without evaluating or re-running the enumeration. */
static Theorem finite_ordinal_cardinality(void) {
  Symbol a=X,c=cardinality(a),g=and(cf_finite(a),O(a)),same=eq_value(c,a),h=and(g,not(same));
  Theorem equivalent=logic_from_truth(g,cf_truth("equipotence-reflexive",a,a));
  Theorem sub=cf_use("cardinality-least",a,a,bool_implications_conjoin(logic_extract(g,O(a)),equivalent));
  Theorem strict=cf_use("finite-proper-subset-cardinality",c,a,
    bool_implications_conjoin(logic_extract(h,cf_finite(a)),
      bool_implications_conjoin(logic_weaken(h,sub),logic_and_right(logic_assume(h)))));
  Theorem idempotent=logic_from_truth(h,cf_truth("cardinality-idempotent",a,Y));
  strict=fol_eq_rewrite_bounded(strict,logic_eq_argument(sets.In,idempotent,c,false),NULL);
  strict=matched(strict,set_in(c,c));
  Theorem absent=logic_from_truth(h,set_fact("membership-irreflexive",c,c,not(set_in(c,c))));
  Theorem result=refute_last(strict,absent);
  return fol_rewrite(result,boolean_equation(not(not(same)),same,1,&same));
}
static Theorem finite_choice_length(void) {
  Symbol a=X,g=cf_finite(a),l=unary(require_choice_length(state),a),f=graph(a,l);
  Theorem props=logic_from_truth(g,cf_truth("choice-enumeration-bijection",a,Y));
  Theorem cards=fol_apply_bounded(logic_from_truth(g,proof_equation(cardinal_bijection_cardinality(state,l,a,f))),props,NULL);
  Theorem natural=fol_rewrite(logic_assume(g),opened(require_finite(state),a,a));
  natural=fol_eq_rewrite_bounded(natural,fol_object_congruence(logic_eq_symmetry(cards),unary(require_natural(state),context.Bvar0)),NULL);
  Theorem finite=fol_rewrite_reverse(natural,opened(require_finite(state),l,l));
  Theorem ordinal=logic_and_left(logic_from_truth(g,cf_truth("choice-length-valid",a,Y)));
  Theorem fixed=cf_use("finite-ordinal-cardinality",l,Y,bool_implications_conjoin(finite,ordinal));
  return cf_chain(logic_eq_symmetry(fixed),cards);
}
static Theorem finite_choice_enumeration(void) {
  Symbol a=X,g=cf_finite(a),b=context.Bvar0;
  Theorem equal=cf_chain(cf_use("finite-choice-length",a,Y,logic_assume(g)),logic_eq_symmetry(cf_use("finite-cardinality",a,Y,logic_assume(g))));
  Symbol inj=require_injective_function(state),domain=require_function_domain(state),range=require_function_image(state);
  FolOperator ops[]={{require_choice_enumeration_graph(state),0,2},{inj,0,1},{domain,0,1},{range,0,1}};
  FolFold folds[4];fol_operators_begin(folds,4,ops);
  Symbol f=graph(ctx_lift(a),b),body=and(unary(inj,f),and(eq_value(unary(domain,f),b),eq_value(unary(range,f),ctx_lift(a))));
  Theorem properties=logic_from_truth(g,cf_truth("choice-enumeration-bijection",a,Y));
  Theorem change=fol_object_congruence(equal,body);
  Theorem result=fol_eq_rewrite_bounded(properties,change,NULL);
  fol_operators_end(folds,4);return result;
}
static void finite_enumeration_dependencies(const char*name) {
  const char*const*deps=NULL;
  const char*ordinal[]={"cardinality-least","equipotence-reflexive","finite-proper-subset-cardinality","cardinality-idempotent",NULL};
  const char*length[]={"finite-ordinal-cardinality","choice-enumeration-bijection","choice-length-valid","cardinality-invariant",NULL};
  const char*enumeration[]={"finite-choice-length","finite-cardinality","choice-enumeration-bijection",NULL};
  if(!strcmp(name,"finite-ordinal-cardinality"))deps=ordinal;
  if(!strcmp(name,"finite-choice-length"))deps=length;
  if(!strcmp(name,"finite-choice-enumeration"))deps=enumeration;
  if(deps)for(unsigned i=0;deps[i];++i)require_cardinal_theorem(state,cardinal_challenge(deps[i]));
}
