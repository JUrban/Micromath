#include "internal.h"

static Theorem count_both(Theorem a,Theorem b){return bool_implications_conjoin(a,b);}
static ThmBody count_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
typedef struct {FolFold base[12],extra[8];} CountScopes;
static void count_begin(CountScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[]={
    {require_plane_connected(topology_state),0,1},
    {require_path_connected(topology_state),0,1},
    {require_path_joined(topology_state),0,2},
    {require_at_most_two_path_components(topology_state),0,1},
    {require_two_path_components(topology_state),0,2},
    {require_simple_closed_curve(topology_state),0,1},
    {require_curve_image(topology_state),0,1},
    {require_plane_complement(topology_state),0,1}};
  fol_operators_begin(s->extra,8,ops);
}
static void count_end(CountScopes *s){fol_operators_end(s->extra,8);topology_uniform_end(s->base);}

static Theorem two_path_components_from_bounds(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-connected"));
  CountScopes scopes;count_begin(&scopes);
  ThmBody law=count_law("two-path-components-from-bounds");Symbol g=law.x;
  Theorem given=logic_assume(g),typed=logic_and_left(given),rest=logic_and_right(given),
          disconnected=logic_and_left(rest),upper=logic_and_right(rest);
  Symbol pathConnected=require_path_connected(topology_state),joined=require_path_joined(topology_state);
  Theorem pcDef=topology_opened(pathConnected,X,X);
  Symbol all=topology_application(get_thm(pcDef)->f,boolean.And).y;
  /* Connectedness would follow if every pair were joined. Use the actual
   * choice counterexample of that one paired quantifier. */
  proof_profile_enter("component count: unjoined representatives");
  Symbol h=term(boolean.And,g,all);
  Theorem pc=fol_rewrite_reverse(count_both(logic_weaken(h,typed),logic_and_right(logic_assume(h))),pcDef);
  Theorem connected=topology_matched(topology_implication("path-connected",X,X,pc),unary(require_plane_connected(topology_state),X));
  Theorem notAll=topology_negate_after_contradiction(logic_contradiction(connected,topology_matched(logic_weaken(h,disconnected),unary(boolean.Not,get_thm(connected)->y)),boolean.False));
  ThmBody quant=topology_application(all,quantifiers.AllImpl);
  Symbol body=fol_body(all,false),w=fol_witness(all,false);
  Theorem at=topology_chain(quant_all_implies_definition(quant.x,quant.y),quant_all_counterexample(body));
  at=topology_chain(at,fol_evaluate(w,body));
  Theorem failed=fol_rewrite(notAll,proof_diagonal_congruence(boolean.Not,at));
  ThmBody evaluated=topology_application(get_thm(at)->f,boolean.Impl);
  failed=fol_rewrite(failed,proof_diagonal_congruence(boolean.Not,bool_implies_not_and(evaluated.x,evaluated.y)));
  Symbol conjunction=term(boolean.And,evaluated.x,unary(boolean.Not,evaluated.y));
  failed=fol_rewrite(failed,proof_equation_symm(proof_instantiate(boolean.involution,conjunction,Y)));
  Theorem members=logic_and_left(failed),unjoined=logic_and_right(failed);
  Symbol p=unary(boolean.P0,w),q=unary(boolean.P1,w),pair=term(boolean.Pair,p,q);
  /* pathJoined reads only the projections. Prove this conversion explicitly;
   * pair(p0(w),p1(w)) need not equal the arbitrary object w. */
  Theorem raw=topology_opened(joined,w,X),packed=topology_opened(joined,pair,X);
  Theorem same=topology_chain(raw,topology_chain(fol_equal(get_thm(raw)->f,get_thm(packed)->f),proof_symm(packed)));
  unjoined=fol_rewrite(unjoined,proof_diagonal_congruence(boolean.Not,same));
  proof_profile_leave();

  proof_profile_enter("component count: coverage and witness");
  Theorem def=topology_opened(require_two_path_components(topology_state),X,pair);
  ThmBody top=topology_application(get_thm(def)->f,boolean.And),tail=topology_application(top.y,boolean.And);
  Symbol cover=tail.y,z=fol_witness(cover,false),local=term(boolean.And,g,set_in(z,X));
  Theorem allTriples=fol_rewrite(upper,topology_opened(require_at_most_two_path_components(topology_state),X,X));
  Theorem alternatives=fol_apply_bounded(fol_all_eliminate(logic_weaken(local,allTriples),term(boolean.Pair,pair,z)),
      count_both(logic_weaken(local,members),logic_and_right(logic_assume(local))),NULL);
  ThmBody choices=topology_application(get_thm(alternatives)->y,boolean.Or);
  Symbol bad=term(boolean.And,local,choices.x),good=term(boolean.And,local,choices.y);
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(bad)),logic_weaken(bad,unjoined),choices.y);
  Theorem either=logic_or_cases(alternatives,impossible,logic_and_right(logic_assume(good)));
  Theorem coverage=fol_all_intro(cover,logic_curry(either));
  Theorem witness=fol_rewrite_reverse(topology_matched(count_both(members,count_both(unjoined,coverage)),get_thm(def)->f),def);
  Theorem result=fol_exists_intro(law.y,pair,witness);
  proof_profile_leave();count_end(&scopes);return result;
}
static Theorem jordan_two_path_components(void) {
  const char *deps[]={"two-path-components-from-bounds","jordan-complement-disconnected","jordan-at-most-two-components"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  CountScopes scopes;count_begin(&scopes);ThmBody law=count_law("jordan-two-path-components");Symbol g=law.x;
  Theorem simple=topology_matched(logic_assume(g),unary(require_simple_closed_curve(topology_state),X));
  Theorem disconnected=topology_implication("jordan-complement-disconnected",X,X,simple),
          upper=topology_implication("jordan-at-most-two-components",X,X,simple);
  Symbol boundary=unary(require_curve_image(topology_state),X),comp=require_plane_complement(topology_state),outside=unary(comp,boundary),plane=require_complex_set(topology_state);
  Theorem def=topology_opened(comp,boundary,boundary);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem subset=topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(plane)));
  Theorem result=topology_implication("two-path-components-from-bounds",outside,outside,count_both(logic_from_truth(g,subset),count_both(disconnected,upper)));
  result=topology_matched(result,law.y);count_end(&scopes);return result;
}
/* The original challenge: convert the checked path-component witness to
 * the two nonempty connected open pieces. No geometric definitions unfold. */
static Theorem jordan_curve(void) {
  require_topology_theorem(topology_state,jordan_challenge("jordan-two-path-components"));
  require_topology_theorem(topology_state,jordan_challenge("jordan-from-path-components"));
  CountScopes scopes;count_begin(&scopes);
  FolFold components;
  FolOperator op={require_two_plane_components(topology_state),0,2};
  fol_operators_begin(&components,1,&op);
  ThmBody law=count_law("jordan-curve");
  Theorem simple=logic_assume(law.x);
  Theorem witness=topology_implication("jordan-two-path-components",X,Y,simple);
  Theorem result=topology_implication("jordan-from-path-components",X,Y,count_both(simple,witness));
  result=topology_matched(result,law.y);
  fol_operators_end(&components,1);count_end(&scopes);
  return result;
}
TopologyDerivation topology_component_count_derivation(const char *name) {
  if(!strcmp(name,"two-path-components-from-bounds"))return two_path_components_from_bounds;
  if(!strcmp(name,"jordan-two-path-components"))return jordan_two_path_components;
  if(!strcmp(name,"jordan-curve"))return jordan_curve;
  return NULL;
}
