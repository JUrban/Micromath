#include "prover/topology/internal.h"
#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/edge-parity.h"

typedef struct {FolFold uniform[12],named[10];} SurgeryScopes;
static void surgery_scopes(SurgeryScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_polygon_parity(topology_state),require_path_joined(topology_state),require_at_most_two_path_components(topology_state),require_polygon_edge_set(topology_state),require_edge_parity(topology_state),require_finite(topology_state),sets.Disjoint};
  const int arity[]={2,1,1,2,2,1,1,2,1,2};
  FolOperator f[10];for(unsigned i=0;i<10;++i)f[i]=(FolOperator){ops[i],0,arity[i]};fol_operators_begin(s->named,10,f);
}
static void surgery_end(SurgeryScopes *s){fol_operators_end(s->named,10);topology_uniform_end(s->uniform);}
static ThmBody surgery_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
PROFILE_STATIC_PROOF(polygon_parity_components,(void),()) {
  const char *deps[]={"grid-polygon-at-most-two","polygon-opposite-parity-point","polygon-opposite-parity-separated","polygon-parity-path-joined"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  SurgeryScopes s;surgery_scopes(&s);ThmBody law=surgery_law("polygon-parity-components"),goal=topology_application(law.y,equality_axioms.Eq);
  Symbol g=law.x,grid=unary(boolean.P0,Y),pq=unary(boolean.P1,Y),p=unary(boolean.P0,pq),q=unary(boolean.P1,pq),parity=require_polygon_parity(topology_state),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),X));
  pq=term(boolean.Pair,p,q);
  Theorem given=logic_assume(g),polygon=logic_and_left(given),members=logic_and_right(given);
  Symbol h=term(boolean.And,g,goal.x);
  Theorem forward=topology_implication("polygon-parity-path-joined",term(boolean.Pair,X,grid),pq,bool_implications_conjoin(logic_weaken(h,polygon),logic_and_right(logic_assume(h))));
  forward=logic_curry(topology_matched(forward,goal.y));
  h=term(boolean.And,g,goal.y);Theorem same=logic_and_right(logic_assume(h));
  Theorem ex=topology_implication("polygon-opposite-parity-point",X,term(boolean.Pair,grid,p),logic_weaken(h,polygon));
  Symbol r=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex),rm=logic_and_left(witness),opposite=logic_and_right(witness);
  Theorem noRP=topology_implication("polygon-opposite-parity-separated",term(boolean.Pair,X,grid),term(boolean.Pair,r,p),bool_implications_conjoin(logic_weaken(h,polygon),opposite));
  Theorem npnq=fol_object_congruence(same,unary(boolean.Not,context.Bvar0));
  Theorem oppositeQ=topology_equal_chain(opposite,npnq);
  Theorem noRQ=topology_implication("polygon-opposite-parity-separated",term(boolean.Pair,X,grid),term(boolean.Pair,r,q),bool_implications_conjoin(logic_weaken(h,polygon),oppositeQ));
  Theorem bound=topology_implication("grid-polygon-at-most-two",X,grid,logic_weaken(h,polygon));
  bound=fol_rewrite(bound,topology_opened(require_at_most_two_path_components(topology_state),outside,outside));
  Theorem choices=fol_apply_bounded(fol_all_eliminate(bound,term(boolean.Pair,term(boolean.Pair,r,p),q)),bool_implications_conjoin(bool_implications_conjoin(rm,logic_weaken(h,logic_and_left(members))),logic_weaken(h,logic_and_right(members))),NULL);
  ThmBody cs=topology_application(get_thm(choices)->y,boolean.Or),tail=topology_application(cs.y,boolean.Or);
  Symbol l=term(boolean.And,h,cs.x),t=term(boolean.And,h,cs.y),m=term(boolean.And,t,tail.x),n=term(boolean.And,t,tail.y);
  Theorem a=logic_contradiction(logic_and_right(logic_assume(l)),logic_weaken(l,noRP),goal.x);
  Theorem b=logic_contradiction(logic_and_right(logic_assume(m)),logic_weaken(m,noRQ),goal.x);
  Theorem c=topology_matched(logic_and_right(logic_assume(n)),goal.x);
  Theorem backward=logic_curry(logic_or_cases(choices,a,logic_or_cases(logic_and_right(logic_assume(t)),b,c)));
  Theorem result=logic_equivalence(forward,backward);(void)parity;surgery_end(&s);return result;
}

/* Cancel the two other parities using kernel equations, with no case split. */
static Theorem cancel_parities(Theorem zero,Symbol a,Symbol b,Symbol c) {
  Symbol xor=require_xor(topology_state),tail=term(xor,b,c),g=get_thm(zero)->x;
  Theorem result=fol_object_congruence(zero,term(xor,context.Bvar0,ctx_lift(tail)));
  ThmBody eq=topology_application(get_thm(result)->y,equality_axioms.Eq);Symbol atoms[]={a,b,c};
  Theorem left=boolean_equation(eq.x,a,3,atoms),right=boolean_equation(eq.y,tail,3,atoms);
  return topology_equal_chain(topology_exact_under(g,proof_symm(left)),topology_equal_chain(result,topology_exact_under(g,right)));
}
PROFILE_STATIC_PROOF(three_cycle_joining,(void),()) {
  const char *deps[]={"polygon-parity-components","polygon-parity-path-joined","polygon-edge-parity","edge-parity-three-paths"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  SurgeryScopes s;surgery_scopes(&s);ThmBody law=surgery_law("three-cycle-joining");Symbol g=law.x,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),families=unary(boolean.P0,data),pq=unary(boolean.P1,data);
  Symbol w[]={boolean.P0,unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1)},e[]={unary(boolean.P0,families),unary(boolean.P0,unary(boolean.P1,families)),unary(boolean.P1,unary(boolean.P1,families))},point[]={unary(boolean.P0,pq),unary(boolean.P1,pq)};
  pq=term(boolean.Pair,point[0],point[1]);
  Symbol parity=require_polygon_parity(topology_state),ep=require_edge_parity(topology_state),pe=require_polygon_edge_set(topology_state),xor=require_xor(topology_state);
  Theorem given=logic_assume(g),polys=logic_and_left(given),rest=logic_and_right(given),fd=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem equations=logic_and_left(rest);rest=logic_and_right(rest);Theorem members=logic_and_left(rest),paths=logic_and_right(rest);
  Theorem polygon[]={logic_and_left(polys),logic_and_left(logic_and_right(polys)),logic_and_right(logic_and_right(polys))};
  Theorem shape[]={logic_and_left(equations),logic_and_left(logic_and_right(equations)),logic_and_right(logic_and_right(equations))},expressions[2];
  unsigned l[]={0,0,1},r[]={1,2,2};
  for(unsigned j=0;j<2;++j){
    Symbol env=term(boolean.Pair,grid,point[j]);
    Theorem cancel=topology_implication("edge-parity-three-paths",families,env,fd),conversion[3];
    for(unsigned i=0;i<3;++i){
      Theorem edge=topology_guarded_argument(ep,logic_eq_symmetry(shape[i]),env,false);
      Theorem poly=topology_implication("polygon-edge-parity",w[i],env,polygon[i]);
      conversion[i]=topology_equal_chain(topology_matched(edge,eq_value(term(ep,set_union2(e[l[i]],e[r[i]]),env),term(ep,unary(pe,w[i]),env))),poly);
    }
    Theorem convert=logic_eq_congruence(xor,conversion[0],logic_eq_congruence(xor,conversion[1],conversion[2]));
    cancel=topology_equal_chain(logic_eq_symmetry(convert),cancel);
    expressions[j]=cancel_parities(cancel,term(parity,w[0],point[j]),term(parity,w[1],point[j]),term(parity,w[2],point[j]));
  }
  Theorem same[2];for(unsigned i=0;i<2;++i)same[i]=topology_implication("polygon-parity-path-joined",term(boolean.Pair,w[i+1],grid),pq,bool_implications_conjoin(polygon[i+1],i?logic_and_right(paths):logic_and_left(paths)));
  Theorem result=topology_equal_chain(expressions[0],topology_equal_chain(logic_eq_congruence(xor,same[0],same[1]),logic_eq_symmetry(expressions[1])));
  Theorem classification=topology_implication("polygon-parity-components",w[0],term(boolean.Pair,grid,pq),bool_implications_conjoin(polygon[0],members));
  result=fol_eq_rewrite_bounded(result,logic_eq_symmetry(classification),NULL);surgery_end(&s);return result;
}
TopologyDerivation topology_cycle_surgery_derivation(const char *name) {
  if(!strcmp(name,"polygon-parity-components"))return polygon_parity_components;
  if(!strcmp(name,"three-cycle-joining"))return three_cycle_joining;
  return NULL;
}
