#include "embedding-assembly.h"
/* Use the same list tabulation and finite edge-family assembler as the
 * six-star and rectilinear realization constructions. */
Theorem topology_k33_assemble(const K33Assembly *a,Symbol *vertices,Symbol *family) {
  NumeralProver *np=numeral_prover_begin(topology_state);
  Theorem two=numeral_prove_natural(np,sets.Two);
  Theorem natural=topology_walk_set_apply("nat-successor",sets.Two,sets.Two,logic_from_truth(a->g,two));
  numeral_prover_end(np);
  Realization r={0};r.g=a->g;r.continuous=true;r.embedding.g=a->g;
  r.embedding.index[0]=boolean.False;r.embedding.index[1]=boolean.True;r.embedding.index[2]=sets.Two;
  em_indices(&r.embedding);
  Theorem lists[2],domains[2],values[6];Symbol list[2];
  for(unsigned side=0;side<2;++side)
    list[side]=em_vertex_list(&r,a->points+3*side,&lists[side],&domains[side],values+3*side,natural);
  r.vertices=term(boolean.Pair,list[0],list[1]);
  Theorem facts=ss_and(ss_and(lists[0],domains[0]),ss_and(lists[1],domains[1]));
  for(unsigned i=0;i<6;++i) {
    r.t.point[i]=term(require_graph_apply(topology_state),list[i/3],r.embedding.index[i%3]);
    facts=ss_and(facts,ss_point(a->typed[i],logic_eq_symmetry(values[i]),require_complex_set(topology_state)));
    for(unsigned j=0;j<i;++j) {
      Theorem eq=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(values[j]),logic_eq_symmetry(values[i]));
      Theorem ne=ss_rw(a->apart[j][i],fol_predicate_congruence(eq,unary(boolean.Not,eq_value(unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)))));
      facts=ss_and(facts,ne);
    }
  }
  Theorem vertexFacts=fol_rewrite_reverse(facts,topology_opened(require_k33_vertices(topology_state),r.vertices,r.vertices));
  for(unsigned e=0;e<9;++e) {
    r.t.index[e]=term(boolean.Pair,r.embedding.index[e/3],r.embedding.index[e%3]);
    r.walk[e]=a->curves[e];r.trace[e]=ss_image(r.walk[e]);
    Theorem start=topology_equal_chain(a->start[e],logic_eq_symmetry(values[e/3]));
    Theorem end=topology_equal_chain(a->end[e],logic_eq_symmetry(values[3+e%3]));
    r.shape[e]=ss_and(a->arc[e],ss_and(start,end));
    for(unsigned d=e+1;d<9;++d) {
      Theorem pair0=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(values[e/3]),logic_eq_symmetry(values[3+e%3]));
      Theorem pair1=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(values[d/3]),logic_eq_symmetry(values[3+d%3]));
      Theorem four=logic_eq_congruence(boolean.Pair,pair0,pair1);
      Symbol b=context.Bvar0,p=unary(boolean.P0,b),q=unary(boolean.P1,b);
      Theorem target=fol_object_congruence(four,set_intersect2(set_upair(unary(boolean.P0,p),unary(boolean.P1,p)),set_upair(unary(boolean.P0,q),unary(boolean.P1,q))));
      r.contacts[e][d]=ss_rw(a->contacts[e][d],topology_guarded_argument(sets.Subset,target,set_intersect2(ss_image(a->curves[e]),ss_image(a->curves[d])),true));
    }
  }
  Theorem fn=rl_graph(&r);rl_graph_contacts(&r);
  Theorem def=topology_opened(require_k33_embedding(topology_state),r.vertices,r.family);
  ThmBody top=topology_application(get_thm(def)->f,boolean.And),tail=topology_application(top.y,boolean.And),alls=topology_application(tail.y,boolean.And);
  Theorem shape=rl_all_shape(&r,alls.x),contacts=rl_all_contacts(&r,alls.y);
  *vertices=r.vertices;*family=r.family;
  return fol_rewrite_reverse(ss_and(vertexFacts,ss_and(fn,ss_and(shape,contacts))),def);
}
