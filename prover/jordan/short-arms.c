#include "prover/topology/internal.h"
#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/crosscuts.h"

typedef struct { FolFold uniform[12],named[20]; } ShortScopes;
static void short_scopes(ShortScopes *s) {
  topology_uniform_scopes(s->uniform);
  FolOperator ops[]={
    {require_vertex_simple_walk(topology_state),0,1},
    {require_rectilinear_walk(topology_state),0,1},
    {require_walk_trace(topology_state),0,1},
    {require_walk_start(topology_state),0,1},
    {require_walk_end(topology_state),0,1},
    {require_walk_edges(topology_state),2,-1},
    {require_grid_edge(topology_state),0,-1},
    {require_axis_trace(topology_state),0,-1},
    {require_graph_apply(topology_state),0,-1},
    {require_natural(topology_state),0,1},
    {require_ordinal(topology_state),0,1},
    {require_natural_successor(topology_state),0,1},
    {require_successor(topology_state),0,1},
    {require_grid_polygon(topology_state),0,-1},
    {require_polygon_trace(topology_state),0,1},
    {require_polygon_edge_set(topology_state),0,1},
    {require_walk_edge_set(topology_state),0,1},{require_to_nat(topology_state),0,1},
    {require_slice_walk(topology_state),0,2},{require_walk_count(topology_state),0,1}};
  fol_operators_begin(s->named,20,ops);
}
static void short_end(ShortScopes *s) {
  fol_operators_end(s->named,20);topology_uniform_end(s->uniform);
}
static ThmBody short_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Theorem next_zero(Symbol g) {
  Theorem nz=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y));
  return topology_equal_chain(topology_walk_next_as_successor(boolean.False,nz),
      topology_exact_under(g,arithmetic_successor_zero(topology_state)));
}
PROFILE_STATIC_PROOF(one_step_walk_trace,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("prefix-trace-zero"));
  require_topology_theorem(topology_state,jordan_challenge("prefix-trace-successor"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-zero"));
  (void)arithmetic_successor_zero(topology_state);
  ShortScopes scopes;short_scopes(&scopes);ThmBody law=short_statement("one-step-walk-trace");Symbol g=law.x;
  Symbol trace=require_walk_trace(topology_state),graph=X,apply=require_graph_apply(topology_state),axis=require_axis_trace(topology_state),next=require_natural_successor(topology_state),z=boolean.False,one=boolean.True;
  Theorem nz=logic_from_truth(g,topology_walk_set_truth("nat-zero",X,Y));
  Theorem step=topology_implication("prefix-trace-successor",z,graph,nz),zero=logic_from_truth(g,topology_truth("prefix-trace-zero",graph,graph));
  Symbol last=term(axis,term(apply,graph,z),term(apply,graph,unary(next,z)));
  step=topology_equal_chain(step,topology_guarded_argument(sets.Union2,zero,last,false));
  Symbol variable=eq_value(unary(trace,topology_walk_prefix(context.Bvar0,ctx_lift(graph))),set_union2(set_singleton(term(apply,ctx_lift(graph),z)),term(axis,term(apply,ctx_lift(graph),z),term(apply,ctx_lift(graph),context.Bvar0))));
  step=fol_eq_rewrite_bounded(step,fol_predicate_congruence(next_zero(g),variable),NULL);

  Theorem d0=topology_opened(trace,X,X),d1=topology_prefix_trace_open(topology_walk_count(X),graph);
  ThmBody sum=topology_application(get_thm(d0)->f,sets.Union2);
  d0=topology_chain(d0,proof_congruence(sets.Union2,proof_diagonal_congruence(sets.Singleton,topology_opened(require_walk_start(topology_state),X,X)),proof_refl(sum.y)));
  Theorem repack=topology_chain(topology_chain(d0,fol_equal(get_thm(d0)->f,get_thm(d1)->f)),proof_symm(d1));
  Theorem count=fol_object_congruence(topology_matched(logic_assume(g),eq_value(topology_walk_count(X),one)),unary(trace,topology_walk_prefix(context.Bvar0,ctx_lift(graph))));
  Theorem result=topology_equal_chain(topology_exact_under(g,repack),topology_equal_chain(count,step));
  /* Match endpoints after recording their one-step values, not by opening the
   * graph. The input object itself need not be a pair. */
  Symbol start=require_walk_start(topology_state),end=require_walk_end(topology_state);
  Theorem oneNatural=topology_walk_set_apply("nat-successor",z,z,nz);
  oneNatural=fol_rewrite(oneNatural,proof_diagonal_congruence(require_natural(topology_state),arithmetic_successor_zero(topology_state)));
  Theorem normalizedCount=fol_object_congruence(topology_matched(logic_assume(g),eq_value(topology_walk_count(X),one)),unary(require_to_nat(topology_state),context.Bvar0));
  normalizedCount=topology_equal_chain(normalizedCount,topology_walk_fixed_natural(one,oneNatural));
  Theorem endpoint=topology_equal_chain(topology_exact_under(g,topology_opened(end,X,X)),topology_guarded_argument(apply,normalizedCount,graph,true));
  Symbol lastValue=unary(end,X);
  Theorem named=topology_guarded_argument(axis,logic_eq_symmetry(endpoint),term(apply,graph,z),true);
  result=topology_equal_chain(result,topology_guarded_argument(sets.Union2,named,set_singleton(term(apply,graph,z)),true));
  result=topology_equal_chain(result,fol_object_congruence(logic_eq_symmetry(topology_exact_under(g,topology_opened(start,X,X))),set_union2(set_singleton(context.Bvar0),term(axis,context.Bvar0,ctx_lift(lastValue)))));
  result=fol_align_conclusion_bounded(result,law.y,NULL);
  short_end(&scopes);return result;
}


/* Positive naturals are one or larger. Keep the ordinal comparison and its
 * Boolean elimination outside the geometric case split. */
static Theorem short_length_cases(Symbol n,Theorem natural,Theorem nonzero) {
  Symbol g=get_thm(natural)->x,nat=require_natural(topology_state);
  Theorem no=logic_and_left(fol_rewrite(natural,topology_opened(nat,n,n)));
  Theorem oz=logic_from_truth(g,topology_walk_set_truth("ordinal-empty",X,Y));
  Theorem oo=topology_walk_set_apply("ordinal-successor",boolean.False,boolean.False,oz);
  oo=fol_rewrite(oo,proof_diagonal_congruence(require_ordinal(topology_state),arithmetic_successor_zero(topology_state)));
  Theorem cmp=topology_walk_set_apply("ordinal-comparison",n,boolean.True,bool_implications_conjoin(no,oo));
  Theorem small=topology_chain(proof_congruence(sets.In,proof_refl(n),set_truth()),set_singleton_membership(n,boolean.False));
  Symbol zero=eq_value(n,boolean.False),one=eq_value(n,boolean.True),large=set_in(boolean.True,n);
  cmp=fol_rewrite(cmp,proof_congruence(boolean.Or,small,proof_refl(term(boolean.Or,one,large))));
  Symbol premise=term(boolean.And,term(boolean.Or,zero,term(boolean.Or,one,large)),unary(boolean.Not,zero)),atoms[]={zero,one,large};
  Theorem inputs=bool_implications_conjoin(cmp,nonzero);
  return logic_apply(logic_from_truth(g,boolean_tautology(term(boolean.Impl,premise,term(boolean.Or,one,large)),3,atoms)),topology_matched(inputs,premise));
}
static Theorem one_step_end(Symbol w,Theorem count,Theorem natural) {
  Symbol g=get_thm(count)->x,n=topology_walk_count(w),graph=(w),apply=require_graph_apply(topology_state);
  Theorem fixed=topology_equal_chain(topology_walk_fixed_natural(n,natural),count);
  return topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,fixed,graph,true));
}
static Theorem one_step_edge(Symbol w,Symbol grid,Theorem edges,Theorem count,Theorem natural,Theorem nonzero) {
  Symbol g=get_thm(edges)->x,n=topology_walk_count(w),graph=(w),apply=require_graph_apply(topology_state),edge=require_grid_edge(topology_state),we=require_walk_edges(topology_state),next=require_natural_successor(topology_state);
  Theorem ordinal=logic_and_left(fol_rewrite(natural,topology_opened(require_natural(topology_state),n,n)));
  Theorem zero=fol_eq_rewrite_bounded(nonzero,logic_eq_symmetry(topology_walk_set_apply("ordinal-zero-order",n,n,ordinal)),NULL);
  Symbol body=term(edge,context.Bvar0,ctx_lift(grid));
  Theorem all=fol_rewrite(edges,topology_opened(we,w,body));
  Theorem first=fol_apply_bounded(fol_all_eliminate(all,boolean.False),zero,NULL);
  Symbol a=term(apply,graph,boolean.False),b=term(apply,graph,unary(next,boolean.False));
  first=topology_matched(first,term(edge,term(boolean.Pair,a,b),grid));
  Theorem last=topology_equal_chain(topology_guarded_argument(apply,next_zero(g),graph,true),logic_eq_symmetry(one_step_end(w,count,natural)));
  Theorem start=logic_eq_symmetry(topology_exact_under(g,topology_opened(require_walk_start(topology_state),w,w)));
  Theorem pair=topology_equal_chain(topology_guarded_argument(boolean.Pair,start,b,false),topology_guarded_argument(boolean.Pair,last,unary(require_walk_start(topology_state),w),true));
  return fol_eq_rewrite_bounded(first,topology_guarded_argument(edge,pair,grid,false),NULL);
}
PROFILE_STATIC_PROOF(nonempty_grid_arms_length,(void),()) {
  const char *deps[]={"one-step-walk-trace","grid-edge-midpoint-interior","edge-interior-membership","grid-edge-aligned","axis-trace-symmetric"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"ordinal-empty","ordinal-successor","ordinal-comparison","ordinal-zero-order","nat-zero"};
  for(unsigned i=0;i<5;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  ShortScopes scopes;short_scopes(&scopes);ThmBody law=short_statement("nonempty-grid-arms-length");Symbol g=law.x;
  Symbol a=boolean.P0,b=boolean.P1,w[]={a,b},n[]={topology_walk_count(a),topology_walk_count(b)},trace=require_walk_trace(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),axis=require_axis_trace(topology_state);
  Theorem given=logic_assume(g),simple=logic_and_left(given),tail=logic_and_right(given),edges=logic_and_left(tail);tail=logic_and_right(tail);
  Theorem joins=logic_and_left(tail);tail=logic_and_right(tail);Theorem only=logic_and_left(tail),counts=logic_and_right(tail);
  Theorem si[]={logic_and_left(simple),logic_and_right(simple)},nz[]={logic_and_left(counts),logic_and_right(counts)},natural[2],cases[2];
  for(unsigned i=0;i<2;++i){Theorem valid=logic_and_left(fol_rewrite(si[i],topology_opened(require_vertex_simple_walk(topology_state),w[i],w[i])));natural[i]=logic_and_left(fol_rewrite(valid,topology_walk_structure(w[i])));nz[i]=topology_matched(nz[i],unary(boolean.Not,eq_value(n[i],boolean.False)));cases[i]=short_length_cases(n[i],natural[i],nz[i]);}
  Symbol short0=eq_value(n[0],boolean.True),short1=eq_value(n[1],boolean.True),both=term(boolean.And,short0,short1),h=term(boolean.And,g,both);
  Theorem assumed=logic_and_right(logic_assume(h)),ca=logic_and_left(assumed),cb=logic_and_right(assumed);
  Theorem edge=one_step_edge(a,Y,logic_weaken(h,logic_and_left(edges)),ca,logic_weaken(h,natural[0]),logic_weaken(h,nz[0]));
  Symbol u=unary(start,a),v=unary(end,a),record=term(boolean.Pair,u,v),point=unary(require_edge_midpoint(topology_state),record);
  Theorem midpoint=topology_implication("grid-edge-midpoint-interior",record,Y,edge);
  midpoint=fol_rewrite(midpoint,topology_exact_truth(topology_truth("edge-interior-membership",record,point)));
  Theorem inAxis=topology_matched(logic_and_left(midpoint),set_in(point,term(axis,u,v))),absent=topology_matched(logic_and_right(midpoint),unary(boolean.Not,set_in(point,set_upair(u,v))));
  Theorem alignment=topology_implication("grid-edge-aligned",record,Y,edge),symmetry=topology_implication("axis-trace-symmetric",u,v,alignment);
  Theorem bAxis=topology_equal_chain(topology_guarded_argument(axis,logic_eq_symmetry(logic_weaken(h,logic_and_left(joins))),unary(end,b),false),topology_guarded_argument(axis,logic_weaken(h,logic_and_right(joins)),v,true));
  bAxis=topology_equal_chain(bAxis,logic_eq_symmetry(symmetry));
  Theorem members[2];
  for(unsigned i=0;i<2;++i){Symbol segment=term(axis,unary(start,w[i]),unary(end,w[i]));Theorem hit=i?fol_eq_rewrite_bounded(inAxis,topology_guarded_argument(sets.In,logic_eq_symmetry(bAxis),point,true),NULL):inAxis;
    Theorem united=fol_rewrite_reverse(logic_or_intro(hit,set_in(point,set_singleton(unary(start,w[i]))),true),set_union2_membership(point,set_singleton(unary(start,w[i])),segment));
    Theorem eq=topology_implication("one-step-walk-trace",w[i],w[i],i?cb:ca);
    members[i]=fol_eq_rewrite_bounded(united,topology_guarded_argument(sets.In,logic_eq_symmetry(eq),point,true),NULL);
  }
  Theorem meet=fol_rewrite_reverse(bool_implications_conjoin(members[0],members[1]),set_intersection_membership(point,unary(trace,a),unary(trace,b)));
  Theorem onEnds=topology_subset_member(point,set_intersect2(unary(trace,a),unary(trace,b)),set_upair(u,v),logic_weaken(h,only),meet);
  Theorem notBoth=topology_negate_after_contradiction(logic_contradiction(onEnds,absent,boolean.False));
  Symbol large0=set_in(boolean.True,n[0]),large1=set_in(boolean.True,n[1]),atoms[]={short0,large0,short1,large1};
  Theorem inputs=bool_implications_conjoin(cases[0],bool_implications_conjoin(cases[1],notBoth));
  Symbol premise=term(boolean.And,term(boolean.Or,short0,large0),term(boolean.And,term(boolean.Or,short1,large1),unary(boolean.Not,both)));
  Theorem result=logic_apply(logic_from_truth(g,boolean_tautology(term(boolean.Impl,premise,term(boolean.Or,large0,large1)),4,atoms)),topology_matched(inputs,premise));
  short_end(&scopes);return result;
}

PROFILE_STATIC_PROOF(nonempty_grid_arms_polygon,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("nonempty-grid-arms-length"));
  require_topology_theorem(topology_state,jordan_challenge("two-arcs-grid-polygon-edges"));
  ShortScopes scopes;short_scopes(&scopes);ThmBody law=short_statement("nonempty-grid-arms-polygon");Symbol g=law.x;
  Theorem given=logic_assume(g),simples=logic_and_left(given),tail=logic_and_right(given),edges=logic_and_left(tail);tail=logic_and_right(tail);
  Theorem joins=logic_and_left(tail);tail=logic_and_right(tail);Theorem only=logic_and_left(tail),counts=logic_and_right(tail);
  Theorem cases=topology_implication("nonempty-grid-arms-length",X,Y,given),results[2];
  ThmBody choices=topology_application(get_thm(cases)->y,boolean.Or);
  Symbol a=boolean.P0,b=boolean.P1,trace=require_walk_trace(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),we=require_walk_edge_set(topology_state);
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,i?choices.y:choices.x),u=i?b:a,v=i?a:b;
    Theorem sj=logic_weaken(h,simples),ed=logic_weaken(h,edges),js=logic_weaken(h,joins),intersection=logic_weaken(h,only);
    if(i) {
      sj=bool_implications_conjoin(logic_and_right(sj),logic_and_left(sj));ed=bool_implications_conjoin(logic_and_right(ed),logic_and_left(ed));js=bool_implications_conjoin(logic_and_right(js),logic_and_left(js));
      Theorem meet=topology_exact_under(h,set_lattice_commutative(false,unary(trace,b),unary(trace,a)));
      intersection=fol_eq_rewrite_bounded(intersection,topology_guarded_argument(sets.Subset,logic_eq_symmetry(meet),set_upair(unary(start,a),unary(end,a)),false),NULL);
      Theorem ends=topology_equal_chain(fol_object_congruence(logic_eq_symmetry(logic_weaken(h,logic_and_left(joins))),set_upair(context.Bvar0,ctx_lift(unary(end,b)))),fol_object_congruence(logic_weaken(h,logic_and_right(joins)),set_upair(ctx_lift(unary(end,a)),context.Bvar0)));
      ends=topology_equal_chain(ends,topology_exact_under(h,set_upair_commutative(unary(end,a),unary(start,a))));
      intersection=fol_eq_rewrite_bounded(intersection,topology_guarded_argument(sets.Subset,logic_eq_symmetry(ends),set_intersect2(unary(trace,b),unary(trace,a)),true),NULL);
    }
    Theorem size=bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,i?logic_and_left(counts):logic_and_right(counts)));
    Theorem input=bool_implications_conjoin(sj,bool_implications_conjoin(ed,bool_implications_conjoin(js,bool_implications_conjoin(intersection,size))));
    Theorem ex=topology_implication("two-arcs-grid-polygon-edges",term(boolean.Pair,u,v),Y,input),at=fol_exists_eliminate(ex),facts=logic_and_right(logic_and_right(at));
    Theorem poly=logic_and_left(facts),eqs=logic_and_right(facts),te=logic_and_left(eqs),ee=logic_and_right(eqs);
    if(i) {
      te=topology_equal_chain(te,topology_exact_under(h,set_lattice_commutative(true,unary(trace,b),unary(trace,a))));
      ee=topology_equal_chain(ee,topology_exact_under(h,set_lattice_commutative(true,unary(we,b),unary(we,a))));
    }
    Symbol polygon=topology_application(get_thm(poly)->y,require_grid_polygon(topology_state)).x;
    results[i]=fol_exists_intro(law.y,polygon,bool_implications_conjoin(poly,bool_implications_conjoin(te,ee)));
  }
  Theorem result=logic_or_cases(cases,results[0],results[1]);short_end(&scopes);return result;
}

PROFILE_STATIC_PROOF(simple_grid_closing_polygon,(void),()) {
  const char *deps[]={"grid-edge-distinct","grid-edge-aligned","axis-trace-symmetric","walk-distinct-endpoints-nonzero"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sets0[]={"ordinal-empty","ordinal-successor","ordinal-comparison","ordinal-zero-order","nat-zero"};
  for(unsigned i=0;i<5;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sets0[i]));
  (void)arithmetic_successor_zero(topology_state);
  ShortScopes s;short_scopes(&s);ThmBody law=short_statement("simple-grid-closing-polygon");Symbol g=law.x,n=topology_walk_count(X),f=X,
    a=unary(require_walk_start(topology_state),X),b=unary(require_walk_end(topology_state),X),pair=term(boolean.Pair,b,a),axis=require_axis_trace(topology_state),e=term(axis,b,a),W=unary(require_walk_edge_set(topology_state),X);
  Theorem given=logic_assume(g),simple=logic_and_left(given),rest=logic_and_right(given),edges=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem closing=logic_and_left(rest),absent=logic_and_right(rest),valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X))),
    natural=fol_align_conclusion_bounded(logic_and_left(fol_rewrite(valid,topology_walk_structure(X))),unary(require_natural(topology_state),n),NULL),
    ba=topology_implication("grid-edge-distinct",pair,Y,closing),ab=fol_rewrite(ba,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(b,a))),
    nonzero=topology_implication("walk-distinct-endpoints-nonzero",X,X,ab),cases=short_length_cases(n,natural,nonzero);
  Symbol one=eq_value(n,boolean.True),large=set_in(boolean.True,n),h=term(boolean.And,g,one);
  Theorem count=logic_and_right(logic_assume(h)),nn=logic_weaken(h,natural),ordinal=logic_and_left(fol_rewrite(nn,topology_opened(require_natural(topology_state),n,n))),
    zero=fol_eq_rewrite_bounded(logic_weaken(h,nonzero),logic_eq_symmetry(topology_walk_set_apply("ordinal-zero-order",n,n,ordinal)),NULL);
  Symbol apply=require_graph_apply(topology_state),v0=term(apply,f,boolean.False),v1=term(apply,f,unary(require_natural_successor(topology_state),boolean.False)),segment=term(axis,v0,v1);
  Theorem def=topology_opened(require_walk_edge_set(topology_state),X,X);ThmBody im=topology_application(get_thm(def)->f,sets.Image);
  Theorem membership=topology_chain(proof_congruence(sets.In,proof_refl(segment),def),set_image_membership(segment,im.x,im.y)),
    bound=fol_eq_rewrite_bounded(zero,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,nn)),boolean.False,true),NULL),
    member=fol_rewrite_reverse(fol_exists_intro(get_thm(membership)->f,boolean.False,bool_implications_conjoin(bound,topology_exact_under(h,proof_refl(segment)))),membership),
    first=logic_eq_symmetry(topology_exact_under(h,topology_opened(require_walk_start(topology_state),X,X))),
    last=topology_equal_chain(topology_guarded_argument(apply,next_zero(h),f,true),logic_eq_symmetry(one_step_end(X,count,nn))),
    same=topology_equal_chain(topology_guarded_argument(axis,first,v1,false),topology_guarded_argument(axis,last,a,true)),
    reverse=topology_implication("axis-trace-symmetric",b,a,topology_implication("grid-edge-aligned",pair,Y,logic_weaken(h,closing)));
  same=topology_equal_chain(same,logic_eq_symmetry(reverse));
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,same,W,false),NULL);
  Theorem impossible=logic_contradiction(fol_align_conclusion_bounded(member,set_in(e,W),NULL),fol_align_conclusion_bounded(logic_weaken(h,absent),unary(boolean.Not,set_in(e,W)),NULL),large),
    enough=logic_or_cases(cases,impossible,logic_and_right(logic_assume(term(boolean.And,g,large)))),
    result=fol_rewrite_reverse(bool_implications_conjoin(simple,bool_implications_conjoin(edges,bool_implications_conjoin(closing,enough))),topology_opened(require_grid_polygon(topology_state),X,Y));
  short_end(&s);return result;
}

TopologyDerivation topology_short_arms_derivation(const char *name) {
  if(!strcmp(name,"simple-grid-closing-polygon"))return simple_grid_closing_polygon;
  if(!strcmp(name,"one-step-walk-trace"))return one_step_walk_trace;
  if(!strcmp(name,"nonempty-grid-arms-length"))return nonempty_grid_arms_length;
  if(!strcmp(name,"nonempty-grid-arms-polygon"))return nonempty_grid_arms_polygon;
  return NULL;
}
