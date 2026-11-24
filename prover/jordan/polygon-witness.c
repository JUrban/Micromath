#include "prover/topology/internal.h"

/* Local geometry and cyclic incidence. Keep graph/coordinate constructors
   opaque during witness substitution: their cached laws do all unfolding. */
typedef struct {FolFold uniform[12],named[19],graph;} WitnessScopes;
static void witness_scopes(WitnessScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_natural(topology_state),require_successor(topology_state),require_natural_successor(topology_state),require_graph_apply(topology_state),require_grid_edge(topology_state),require_grid_neighbor(topology_state),require_next_coordinate(topology_state),require_polygon_edge(topology_state),require_grid_polygon(topology_state),require_vertex_simple_walk(topology_state),require_complex_real_part(topology_state),require_complex_imag_part(topology_state),require_complex_pair(topology_state),require_real(topology_state),require_to_real(topology_state),require_rectilinear_walk(topology_state),require_same_grid_edge(topology_state),require_to_nat(topology_state),sets.Bigunion};
  for(unsigned i=0;i<19;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(s->named+i,ops[i]);}
  fol_fold_binder_begin(&s->graph,require_function_graph(topology_state),2);
}
static void witness_end(WitnessScopes *s) {
  fol_fold_end(&s->graph);for(int i=18;i>=0;--i)fol_fold_end(s->named+i);topology_uniform_end(s->uniform);
}
static ThmBody witness_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Theorem witness_apply(Theorem implication,Theorem premise) {
  return logic_apply(implication,topology_matched(premise,topology_application(get_thm(implication)->y,boolean.Impl).x));
}
static Theorem witness_rewrite(Theorem fact,Theorem equation) {
  return logic_eq_rewrite(topology_matched(fact,topology_application(get_thm(equation)->y,equality_axioms.Eq).x),equation);
}
static Theorem witness_binary(Symbol op,Theorem left,Theorem right) {
  ThmBody a=topology_application(get_thm(left)->y,equality_axioms.Eq),b=topology_application(get_thm(right)->y,equality_axioms.Eq);
  Theorem first=topology_guarded_argument(op,left,b.x,false);
  return topology_equal_chain(first,topology_guarded_argument(op,right,a.y,true));
}
static Theorem witness_project(Symbol p,Theorem equality) {return fol_object_congruence(equality,unary(p,context.Bvar0));}
static Theorem grid_neighbor_le_next(void) {
  WitnessScopes scopes;witness_scopes(&scopes);
  ThmBody law=witness_statement("grid-neighbor-le-next");Symbol g=law.x,neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),a=boolean.P0,b=boolean.P1;
  Theorem given=logic_assume(g),parts=logic_rewrite(topology_matched(logic_and_left(given),term(neighbor,X,Y)),topology_opened(neighbor,X,Y));
  ThmBody cases=topology_application(get_thm(parts)->y,boolean.Or);
  Symbol left=term(boolean.And,g,cases.x),right=term(boolean.And,g,cases.y);
  Theorem first=topology_matched(logic_and_right(logic_assume(left)),law.y);
  Theorem backwards=logic_rewrite(topology_matched(logic_and_right(logic_assume(right)),term(next,term(boolean.Pair,b,a),Y)),topology_opened(next,term(boolean.Pair,b,a),Y));
  Theorem strict=logic_and_left(logic_and_right(logic_and_right(backwards)));
  strict=logic_rewrite(topology_matched(strict,term(require_real_less(topology_state),b,a)),topology_opened(require_real_less(topology_state),b,a));
  Theorem second=logic_contradiction(logic_weaken(right,logic_and_right(given)),strict,law.y);
  Theorem result=logic_or_cases(parts,first,second);witness_end(&scopes);return result;
}
static Theorem grid_edge_horizontal(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-distinct"));
  WitnessScopes scopes;witness_scopes(&scopes);ThmBody law=witness_statement("grid-edge-horizontal");Symbol g=law.x;
  Theorem given=logic_assume(g),parts=logic_rewrite(topology_matched(logic_and_left(given),term(require_grid_edge(topology_state),X,Y)),topology_opened(require_grid_edge(topology_state),X,Y));
  Theorem cases=logic_and_right(parts);ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);
  Symbol vertical=term(boolean.And,g,alternatives.x),horizontal=term(boolean.And,g,alternatives.y),a=unary(require_complex_imag_part(topology_state),boolean.P0),b=unary(require_complex_imag_part(topology_state),boolean.P1);
  Theorem adjacent=logic_and_right(logic_and_right(logic_and_right(logic_assume(vertical))));
  Theorem different=topology_implication("grid-neighbor-distinct",term(boolean.Pair,a,b),unary(boolean.P1,Y),adjacent);
  Theorem first=logic_contradiction(topology_matched(logic_weaken(vertical,logic_and_right(given)),eq_value(a,b)),different,law.y);
  Theorem second=topology_matched(logic_and_right(logic_and_right(logic_and_right(logic_assume(horizontal)))),law.y);
  Theorem result=logic_or_cases(cases,first,second);witness_end(&scopes);return result;
}
static Theorem grid_edge_distinct(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-distinct"));
  WitnessScopes scopes;witness_scopes(&scopes);ThmBody law=witness_statement("grid-edge-distinct");Symbol g=law.x,same=eq_value(boolean.P0,boolean.P1),h=term(boolean.And,g,same);
  Theorem parts=logic_rewrite(topology_matched(logic_weaken(h,logic_assume(g)),term(require_grid_edge(topology_state),X,Y)),topology_opened(require_grid_edge(topology_state),X,Y)),cases=logic_and_right(parts),branches[2];
  ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);Symbol ops[]={require_complex_imag_part(topology_state),require_complex_real_part(topology_state)},grids[]={unary(boolean.P1,Y),unary(boolean.P0,Y)},conditions[]={alternatives.x,alternatives.y};
  for(unsigned i=0;i<2;++i){Symbol local=term(boolean.And,h,conditions[i]),a=unary(ops[i],boolean.P0),b=unary(ops[i],boolean.P1);
    Theorem adjacent=logic_and_right(logic_and_right(logic_and_right(logic_assume(local))));
    Theorem different=topology_implication("grid-neighbor-distinct",term(boolean.Pair,a,b),grids[i],adjacent);
    Theorem equal=witness_project(ops[i],logic_extract(local,same));branches[i]=logic_contradiction(topology_matched(equal,eq_value(a,b)),different,boolean.False);
  }
  Theorem result=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1]));witness_end(&scopes);return result;
}
static Theorem grid_horizontal_fork(void) {
  const char *deps[]={"grid-edge-horizontal","grid-neighbor-symmetric","grid-neighbor-le-next","next-coordinate-unique","complex-coordinate-equality"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  WitnessScopes scopes;witness_scopes(&scopes);ThmBody law=witness_statement("grid-horizontal-fork");Symbol g=law.x,a=boolean.P0,b=unary(boolean.P0,boolean.P1),c=unary(boolean.P1,boolean.P1),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),grid=unary(boolean.P0,Y);
  Theorem given=logic_assume(g),edges=logic_and_left(given),rest=logic_and_right(given),height=logic_and_left(rest),lower=logic_and_right(rest);
  Theorem first=topology_implication("grid-edge-horizontal",term(boolean.Pair,a,b),Y,bool_implications_conjoin(logic_and_left(edges),logic_and_left(height)));
  Theorem symmetry=topology_exact_truth(topology_truth("grid-neighbor-symmetric",term(boolean.Pair,unary(re,a),unary(re,b)),grid));
  first=logic_rewrite(topology_matched(first,get_thm(symmetry)->out),symmetry);
  Theorem second=topology_implication("grid-edge-horizontal",term(boolean.Pair,b,c),Y,bool_implications_conjoin(logic_and_right(edges),logic_and_right(height)));
  first=topology_implication("grid-neighbor-le-next",term(boolean.Pair,unary(re,b),unary(re,a)),grid,bool_implications_conjoin(first,logic_and_left(lower)));
  second=topology_implication("grid-neighbor-le-next",term(boolean.Pair,unary(re,b),unary(re,c)),grid,bool_implications_conjoin(second,logic_and_right(lower)));
  Theorem equal=topology_implication("next-coordinate-unique",term(boolean.Pair,unary(re,b),term(boolean.Pair,unary(re,a),unary(re,c))),grid,bool_implications_conjoin(first,second));
  Theorem types[2];Symbol pairs[]={term(boolean.Pair,a,b),term(boolean.Pair,b,c)};
  for(unsigned i=0;i<2;++i){Theorem edge=i?logic_and_right(edges):logic_and_left(edges),parts=logic_rewrite(topology_matched(edge,term(require_grid_edge(topology_state),pairs[i],Y)),topology_opened(require_grid_edge(topology_state),pairs[i],Y));types[i]=i?logic_and_right(logic_and_left(parts)):logic_and_left(logic_and_left(parts));}
  Theorem imag=topology_equal_chain(topology_matched(logic_and_left(height),eq_value(unary(im,a),unary(im,b))),topology_matched(logic_and_right(height),eq_value(unary(im,b),unary(im,c))));
  Theorem result=topology_implication("complex-coordinate-equality",a,c,bool_implications_conjoin(bool_implications_conjoin(types[0],types[1]),bool_implications_conjoin(equal,imag)));
  witness_end(&scopes);return result;
}

/* Ordinary and closing edge formulas, normalized to the same vertex graph. */
static Theorem witness_step(Symbol k,Theorem nn,Theorem member) {
  Symbol n=topology_walk_count(X),edge=require_polygon_edge(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),g=get_thm(nn)->x;
  member=witness_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,nn)),k,true));
  Theorem result=topology_implication("polygon-edge-step",X,k,member);
  Symbol target=eq_value(term(edge,X,k),term(boolean.Pair,term(apply,X,k),term(apply,X,unary(next,k))));
  ThmBody sides=topology_application(get_thm(result)->y,equality_axioms.Eq);
  if(sides.x!=term(edge,X,k)) {
    Theorem def=topology_opened(edge,X,k);def=topology_chain(def,fol_equal(get_thm(def)->f,sides.x));
    result=topology_equal_chain(topology_exact_under(g,def),result);
  }
  return topology_matched(result,target);
}
static Theorem witness_close(Theorem nn) {
  Symbol n=topology_walk_count(X),edge=require_polygon_edge(topology_state),apply=require_graph_apply(topology_state),g=get_thm(nn)->x;
  Theorem result=topology_guarded_argument(edge,logic_eq_symmetry(topology_walk_fixed_natural(n,nn)),X,true);
  result=topology_equal_chain(result,logic_from_truth(g,topology_truth("polygon-edge-close",X,Y)));
  Theorem first=topology_polygon_last_value(nn),last=topology_opened(require_walk_start(topology_state),X,X);
  last=topology_chain(last,fol_equal(get_thm(last)->f,term(apply,X,boolean.False)));
  return topology_equal_chain(result,logic_eq_congruence(boolean.Pair,first,topology_exact_under(g,last)));
}
static Theorem polygon_edge_indices(void) {
  const char *deps[]={"polygon-edge-step","polygon-edge-close"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  WitnessScopes scopes;witness_scopes(&scopes);ThmBody law=witness_statement("polygon-edge-indices");Symbol g=law.x,n=topology_walk_count(X),next=require_natural_successor(topology_state),domain=unary(require_successor(topology_state),n);
  Theorem given=logic_assume(g),nn=topology_matched(logic_and_left(given),unary(require_natural(topology_state),n)),member=topology_matched(logic_and_right(given),set_in(Y,domain));
  Theorem cases=logic_rewrite(member,topology_exact_truth(topology_walk_set_truth("successor-membership",n,Y)));
  Symbol left=term(boolean.And,g,set_in(Y,n)),right=term(boolean.And,g,eq_value(Y,n));
  Theorem old=logic_and_right(logic_assume(left)),localnn=logic_weaken(left,nn),bound=topology_walk_next_member(n,Y,localnn,old);
  bound=witness_rewrite(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,localnn),unary(next,Y),true));
  Theorem first=fol_exists_intro(law.y,unary(next,Y),bool_implications_conjoin(bound,witness_step(Y,localnn,old)));
  Theorem equal=logic_and_right(logic_assume(right));localnn=logic_weaken(right,nn);
  Theorem closing=topology_equal_chain(topology_guarded_argument(require_polygon_edge(topology_state),equal,X,true),witness_close(localnn));
  Theorem value=topology_guarded_argument(require_graph_apply(topology_state),logic_eq_symmetry(equal),X,true);
  closing=topology_equal_chain(closing,topology_guarded_argument(boolean.Pair,value,term(require_graph_apply(topology_state),X,boolean.False),false));
  Theorem second=fol_exists_intro(law.y,boolean.False,bool_implications_conjoin(topology_natural_zero_successor(n,localnn),closing));
  Theorem result=logic_or_cases(cases,first,second);witness_end(&scopes);return result;
}
static Theorem polygon_incoming_edge(void) {
  const char *deps[]={"polygon-edge-step","polygon-edge-close"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setsDeps[]={"nat-predecessor","nat-member","ordinal-successor-comparison"};for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setsDeps[i]));
  WitnessScopes scopes;witness_scopes(&scopes);ThmBody law=witness_statement("polygon-incoming-edge");Symbol g=law.x,n=topology_walk_count(X),nat=require_natural(topology_state),succ=require_successor(topology_state),domain=unary(succ,n),same=eq_value(Y,boolean.False),different=unary(boolean.Not,same),left=term(boolean.And,g,same),right=term(boolean.And,g,different),apply=require_graph_apply(topology_state);
  Theorem given=logic_assume(g),nn=topology_matched(logic_and_left(given),unary(nat,n)),member=topology_matched(logic_and_right(given),set_in(Y,domain));
  Theorem closing=witness_close(logic_weaken(left,nn));
  Theorem change=topology_guarded_argument(apply,logic_eq_symmetry(logic_and_right(logic_assume(left))),X,true);
  closing=topology_equal_chain(closing,topology_guarded_argument(boolean.Pair,change,term(apply,X,n),true));
  Theorem first=fol_exists_intro(law.y,n,bool_implications_conjoin(topology_ordinal_self_successor_member(n,left),closing));
  Theorem localnn=logic_weaken(right,nn),naturalNext=logic_from_truth(right,topology_walk_natural_next(n));
  naturalNext=witness_rewrite(naturalNext,fol_predicate_congruence(topology_walk_next_as_successor(n,localnn),unary(nat,context.Bvar0)));
  Theorem nk=topology_walk_set_apply("nat-member",domain,Y,bool_implications_conjoin(naturalNext,logic_weaken(right,member)));
  Theorem predecessor=topology_walk_set_apply("nat-predecessor",Y,Y,bool_implications_conjoin(nk,logic_and_right(logic_assume(right))));
  Symbol p=set_bigunion(Y),sp=unary(succ,p);Theorem np=topology_matched(logic_and_left(predecessor),unary(nat,p)),equal=topology_matched(logic_and_right(predecessor),eq_value(sp,Y));
  Theorem ordp=logic_and_left(logic_rewrite(np,topology_opened(nat,p,p))),ordn=logic_and_left(logic_rewrite(localnn,topology_opened(nat,n,n)));
  Theorem bound=witness_rewrite(logic_weaken(right,member),topology_guarded_argument(sets.In,logic_eq_symmetry(equal),domain,false));
  bound=witness_rewrite(bound,topology_walk_set_apply("ordinal-successor-comparison",p,n,bool_implications_conjoin(ordp,ordn)));
  Theorem oldBound=logic_rewrite_reverse(logic_or_intro(bound,eq_value(p,n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",n,p)));
  Theorem step=witness_step(p,localnn,bound);
  Theorem next=topology_equal_chain(topology_walk_next_as_successor(p,np),equal);
  change=topology_guarded_argument(apply,next,X,true);
  step=topology_equal_chain(step,topology_guarded_argument(boolean.Pair,change,term(apply,X,p),true));
  Theorem second=fol_exists_intro(law.y,p,bool_implications_conjoin(oldBound,step));
  Theorem cases=logic_from_truth(g,boolean_tautology(term(boolean.Or,same,different),1,&same));
  Theorem result=logic_or_cases(cases,first,second);witness_end(&scopes);return result;
}

static Theorem witness_minimum_at(Symbol domain,Symbol body,Symbol k,Symbol j,Theorem km,Theorem jm,Theorem lower) {
  Theorem order=witness_apply(fol_all_eliminate(lower,j),jm);
  Theorem a=topology_finite_label_value(domain,body,k,km),b=topology_finite_label_value(domain,body,j,jm);
  return witness_rewrite(order,witness_binary(require_real_le(topology_state),a,b));
}
static Theorem witness_edge_at(Symbol index,Theorem nn,Theorem bound,Theorem polygon,Theorem value) {
  Symbol g=get_thm(nn)->x,n=topology_walk_count(X);
  bound=witness_rewrite(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,nn)),index,true));
  Theorem all=topology_implication("grid-polygon-indexed-edges",X,Y,polygon),edge=witness_apply(fol_all_eliminate(all,index),bound);
  Theorem transport=fol_predicate_congruence(value,term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(Y)));
  (void)g;return witness_rewrite(edge,transport);
}
PROFILE_STATIC_PROOF(grid_polygon_height_nonconstant, (void), ()) {
  const char *deps[]={"finite-sequence-minimum","polygon-incoming-edge","polygon-edge-indices","grid-polygon-indexed-edges","grid-horizontal-fork","polygon-edge-unoriented-injective","grid-edge-distinct"};
  for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  WitnessScopes scopes;witness_scopes(&scopes);ThmBody law=witness_statement("grid-polygon-height-nonconstant");
  Symbol constant=topology_application(law.y,boolean.Not).x,g=term(boolean.And,law.x,constant),n=topology_walk_count(X),f=X,succ=require_successor(topology_state),apply=require_graph_apply(topology_state),re=require_complex_real_part(topology_state),domain=unary(succ,n);
  Theorem given=logic_assume(g),polygon=logic_and_left(given),heights=logic_and_right(given),parts=logic_rewrite(topology_matched(polygon,term(require_grid_polygon(topology_state),X,Y)),topology_opened(require_grid_polygon(topology_state),X,Y));
  Theorem simple=logic_and_left(parts),nn=topology_matched(topology_polygon_natural(simple),unary(require_natural(topology_state),n)),longEnough=logic_and_right(logic_and_right(logic_and_right(parts)));
  Symbol body=unary(re,term(apply,ctx_lift(f),context.Bvar0)),labels=term(require_function_graph(topology_state),domain,body);
  Theorem minimum=topology_implication("finite-sequence-minimum",n,labels,nn);
  Symbol k=fol_witness(get_thm(minimum)->y,true);minimum=fol_exists_eliminate(minimum);
  Theorem km=topology_matched(logic_and_left(minimum),set_in(k,domain)),lower=logic_and_right(minimum);
  Theorem incoming=topology_implication("polygon-incoming-edge",X,k,bool_implications_conjoin(nn,km));
  Symbol j=fol_witness(get_thm(incoming)->y,true);incoming=fol_exists_eliminate(incoming);
  Theorem jm=topology_matched(logic_and_left(incoming),set_in(j,domain)),inEq=logic_and_right(incoming);
  Theorem outgoing=topology_implication("polygon-edge-indices",X,k,bool_implications_conjoin(nn,km));
  Symbol l=fol_witness(get_thm(outgoing)->y,true);outgoing=fol_exists_eliminate(outgoing);
  Theorem lm=topology_matched(logic_and_left(outgoing),set_in(l,domain)),outEq=logic_and_right(outgoing);
  Symbol a=term(apply,f,j),b=term(apply,f,k),c=term(apply,f,l);
  Theorem edges[2]={witness_edge_at(j,nn,jm,polygon,inEq),witness_edge_at(k,nn,km,polygon,outEq)};
  Theorem order[2]={witness_minimum_at(domain,body,k,j,km,jm,lower),witness_minimum_at(domain,body,k,l,km,lm,lower)};
  Theorem ha=witness_apply(fol_all_eliminate(heights,j),jm),hb=witness_apply(fol_all_eliminate(heights,k),km),hc=witness_apply(fol_all_eliminate(heights,l),lm);
  Theorem ab=topology_equal_chain(ha,logic_eq_symmetry(hb)),bc=topology_equal_chain(hb,logic_eq_symmetry(hc));
  Theorem equal=topology_implication("grid-horizontal-fork",term(boolean.Pair,a,term(boolean.Pair,b,c)),Y,bool_implications_conjoin(bool_implications_conjoin(edges[0],edges[1]),bool_implications_conjoin(bool_implications_conjoin(ab,bc),bool_implications_conjoin(order[0],order[1]))));
  Symbol same=require_same_grid_edge(topology_state),ep=term(boolean.Pair,a,b),eq=term(boolean.Pair,b,c);
  Theorem matching=bool_implications_conjoin(equal,logic_from_truth(g,proof_equation(eq_reflexive(b))));
  matching=logic_or_intro(matching,term(boolean.And,eq_value(a,b),eq_value(b,c)),true);
  Theorem sameDef=topology_opened(same,ep,eq);matching=logic_rewrite_reverse(topology_matched(matching,get_thm(sameDef)->f),sameDef);
  matching=witness_rewrite(matching,witness_binary(same,logic_eq_symmetry(inEq),logic_eq_symmetry(outEq)));
  Theorem unique=topology_implication("polygon-edge-unoriented-injective",X,term(boolean.Pair,j,k),bool_implications_conjoin(simple,bool_implications_conjoin(longEnough,bool_implications_conjoin(jm,km))));
  Theorem index=witness_apply(unique,matching),sameVertex=topology_guarded_argument(apply,index,f,true);
  Theorem distinct=topology_implication("grid-edge-distinct",ep,Y,edges[0]);
  Theorem contradiction=logic_contradiction(topology_matched(sameVertex,eq_value(a,b)),distinct,boolean.False);
  Theorem result=topology_negate_after_contradiction(contradiction);witness_end(&scopes);return result;
}

static Theorem witness_no_upward(Symbol k,Theorem bound,Theorem denied,Symbol exists) {
  Symbol g=get_thm(bound)->x,edge=term(require_polygon_edge(topology_state),X,k),im=require_complex_imag_part(topology_state),up=term(require_real_less(topology_state),unary(im,unary(boolean.P0,edge)),unary(im,unary(boolean.P1,edge))),h=term(boolean.And,g,up);
  Theorem ex=fol_exists_intro(exists,k,bool_implications_conjoin(logic_weaken(h,bound),logic_and_right(logic_assume(h))));
  return topology_negate_after_contradiction(logic_contradiction(ex,logic_weaken(h,denied),boolean.False));
}
static Theorem witness_edge_no_rise(Theorem negative,Theorem edge) {
  Symbol im=require_complex_imag_part(topology_state),lt=require_real_less(topology_state);
  Symbol body=unary(boolean.Not,term(lt,unary(im,unary(boolean.P0,context.Bvar0)),unary(im,unary(boolean.P1,context.Bvar0))));
  return witness_rewrite(negative,fol_predicate_congruence(edge,body));
}
static Theorem witness_not_less(Theorem negative,Symbol a,Symbol b) {
  Theorem form=proof_diagonal_congruence(boolean.Not,topology_opened(require_real_less(topology_state),a,b));
  form=topology_chain(form,proof_equation_symm(proof_instantiate(boolean.involution,term(require_real_le(topology_state),b,a),Y)));
  return logic_rewrite(topology_matched(negative,get_thm(form)->out),form);
}
static Theorem witness_real_fixed(Symbol a,Theorem real) {
  return witness_apply(logic_from_truth(get_thm(real)->x,real_truth(topology_state,"real-normalize",a,a)),real);
}
static Theorem witness_height_label(Symbol domain,Symbol body,Symbol k,Theorem member) {
  Symbol g=get_thm(member)->x,point=term(require_graph_apply(topology_state),X,k),height=unary(require_complex_imag_part(topology_state),point);
  Theorem value=witness_project(require_to_real(topology_state),topology_finite_label_value(domain,body,k,member));
  Theorem real=logic_from_truth(g,complex_truth(topology_state,"cpx-imag-valid",point,point));
  return topology_equal_chain(value,witness_real_fixed(height,real));
}
PROFILE_STATIC_PROOF(grid_polygon_upward_edge, (void), ()) {
  const char *deps[]={"grid-polygon-height-nonconstant","finite-cycle-nonincreasing-constant","polygon-edge-step","polygon-edge-close"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  WitnessScopes scopes;witness_scopes(&scopes);ThmBody law=witness_statement("grid-polygon-upward-edge");
  Symbol g=term(boolean.And,law.x,unary(boolean.Not,law.y)),n=topology_walk_count(X),f=X,succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),im=require_complex_imag_part(topology_state),le=require_real_le(topology_state),domain=unary(succ,n);
  Theorem given=logic_assume(g),polygon=logic_and_left(given),denied=logic_and_right(given),parts=logic_rewrite(topology_matched(polygon,term(require_grid_polygon(topology_state),X,Y)),topology_opened(require_grid_polygon(topology_state),X,Y));
  Theorem nn=topology_matched(topology_polygon_natural(logic_and_left(parts)),unary(require_natural(topology_state),n));
  Symbol body=unary(im,term(apply,ctx_lift(f),context.Bvar0)),labels=term(require_function_graph(topology_state),domain,body);
  Symbol all=quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),term(le,term(apply,ctx_lift(labels),unary(next,context.Bvar0)),term(apply,ctx_lift(labels),context.Bvar0))),k=fol_witness(all,false),h=term(boolean.And,g,set_in(k,n)),nk=unary(next,k);
  Theorem member=logic_and_right(logic_assume(h)),localnn=logic_weaken(h,nn),oldBound,nextBound;topology_finite_index_bounds(n,k,localnn,member,&oldBound,&nextBound);
  Theorem weak=witness_not_less(witness_edge_no_rise(witness_no_upward(k,oldBound,logic_weaken(h,denied),law.y),witness_step(k,localnn,member)),unary(im,term(apply,f,k)),unary(im,term(apply,f,nk)));
  Theorem left=topology_finite_label_value(domain,body,nk,nextBound),right=topology_finite_label_value(domain,body,k,oldBound);
  weak=witness_rewrite(weak,witness_binary(le,logic_eq_symmetry(left),logic_eq_symmetry(right)));
  Theorem steps=fol_all_intro(all,logic_curry(weak));
  Theorem zeroBound=topology_natural_zero_successor(n,nn),lastBound=topology_ordinal_self_successor_member(n,g);
  weak=witness_not_less(witness_edge_no_rise(witness_no_upward(n,lastBound,denied,law.y),witness_close(nn)),unary(im,term(apply,f,n)),unary(im,term(apply,f,boolean.False)));
  left=topology_finite_label_value(domain,body,boolean.False,zeroBound);right=topology_finite_label_value(domain,body,n,lastBound);
  Theorem closing=witness_rewrite(weak,witness_binary(le,logic_eq_symmetry(left),logic_eq_symmetry(right)));
  Theorem notConstant=topology_implication("grid-polygon-height-nonconstant",X,Y,polygon);Symbol constant=topology_application(get_thm(notConstant)->y,boolean.Not).x;
  k=fol_witness(constant,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(constant,false)))->f,boolean.Impl);h=term(boolean.And,g,at.x);
  member=topology_matched(logic_and_right(logic_assume(h)),set_in(k,domain));
  Theorem equal=topology_implication("finite-cycle-nonincreasing-constant",term(boolean.Pair,n,labels),k,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,nn),logic_weaken(h,steps)),bool_implications_conjoin(logic_weaken(h,closing),member)));
  left=witness_height_label(domain,body,k,member);right=witness_height_label(domain,body,boolean.False,logic_weaken(h,zeroBound));
  equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(left),equal),right);
  Theorem every=fol_all_intro(constant,logic_curry(topology_matched(equal,at.y)));
  Theorem result=topology_negate_after_contradiction(logic_contradiction(every,notConstant,boolean.False));
  result=logic_rewrite(result,proof_equation_symm(proof_instantiate(boolean.involution,law.y,Y)));witness_end(&scopes);return result;
}

static Theorem witness_complex_rebuild(Symbol point,Theorem member) {
  Symbol g=get_thm(member)->x;
  Theorem valid=logic_rewrite(topology_matched(member,set_in(point,require_complex_set(topology_state))),complex_equation(topology_state,"cpx-set-membership",point,point));
  Theorem fixed=witness_apply(logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",point,point)),valid);
  return topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",point,point)),fixed);
}
PROFILE_STATIC_PROOF(grid_polygon_vertical_witness, (void), ()) {
  const char *deps[]={"grid-polygon-upward-edge","polygon-edge-indices","grid-polygon-indexed-edges","grid-edge-aligned"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-rational-density"));
  WitnessScopes scopes;witness_scopes(&scopes);FolFold rational;fol_fold_begin(&rational,require_rational(topology_state));
  ThmBody law=witness_statement("grid-polygon-vertical-witness");Symbol g=law.x,im=require_complex_imag_part(topology_state),re=require_complex_real_part(topology_state),pair=require_complex_pair(topology_state),apply=require_graph_apply(topology_state),lt=require_real_less(topology_state),to=require_to_real(topology_state),n=topology_walk_count(X),f=X;
  Theorem polygon=logic_assume(g),parts=logic_rewrite(topology_matched(polygon,term(require_grid_polygon(topology_state),X,Y)),topology_opened(require_grid_polygon(topology_state),X,Y)),nn=topology_matched(topology_polygon_natural(logic_and_left(parts)),unary(require_natural(topology_state),n));
  Theorem upward=topology_implication("grid-polygon-upward-edge",X,Y,polygon);Symbol k=fol_witness(get_thm(upward)->y,true);upward=fol_exists_eliminate(upward);
  Theorem km=logic_and_left(upward),strict=logic_and_right(upward),indexed=topology_implication("polygon-edge-indices",X,k,bool_implications_conjoin(nn,km));
  Symbol j=fol_witness(get_thm(indexed)->y,true);indexed=fol_exists_eliminate(indexed);Theorem edgeEq=logic_and_right(indexed);
  Symbol a=term(apply,f,k),b=term(apply,f,j),l=unary(im,a),u=unary(im,b),c=unary(re,a),d=unary(re,b);
  strict=witness_rewrite(strict,fol_predicate_congruence(edgeEq,term(lt,unary(im,unary(boolean.P0,context.Bvar0)),unary(im,unary(boolean.P1,context.Bvar0)))));
  strict=topology_matched(strict,term(lt,l,u));
  Theorem edge=witness_edge_at(k,nn,km,polygon,edgeEq),edgeParts=logic_rewrite(topology_matched(edge,term(require_grid_edge(topology_state),term(boolean.Pair,a,b),Y)),topology_opened(require_grid_edge(topology_state),term(boolean.Pair,a,b),Y)),types=logic_and_left(edgeParts);
  Theorem aligned=topology_implication("grid-edge-aligned",term(boolean.Pair,a,b),Y,edge);
  aligned=logic_rewrite(topology_matched(aligned,term(require_axis_aligned(topology_state),a,b)),topology_opened(require_axis_aligned(topology_state),a,b));
  Symbol same=eq_value(c,d),heightSame=eq_value(l,u),left=term(boolean.And,g,same),right=term(boolean.And,g,heightSame);
  Theorem unequal=topology_strict_unequal(l,u,strict),sameX=logic_or_cases(topology_matched(aligned,term(boolean.Or,same,heightSame)),logic_and_right(logic_assume(left)),logic_contradiction(logic_and_right(logic_assume(right)),logic_weaken(right,unequal),same));
  Theorem rebuiltA=witness_complex_rebuild(a,logic_and_left(types)),rebuiltB=witness_complex_rebuild(b,logic_and_right(types));
  rebuiltB=topology_equal_chain(topology_guarded_argument(pair,sameX,u,false),rebuiltB);
  Theorem canonical=topology_equal_chain(edgeEq,logic_eq_congruence(boolean.Pair,logic_eq_symmetry(rebuiltA),logic_eq_symmetry(rebuiltB)));
  Theorem realL=logic_from_truth(g,complex_truth(topology_state,"cpx-imag-valid",a,a)),realU=logic_from_truth(g,complex_truth(topology_state,"cpx-imag-valid",b,b)),realC=logic_from_truth(g,complex_truth(topology_state,"cpx-real-valid",a,a));
  Theorem density=witness_apply(logic_from_truth(g,real_truth(topology_state,"real-rational-density",l,u)),strict);
  Symbol r=fol_witness(get_thm(density)->y,true),t=unary(to,r);Theorem between=logic_and_right(fol_exists_eliminate(density)),bounds[2];
  bounds[0]=logic_rewrite_reverse(logic_and_left(between),real_comparison_inputs_normalized(topology_state,lt,l,r));
  bounds[0]=witness_rewrite(bounds[0],topology_guarded_argument(lt,witness_real_fixed(l,realL),t,false));
  bounds[1]=logic_rewrite_reverse(logic_and_right(between),real_comparison_inputs_normalized(topology_state,lt,r,u));
  bounds[1]=witness_rewrite(bounds[1],topology_guarded_argument(lt,witness_real_fixed(u,realU),t,true));
  Theorem realT=logic_from_truth(g,real_truth(topology_state,"real-normalize-valid",r,r));
  km=witness_rewrite(km,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,nn)),k,true));
  Theorem allTypes=bool_implications_conjoin(bool_implications_conjoin(realL,realU),bool_implications_conjoin(realC,realT));
  Theorem facts=bool_implications_conjoin(km,bool_implications_conjoin(allTypes,bool_implications_conjoin(bool_implications_conjoin(bounds[0],bounds[1]),canonical)));
  Symbol data=term(boolean.Pair,k,term(boolean.Pair,term(boolean.Pair,l,u),term(boolean.Pair,c,t)));
  Theorem result=fol_exists_intro(law.y,data,facts);fol_fold_end(&rational);witness_end(&scopes);return result;
}
static Theorem grid_polygon_separation(bool disconnected) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-vertical-witness"));
  const char *local=disconnected?"polygon-vertical-complement-disconnected":"polygon-vertical-distinct-components";
  require_topology_theorem(topology_state,jordan_challenge(local));
  WitnessScopes scopes;witness_scopes(&scopes);
  Symbol g=term(require_grid_polygon(topology_state),X,Y);Theorem polygon=logic_assume(g),ex=topology_implication("grid-polygon-vertical-witness",X,Y,polygon);
  Symbol chosen=fol_witness(get_thm(ex)->y,true),k=unary(boolean.P0,chosen),data=unary(boolean.P1,chosen);
  Theorem facts=fol_exists_eliminate(ex);
  Theorem result=topology_implication(local,term(boolean.Pair,X,k),term(boolean.Pair,Y,data),bool_implications_conjoin(polygon,facts));
  witness_end(&scopes);return result;
}
static Theorem grid_polygon_distinct_components(void){return grid_polygon_separation(false);}
static Theorem grid_polygon_complement_disconnected(void){return grid_polygon_separation(true);}

PROFILE_STATIC_PROOF(grid_polygon_parity_witness,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-vertical-witness"));
  require_topology_theorem(topology_state,jordan_challenge("polygon-vertical-complement-parity"));
  WitnessScopes scopes;witness_scopes(&scopes);
  FolFold extra[3];Symbol ops[]={require_polygon_parity(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state)};
  for(unsigned j=0;j<3;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(extra+j,ops[j]);}
  Symbol g=term(require_grid_polygon(topology_state),X,Y);Theorem polygon=logic_assume(g),ex=topology_implication("grid-polygon-vertical-witness",X,Y,polygon);
  Symbol chosen=fol_witness(get_thm(ex)->y,true),k=unary(boolean.P0,chosen),data=unary(boolean.P1,chosen);
  Theorem facts=fol_exists_eliminate(ex);
  Theorem local=topology_implication("polygon-vertical-complement-parity",term(boolean.Pair,X,k),term(boolean.Pair,Y,data),bool_implications_conjoin(polygon,facts));
  Symbol ab=fol_witness(get_thm(local)->y,true),height=unary(boolean.P1,unary(boolean.P1,data)),pair=require_complex_pair(topology_state);
  Symbol a=term(pair,unary(boolean.P0,ab),height),b=term(pair,unary(boolean.P1,ab),height);
  Theorem payload=logic_and_right(logic_and_right(fol_exists_eliminate(local)));
  Theorem result=fol_exists_intro(witness_statement("grid-polygon-parity-witness").y,term(boolean.Pair,a,b),payload);
  for(int j=2;j>=0;--j)fol_fold_end(extra+j);
  witness_end(&scopes);return result;
}
TopologyDerivation topology_polygon_witness_derivation(const char *name) {
  if(!strcmp(name,"grid-polygon-parity-witness"))return grid_polygon_parity_witness;
  if(!strcmp(name,"grid-polygon-vertical-witness"))return grid_polygon_vertical_witness;
  if(!strcmp(name,"grid-polygon-distinct-components"))return grid_polygon_distinct_components;
  if(!strcmp(name,"grid-polygon-complement-disconnected"))return grid_polygon_complement_disconnected;
  if(!strcmp(name,"grid-polygon-upward-edge"))return grid_polygon_upward_edge;
  if(!strcmp(name,"grid-polygon-height-nonconstant"))return grid_polygon_height_nonconstant;
  if(!strcmp(name,"polygon-edge-indices"))return polygon_edge_indices;
  if(!strcmp(name,"polygon-incoming-edge"))return polygon_incoming_edge;
  if(!strcmp(name,"grid-neighbor-le-next"))return grid_neighbor_le_next;
  if(!strcmp(name,"grid-edge-horizontal"))return grid_edge_horizontal;
  if(!strcmp(name,"grid-edge-distinct"))return grid_edge_distinct;
  if(!strcmp(name,"grid-horizontal-fork"))return grid_horizontal_fork;
  return NULL;
}
