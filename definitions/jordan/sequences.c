#include "internal.h"
#include "definitions/lists.h"

static Symbol finite_sequence_minimum(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),apply=require_graph_apply(s),le=require_real_le(s);
  const DefinitionExpr *domain=U(succ,R(X));
  return E(IMP(U(nat,R(X)),EA(IN(B,L(domain)),AI(IN(B,L(L(domain))),A(le,A(apply,L(L(R(Y))),L(B)),A(apply,L(L(R(Y))),B))))));
}
static Symbol finite_cycle_nonincreasing_constant(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),next=require_natural_successor(s),apply=require_graph_apply(s),le=require_real_le(s),to=require_to_real(s);
  const DefinitionExpr *n=V0,*f=V1,*start=A(apply,f,ZERO),*end=A(apply,f,n);
  const DefinitionExpr *steps=AI(IN(B,L(n)),A(le,A(apply,L(f),U(next,B)),A(apply,L(f),B)));
  return E(IMP(AND(AND(U(nat,n),steps),AND(A(le,start,end),IN(R(Y),U(succ,n)))),EQ(U(to,A(apply,f,R(Y))),U(to,start))));
}
static Symbol finite_sequence_antitone(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),next=require_natural_successor(s),apply=require_graph_apply(s),le=require_real_le(s);
  const DefinitionExpr *n=V0,*f=V1,*i=P0(R(Y)),*j=P1(R(Y));
  const DefinitionExpr *steps=AI(IN(B,L(n)),A(le,A(apply,L(f),U(next,B)),A(apply,L(f),B)));
  return E(IMP(AND(AND(U(nat,n),steps),AND(IN(j,U(succ,n)),IN(i,U(succ,j)))),A(le,A(apply,f,j),A(apply,f,i))));
}
static Symbol finite_real_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),next=require_natural_successor(s),apply=require_graph_apply(s),le=require_real_le(s),lt=require_real_less(s);
  const DefinitionExpr *n=R(o.p0),*f=R(o.p1),*value=A(apply,L(f),B),*following=A(apply,L(f),U(next,B));
  return E(IMP(AND(U(nat,n),AND(A(le,A(apply,f,ZERO),R(Y)),A(lt,R(Y),A(apply,f,n)))),EA(IN(B,L(n)),AND(A(le,value,L(R(Y))),A(lt,L(R(Y)),following)))));
}
static Symbol finite_predicate_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),next=require_natural_successor(s),apply=require_graph_apply(s),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *value=U(round,A(apply,L(R(Y)),B)),*following=U(round,A(apply,L(R(Y)),U(next,B)));
  return E(IMP(AND(U(nat,R(X)),AND(U(round,A(apply,R(Y),ZERO)),NOT(U(round,A(apply,R(Y),R(X)))))),EA(IN(B,L(R(X))),AND(value,NOT(following)))));
}
static Symbol finite_predicate_chain(DefinitionState *s) {
  return definition_require(s,&list_challenge("finite-predicate-chain")->recipe);
}
static Symbol finite_path_component_chain(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),next=require_natural_successor(s),apply=require_graph_apply(s),joined=require_path_joined(s),component=require_path_component(s);
  const DefinitionExpr *n=V0,*f=V1,*a=A(apply,L(f),B),*b=A(apply,L(f),U(next,B));
  const DefinitionExpr *steps=AI(IN(B,L(n)),A(joined,PAIR(a,b),L(R(Y))));
  return E(IMP(AND(U(nat,n),steps),EQ(A(component,A(apply,f,ZERO),R(Y)),A(component,A(apply,f,n),R(Y)))));
}
static Symbol finite_sequence_constant(DefinitionState *s) {
  return definition_require(s,&list_challenge("finite-sequence-constant")->recipe);
}

/* Named statements in the public catalogue. */
JORDAN_LAW("finite-path-component-chain","A finite chain of path-joined points has equal endpoint components",finite_path_component_chain);
JORDAN_LAW("finite-sequence-minimum","A nonempty finite sequence attains its minimum",finite_sequence_minimum);
JORDAN_LAW("finite-cycle-nonincreasing-constant","A finite nonincreasing sequence closing nonincreasingly is constant",finite_cycle_nonincreasing_constant);
JORDAN_LAW("finite-sequence-antitone","Nonincreasing steps give nonincreasing values at all ordered finite indices",finite_sequence_antitone);
JORDAN_LAW("finite-sequence-constant","Equal successive values imply equal endpoints of a finite sequence",finite_sequence_constant);
JORDAN_LAW("finite-predicate-chain","A predicate preserved by every finite sequence step holds at the endpoint",finite_predicate_chain);
JORDAN_LAW("finite-predicate-crossing","A finite predicate sequence changing from true to false has a true-to-false step",finite_predicate_crossing);
JORDAN_LAW("finite-real-crossing","A finite sequence straddling a real threshold has an adjacent crossing",finite_real_crossing);

static Symbol finite_sequence_constant_at(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),next=require_natural_successor(s),apply=require_graph_apply(s);
  const DefinitionExpr *steps=AI(IN(B,L(V0)),EQ(A(apply,L(V1),B),A(apply,L(V1),U(next,B))));
  return E(IMP(AND(AND(U(nat,V0),steps),IN(R(Y),U(succ,V0))),EQ(A(apply,V1,ZERO),A(apply,V1,R(Y)))));
}
JORDAN_LAW("finite-sequence-constant-at","Equal successive labels identify every index with the initial label",finite_sequence_constant_at);
