#include "lra-boolean.h"
#include "definitions/rationals.h"
#include "prover/logic/fol.h"
#include "prover/logic/meet.h"
#include "prover/core/library.h"
#include <stdlib.h>
#include <string.h>
static DefinitionState *state;
static Theorem *rounded;
static struct { Symbol s;Theorem proof; } *aliases;
static size_t alias_count;
static size_t capacity;
static Theorem round_transport(Theorem equality,Theorem proposition) {
  Theorem t=proof_trans(equality,proposition);
  return proof_trans(t,ite_rewrite(proof_symm(equality),proof_refl(boolean.True),proof_refl(boolean.False)));
}
static Theorem alias(Symbol s) {
  Theorem d=theory_node(s).definition;theory_require(d!=0,"LRA formula has a definition");
  Theorem t=proof_equation(d);if (get_thm(t)->f!=s) return t;
  ThmBody h=*get_thm(d);return proof_expand_once(h.f,h.x,h.y);
}
static Theorem selection(Symbol c,Symbol a,Symbol b) {
  Theorem t=ite_boolean_selection(c,a,b),p=proof_symm(lra_proposition(c));
  Theorem left=proof_congruence(boolean.And,p,proof_refl(a));
  Theorem right=proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,p),proof_refl(b));
  return proof_trans(t,proof_congruence(boolean.Or,left,right));
}
Theorem lra_proposition(Symbol s) {
  if (s<capacity && rounded[s]) return rounded[s];
  ScratchMark mark=theory_scratch_mark();Theorem t;
  if (logic_proposition_available(s)) t=logic_proposition(s);
  else {
    Theorem d=theory_node(s).definition;theory_require(d!=0,"LRA proposition must be defined");ThmBody h=*get_thm(d);
    if (h.f==boolean.Not || h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl || h.f==prover_iff()) {
      Theorem a=lra_proposition(h.x),b=h.x==h.y?a:lra_proposition(h.y);
      t=proof_trans(proof_congruence(h.f,a,b),proof_symm(ite_round_boolean(h.f,h.x,h.y)));
      if (get_thm(t)->out!=s) t=round_transport(proof_equation(d),t);
    } else if (h.f==conditional.RoundBool) {
      t=round_transport(ite_round_definition(h.x),proof_symm(ite_round_idempotent(h.x)));
    } else if (h.f==conditional.Ite) {
      Theorem pd=theory_node(h.y).definition;
      theory_require(pd && get_thm(pd)->f==boolean.Pair,"LRA ite branches");ThmBody pair=*get_thm(pd);
      Theorem equation=selection(h.x,pair.x,pair.y);
      t=round_transport(equation,lra_proposition(get_thm(equation)->f));
    } else {
      Theorem unfolded=alias(s);theory_require(get_thm(unfolded)->f!=s,"LRA roundedness unfolding makes progress");
      t=round_transport(unfolded,lra_proposition(get_thm(unfolded)->f));
    }
  }
  if (s>=capacity) {
    size_t old=capacity;theory_require(s<SIZE_MAX/2/sizeof(*rounded),"LRA rounding index size");capacity=2*((size_t)s+1);
    rounded=realloc(rounded,capacity*sizeof(*rounded));theory_require(rounded!=NULL,"LRA rounding index");memset(rounded+old,0,(capacity-old)*sizeof(*rounded));
  }
  rounded[s]=theory_retain(t);theory_scratch_reset(mark);return rounded[s];
}
static Theorem gate_equation(LraBoolean gate) {
  for (size_t i=0;i<alias_count;++i) if (aliases[i].s==gate.s) return aliases[i].proof;
  Symbol a=gate.a?lra_literal(gate.a):boolean.False,b=gate.b?lra_literal(gate.b):boolean.False;
  if (gate.kind==LRA_EQUIV) {
    Theorem first=lra_proposition(a),second=lra_proposition(b);
    Theorem t=proof_congruence(equality_axioms.Eq,first,second);
    t=proof_trans(t,eq_round_iff(a,b));
    t=proof_trans(t,ite_round_boolean(prover_iff(),a,b));
    t=proof_trans(t,proof_congruence(prover_iff(),proof_symm(first),proof_symm(second)));
    return t;
  }
  if (gate.kind==LRA_CONDITIONAL) return selection(a,b,lra_literal(gate.c));
  return proof_refl(gate.s);
}
static Theorem clause_body(const LraClause *cl,size_t lo,size_t hi,Symbol gate,Theorem replacement) {
  if (hi-lo==1) {
    int lit=cl->literals[lo];Symbol v=lra_boolean((size_t)abs(lit)-1).s;
    Theorem t=v==gate?replacement:proof_refl(v);
    return lit<0?proof_diagonal_congruence(boolean.Not,t):t;
  }
  size_t mid=lo+(hi-lo+1)/2;
  Theorem a=clause_body(cl,lo,mid,gate,replacement),b=clause_body(cl,mid,hi,gate,replacement);
  return proof_congruence(boolean.Or,a,b);
}
Theorem lra_prove_boolean_clause(size_t index) {
  ScratchMark mark=theory_scratch_mark();LraClause cl=lra_clause(index);Theorem result;
  if (!cl.global) {
    Symbol original=lra_assertions();Theorem d=proof_equation(theory_node(original).definition);
    Symbol canonical=get_thm(d)->f;
    Theorem implication=logic_extract(canonical,lra_literal(cl.literals[0]));
    implication=logic_change_guard(implication,proof_symm(d));
    Theorem target=proof_equation(theory_node(cl.s).definition);
    result=meet_rewrite(meet_from_implication(implication),proof_symm(target));
  } else {
    LraBoolean g=lra_boolean(cl.gate-1);
    Theorem replacement=gate_equation(g),expanded=clause_body(&cl,0,cl.n,g.s,replacement);
    Theorem props[3];size_t count=0;int args[]={g.a,g.b,g.c};
    for (size_t i=0;i<3;++i) {
      if (!args[i]) continue;
      Symbol v=lra_boolean((size_t)abs(args[i])-1).s;
      bool seen=false;for (size_t j=0;j<count;++j) if (get_thm(props[j])->out==v) seen=true;
      if (!seen) props[count++]=lra_proposition(v);
    }
    Theorem truth=ite_tautology(get_thm(expanded)->f,count,props);
    result=proof_trans(proof_equation(truth),proof_symm(expanded));
    if (get_thm(result)->f!=cl.s) result=proof_trans(result,proof_symm(proof_equation(theory_node(cl.s).definition)));
  }
  return theory_scratch_return(mark,result);
}
void lra_boolean_alias(Symbol s,Theorem proof) {
  theory_require(get_thm(proof)->out==s && get_thm(proof)->x==X && get_thm(proof)->y==Y,"LRA Boolean gate equation");
  aliases=realloc(aliases,(alias_count+1)*sizeof(*aliases));theory_require(aliases!=NULL,"LRA Boolean aliases");
  aliases[alias_count].s=s;aliases[alias_count++].proof=theory_retain(proof);
}
void lra_boolean_proofs_begin(DefinitionState *s) { theory_require(!state,"single LRA Boolean proof session");state=s; }
void lra_boolean_proofs_end(void) {
  for (size_t i=0;i<capacity;++i) if (rounded[i]) theory_release(rounded[i]);
  free(rounded);rounded=NULL;capacity=0;state=NULL;
  for (size_t i=0;i<alias_count;++i) theory_release(aliases[i].proof);
  free(aliases);aliases=NULL;alias_count=0;
}
