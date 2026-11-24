#include "internal.h"

DefinitionState *topology_state;

Theorem topology_chain(Theorem a,Theorem b) {
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

Theorem topology_opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();Theorem def=theory_node(f).definition;
  theory_require(def!=0,"topology definition");ThmBody d=*get_thm(def);
  Theorem a=proof_template_substitute(d.x,x,y),b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem applied=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(def,a,b,applied,result),"topology definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}

ThmBody topology_application(Symbol v,Symbol f) {
  if(v==f)return (ThmBody){v,f,X,theory_node(f).unary?X:Y};
  Theorem d=theory_node(v).definition;
  if(!d || get_thm(d)->f!=f)theory_diagnose_terms("topology application shape",f,v);
  theory_require(d && get_thm(d)->f==f,"topology application shape");return *get_thm(d);
}

Theorem topology_matched(Theorem t,Symbol v) {
  return fol_align_conclusion(t,v);
}

Theorem topology_exact_under(Symbol g,Theorem t) {
  return logic_from_truth(g,proof_equation(eq_introduce(t)));
}

Theorem topology_equal_chain(Theorem first,Theorem second) {
  ThmBody a=topology_application(get_thm(first)->y,equality_axioms.Eq),b=topology_application(get_thm(second)->y,equality_axioms.Eq);
  if(a.y!=b.x)first=logic_eq_transitive(first,topology_exact_under(get_thm(first)->x,fol_equal(a.y,b.x)));
  return logic_eq_transitive(first,second);
}

Theorem topology_guarded_argument(Symbol op,Theorem equality,Symbol fixed,bool second) {
  if(!theory_node(op).definition)return logic_eq_argument(op,equality,fixed,second);
  FolFold fold;fol_fold_begin(&fold,op);
  Theorem t=fol_object_congruence(equality,term(op,second?ctx_lift(fixed):context.Bvar0,second?context.Bvar0:ctx_lift(fixed)));
  fol_fold_end(&fold);return t;
}

Theorem topology_exact_truth(Theorem t) {
  t=proof_equation(t);ThmBody d=topology_application(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,d.x,d.y));
}

Theorem topology_truth(const char *name,Symbol a,Symbol b) {
  const DefinitionChallenge *c=jordan_challenge(name);Symbol f=definition_require(topology_state,&c->recipe);
  Theorem t=topology_chain(proof_equation(require_topology_theorem(topology_state,c)),topology_opened(f,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}

Theorem topology_implication(const char *name,Symbol a,Symbol b,Theorem premise) {
  Theorem law=topology_truth(name,a,b);ThmBody shape=topology_application(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(topology_matched(premise,shape.x),proof_as_application(law,boolean.Impl,shape.x,shape.y));
}

Theorem topology_cardinal_truth(const char *name,Symbol a,Symbol b) {
  const DefinitionChallenge *c=cardinal_challenge(name);Symbol f=definition_require(topology_state,&c->recipe);
  Theorem t=topology_chain(proof_equation(require_cardinal_theorem(topology_state,c)),topology_opened(f,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
