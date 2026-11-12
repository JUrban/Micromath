#include "regularity.h"
#include "prover/logic/fol.h"
#include "prover/core/recipes.h"
static Symbol and(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol not(Symbol a){return unary(boolean.Not,a);}
static Theorem false_implication(Symbol a) {
  return proof_trans(proof_expand(boolean.Impl,a,boolean.False),bool_or_false(not(a)));
}
static Theorem members(Symbol w,Symbol a,Symbol b,Symbol c) {
  return proof_trans(set_union2_membership(w,set_upair(a,b),set_singleton(c)),
    proof_congruence(boolean.Or,set_upair_membership(w,a,b),set_singleton_membership(w,c)));
}
static Theorem contains(Symbol guard,Symbol a,Symbol b,Symbol c,unsigned which) {
  Symbol v=which==0?a:which==1?b:c;
  Theorem t=logic_from_truth(guard,proof_equation(eq_reflexive(v)));
  if(which<2){t=logic_or_intro(t,eq_value(v,which==0?b:a),which==1);t=logic_or_intro(t,eq_value(v,c),false);}
  else t=logic_or_intro(t,term(boolean.Or,eq_value(v,a),eq_value(v,b)),true);
  return logic_rewrite_reverse(t,members(v,a,b,c));
}
static Theorem cycle(Symbol a,Symbol b,Symbol c) {
  Symbol guard=and(set_in(a,b),and(set_in(b,c),set_in(c,a)));
  Symbol set=set_union2(set_upair(a,b),set_singleton(c));
  Symbol empty=eq_value(set,boolean.False),local=and(guard,empty);
  Theorem equality=logic_eq_argument(sets.In,logic_extract(local,empty),a,true);
  Theorem impossible=logic_rewrite(logic_eq_rewrite(contains(local,a,b,c,0),equality),set_empty(a));
  Theorem nonempty=logic_rewrite(logic_curry(impossible),false_implication(empty));
  Symbol disjoint_body=not(quant_exists_and(set_in(context.Bvar0,ctx_lift(context.Bvar0)),set_in(context.Bvar0,ctx_lift(ctx_lift(set)))));
  Symbol exists=quant_exists_and(set_in(context.Bvar0,ctx_lift(set)),disjoint_body);
  Symbol formula=term(boolean.Impl,not(empty),exists);
  Theorem ax=proof_equation(set_regularity(set));ax=proof_trans(ax,fol_equal(get_thm(ax)->f,formula));
  Theorem witness=fol_exists_eliminate(logic_apply(logic_from_truth(guard,ax),nonempty));
  Symbol w=fol_witness(exists,true);
  Theorem cases=logic_rewrite(logic_and_left(witness),members(w,a,b,c));
  Theorem disjoint=logic_and_right(witness);
  ThmBody denial=*get_thm(theory_node(get_thm(disjoint)->y).definition);
  theory_require(denial.f==boolean.Not,"regularity disjointness");
  Symbol intersection=denial.x;
  Symbol ab=term(boolean.Or,eq_value(w,a),eq_value(w,b)),abguard=and(guard,ab);
  Theorem branches[3];Symbol values[]={a,b,c},predecessors[]={c,a,b};
  for(unsigned i=0;i<3;++i){
    Symbol g=and(i<2?abguard:guard,eq_value(w,values[i])),v=predecessors[i];
    Theorem edge=logic_extract(g,set_in(v,values[i]));
    Theorem same=logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(g,eq_value(w,values[i]))),v,true);
    edge=logic_eq_rewrite(edge,same);
    Theorem inside=contains(g,a,b,c,i==0?2:i-1);
    Theorem meets=fol_exists_intro(intersection,v,bool_implications_conjoin(edge,inside));
    branches[i]=logic_contradiction(meets,logic_weaken(g,disjoint),boolean.False);
  }
  Theorem left=logic_or_cases(logic_extract(abguard,ab),branches[0],branches[1]);
  Theorem contradiction=logic_or_cases(cases,left,branches[2]);
  return proof_trans(proof_equation(contradiction),false_implication(guard));
}
static Theorem derive(Symbol a,Symbol b,Symbol c){return cycle(a,b,c);}
Theorem set_no_three_cycle(Symbol a,Symbol b,Symbol c) {
  static const ProofRecipe r={.name="set membership excludes three-cycle.v1",.arity=3,.equation=true,.derive=derive};
  return proof_recipe_apply(&r,a,b,c);
}
