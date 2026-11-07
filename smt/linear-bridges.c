#include "linear-bridges.h"
#include "lra-boolean.h"
#include "prover/logic/fol.h"
static Theorem chain(Theorem a,Theorem b) {
  if (get_thm(a)->f!=get_thm(b)->out) a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
typedef struct { bool found;Symbol condition,yes,no;Theorem equation; } Split;
static Split split(const LinearBridges *s,Symbol value) {
  Theorem definition=theory_node(value).definition;if (!definition) return (Split){0};ThmBody d=*get_thm(definition);
  if (d.f==conditional.Ite) {
    Theorem pair=theory_node(d.y).definition;theory_require(pair && get_thm(pair)->f==boolean.Pair,"source real ite pair");
    ThmBody p=*get_thm(pair);return (Split){true,d.x,p.x,p.y,proof_refl(value)};
  }
  Symbol add=s->add,mul=s->mul,div=s->div;
  if (d.f!=add && d.f!=mul && (!div || d.f!=div)) return (Split){0};
  Split child=split(s,d.x);bool second=false;if (!child.found) { child=split(s,d.y);second=true; }
  if (!child.found) return child;
  Symbol fixed=second?d.x:d.y,c=child.condition,a=child.yes,b=child.no;
  Theorem t=proof_congruence(d.f,second?proof_refl(fixed):child.equation,second?child.equation:proof_refl(fixed));
  t=chain(t,fol_ite_argument(d.f,c,a,b,fixed,second));
  return (Split){true,c,term(d.f,second?fixed:a,second?a:fixed),term(d.f,second?fixed:b,second?b:fixed),t};
}
/* Negation is a signed SAT literal, including when its only occurrence is
 * inside a numeric ite and no clause has indexed the negated symbol yet. */
static int condition_literal(Symbol s) {
  Theorem d=theory_node(s).definition;
  if (s!=boolean.True && d && get_thm(d)->f==boolean.Not && get_thm(d)->x==get_thm(d)->y)
    return -condition_literal(get_thm(d)->x);
  return lra_literal_for_symbol(s);
}
void linear_prepare_bridges(const LinearBridges *s) {
  Symbol le=s->le,less=s->less;
  for (size_t i=0;i<lra_boolean_count();++i) {
    LraBoolean atom=lra_boolean(i);if (atom.kind!=LRA_LEAF) continue;
    Theorem definition=theory_node(atom.s).definition;if (!definition) continue;ThmBody d=*get_thm(definition);
    if (d.f!=equality_axioms.Eq && d.f!=le && d.f!=less) continue;
    ScratchMark mark=theory_scratch_mark();Split branch=split(s,d.x);bool second=false;
    if (!branch.found) { branch=split(s,d.y);second=true; }
    if (branch.found) {
      Symbol fixed=second?d.x:d.y,c=branch.condition,a=branch.yes,b=branch.no;
      Theorem t=proof_congruence(d.f,second?proof_refl(fixed):branch.equation,second?branch.equation:proof_refl(fixed));
      t=chain(t,fol_ite_argument(d.f,c,a,b,fixed,second));
      Symbol yes=term(d.f,second?fixed:a,second?a:fixed),no=term(d.f,second?fixed:b,second?b:fixed);
      int lc=condition_literal(c),la=lra_boolean_add(yes,LRA_LEAF,0,0,0).lit,lb=lra_boolean_add(no,LRA_LEAF,0,0,0).lit;
      Theorem selected=ite_boolean_selection(c,yes,no),rounded=proof_symm(lra_proposition(c));
      Theorem left=proof_congruence(boolean.And,rounded,proof_refl(yes));
      Theorem right=proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,rounded),proof_refl(no));
      selected=chain(selected,proof_congruence(boolean.Or,left,right));t=chain(t,selected);
      lra_boolean_alias(atom.s,t);lra_boolean_define(i,LRA_CONDITIONAL,lc,la,lb);
    } else if (d.f==equality_axioms.Eq) {
      Theorem t=proof_congruence(equality_axioms.Eq,proof_symm(s->identity(s->data,d.x)),proof_symm(s->identity(s->data,d.y)));
      t=chain(t,s->eq_order(s->data,d.x,d.y));
      int a=lra_boolean_add(term(le,d.x,d.y),LRA_LEAF,0,0,0).lit,b=lra_boolean_add(term(le,d.y,d.x),LRA_LEAF,0,0,0).lit;
      Symbol formula=term(boolean.And,lra_literal(a),lra_literal(b));
      t=chain(t,fol_equal(get_thm(t)->f,formula));
      lra_boolean_alias(atom.s,t);lra_boolean_define(i,LRA_CONJ,a,b,0);
    }
    theory_scratch_reset(mark);
  }
  lra_clausify();
}
