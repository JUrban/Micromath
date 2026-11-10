#include "assumptions.h"
#include "lra-encoding.h"
#include "prover/logic/guarded.h"
#include "prover/logic/fol.h"
#include <stdlib.h>

static Symbol guard_tree(const void *premises,SmtPremiseLiteral literal,size_t lo,size_t hi) {
  if (hi-lo==1) return lra_literal(literal(premises,lo));
  size_t mid=lo+(hi-lo+1)/2;
  Symbol a=guard_tree(premises,literal,lo,mid),b=guard_tree(premises,literal,mid,hi);
  return term(boolean.And,a,b);
}

Symbol smt_conflict_guard(const void *premises,size_t count,SmtPremiseLiteral literal) {
  theory_require(count!=0,"nonempty conflict guard");
  return guard_tree(premises,literal,0,count);
}

static Theorem complement_tree(Symbol guard,const void *premises,SmtPremiseLiteral literal,
                               size_t lo,size_t hi) {
  if (hi-lo==1) {
    int lit=literal(premises,lo);
    if (lit>0) return proof_refl(unary(boolean.Not,guard));
    return proof_equation_symm(proof_instantiate(boolean.involution,lra_literal(-lit),Y));
  }
  /* Reuse the guard's children: rebuilding their conjunctions at every
   * internal node would revisit all leaves once per level. */
  ThmBody h=*get_thm(theory_node(guard).definition);
  size_t mid=lo+(hi-lo+1)/2;
  Theorem t=bool_not_and(h.x,h.y);
  Theorem a=complement_tree(h.x,premises,literal,lo,mid);
  Theorem b=complement_tree(h.y,premises,literal,mid,hi);
  Theorem combined=proof_congruence(boolean.Or,a,b);
  if (get_thm(t)->f!=get_thm(combined)->out)
    t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(combined)->out));
  return proof_trans(t,combined);
}

Theorem smt_conflict_complement(Symbol guard,const void *premises,size_t count,
                                SmtPremiseLiteral literal) {
  theory_require(count!=0,"nonempty conflict guard");
  return complement_tree(guard,premises,literal,0,count);
}

/* Visit each selected tree edge once, sharing the parent's containment
 * between children. Retain leaves until the caller converts the premises. */
static void assumption_children(const LogicConjunctionSplit *rules,
                                Symbol node,Theorem containment,
                                size_t lo,size_t hi,const size_t *prefix,
                                Theorem *out) {
  ScratchMark mark=theory_scratch_mark();
  size_t mid=lo+(hi-lo+1)/2;
  unsigned selected=(prefix[mid]!=prefix[lo]?1:0)|(prefix[hi]!=prefix[mid]?2:0);
  unsigned implications=(mid-lo==1?1:0)|(hi-mid==1?2:0);
  Theorem children[2];
  ThmBody h=*get_thm(theory_node(node).definition);
  logic_conjunction_split(rules,containment,selected,implications&selected,children);
  if (selected&1) {
    if (mid-lo==1) out[lo]=theory_retain(children[0]);
    else assumption_children(rules,h.x,children[0],lo,mid,prefix,out);
  }
  if (selected&2) {
    if (hi-mid==1) out[mid]=theory_retain(children[1]);
    else assumption_children(rules,h.y,children[1],mid,hi,prefix,out);
  }
  theory_scratch_reset(mark);
}

Theorem *smt_conflict_assumptions(Symbol guard,size_t count,const size_t *prefix) {
  Theorem *out=calloc(count,sizeof(*out));
  theory_require(out!=NULL && count,"conflict assumptions");
  if (prefix[count]==0) return out;
  ScratchMark mark=theory_scratch_mark();
  if (count==1) out[0]=theory_retain(logic_assume(guard));
  else if (count==2) {
    ThmBody h=*get_thm(theory_node(guard).definition);
    for (unsigned side=0;side<2;++side)
      if (prefix[side+1]!=prefix[side])
        out[side]=theory_retain(bool_and_projection(h.x,h.y,side!=0));
  } else {
    LogicConjunctionSplit rules=logic_prepare_conjunction_split(guard);
    Theorem root=proof_as_application(proof_symm(bool_and_idempotent(guard)),
                                     boolean.And,guard,guard);
    assumption_children(&rules,guard,root,0,count,prefix,out);
  }
  theory_scratch_reset(mark);
  return out;
}

void smt_conflict_assumptions_end(Theorem *assumptions,size_t count) {
  for (size_t i=0;i<count;++i)
    if (assumptions[i]) theory_release(assumptions[i]);
  free(assumptions);
}
