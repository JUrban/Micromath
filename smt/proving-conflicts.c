#include "proving-conflicts.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/ctx.h"
#include "prover/logic/meet.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include <stdlib.h>
#include <string.h>
static Primo input;
static const Symbol *decls,*values;
static Symbol *guards,*named_goals;
/* In meet mode, non-selection records contain C=And(C,eq(a,b)); only
 * the meet helpers consume them. Conditional_* expects implication form. */
static bool meet_mode;
static uint64_t costs[8];
enum { ASSUMPTIONS, SYMMETRY, TRANSITIVITY, PAIRS, FUNCTIONS, FUNCTION_PREP, CLOSURE, JOIN };
static Symbol literal(PrimoLiteral l) {
  if(l.kind<PRIMO_EQ) return l.kind==PRIMO_TRUE ? boolean.True : boolean.False;
  theory_require(l.kind<=PRIMO_NEQ,"object equality conflict literal");
  Symbol e=eq_value(values[l.a],values[l.b]); return l.kind==PRIMO_NEQ ? unary(boolean.Not,e) : e;
}
static Symbol tree(Symbol op,const Symbol *items,size_t n,Symbol empty) {
  if(!n) return empty;
  if(n==1) return items[0];
  size_t left=(n+1)/2;
  Symbol a=tree(op,items,left,empty),b=tree(op,items+left,n-left,empty);
  return term(op,a,b);
}
void smt_conflicts_begin(const Primo *p,const Symbol *declarations,const Symbol *terms,bool meet) {
  input=*p; decls=declarations; values=terms; meet_mode=meet;
  memset(costs,0,sizeof(costs));
  guards=primo_alloc(p->conflict_count,sizeof(*guards));
  named_goals=primo_alloc(p->conflict_count,sizeof(*named_goals));
}
Symbol smt_conflict_clause(size_t index) {
  theory_require(index<input.conflict_count,"conflict index");
  if(named_goals[index]) return named_goals[index];
  PrimoClause c=input.conflicts[index]; Symbol *items=primo_alloc(c.count,sizeof(*items));
  for(size_t i=0;i<c.count;++i) items[i]=literal(c.literals[i]);
  guards[index]=tree(boolean.And,items,c.count,boolean.True);
  for(size_t i=0;i<c.count;++i) { PrimoLiteral l=c.literals[i]; l.kind^=1; items[i]=literal(l); }
  Symbol f=X,a=c.count ? items[0] : boolean.False,b=a;
  if(c.count>1) {
    size_t left=(c.count+1)/2; f=boolean.Or;
    a=tree(f,items,left,boolean.False); b=tree(f,items+left,c.count-left,boolean.False);
  }
  Theorem d=theory_reserve(1); Symbol clause=new_node_def(f,a,b,d);
  theory_require(clause!=0,"conflict clause definition"); theory_import_node(clause,NULL,d);
  free(items); return named_goals[index]=clause;
}
/* Negate the balanced assumption tree into the equally balanced clause.
 * Carry clause=Not(guard,guard) application proofs between levels, eliminating
 * double negations at the leaves. Fold to an equality only for the final
 * clause. These facts are independent of CNF assumptions. */
static Theorem complement_tree(Symbol node,const PrimoLiteral *lits,size_t count) {
  ScratchMark mark=theory_scratch_mark(); Theorem t;
  if(count<2) {
    if(!count || lits[0].kind<PRIMO_EQ) t=proof_as_application(proof_symm(bool_evaluate(unary(boolean.Not,node))),boolean.Not,node,node);
    else if(lits[0].kind==PRIMO_EQ) t=proof_app(boolean.Not,node,node);
    else t=proof_instantiate(boolean.involution,eq_value(values[lits[0].a],values[lits[0].b]),Y);
  } else {
    ThmBody h=*get_thm(theory_node(node).definition); size_t left=(count+1)/2;
    Theorem a=complement_tree(h.x,lits,left),b=complement_tree(h.y,lits+left,count-left);
    t=bool_complement_conjunction(theory_node(node).definition,a,b);
  }
  return theory_scratch_return(mark,t);
}
const uint64_t *smt_conflict_costs(void) { return costs; }
void smt_conflicts_end(void) { free(guards); free(named_goals); guards=named_goals=NULL; }
static ConditionalEquation identity(Symbol guard,Symbol value) {
  return (ConditionalEquation){.condition=guard,.left=value,.right=value,.gate=guard,.selection=conditional_equations_are_ite()};
}
/* Equality mode can keep the guard as C=And(C,eq(a,b)). Convert universal
 * equality laws once during recipe preparation, never at each proof edge. */
/* Keep the guard in each shared lemma. During instantiation the supplied
 * premises reduce (C & eq(a,b)) straight to C, including inside a second meet. */
static Theorem guard_law(Symbol guard,Theorem law) {
  return meet_chain(meet_projection(guard,get_thm(law)->x,true),law);
}
static Theorem guard_binary_law(Symbol guard,Symbol first,Symbol second,Theorem law) {
  Symbol head=term(boolean.And,guard,first);
  Theorem left=meet_chain(meet_projection(head,second,false),meet_projection(guard,first,true));
  Theorem right=meet_projection(head,second,true);
  return meet_chain(meet_conjoin(left,right),law);
}
static Theorem meet_eq_symmetry(Symbol guard,Symbol a,Symbol b) {
  return guard_law(guard,meet_from_implication(eq_symmetry(a,b)));
}
static Theorem meet_eq_transitivity(Symbol guard,Symbol ab,Symbol c) {
  Symbol a=unary(boolean.P0,ab),b=unary(boolean.P1,ab);
  return guard_binary_law(guard,eq_value(a,b),eq_value(b,c),meet_from_implication(eq_transitivity(a,b,c)));
}
static Theorem meet_eq_binary(Symbol op,Symbol guard,Symbol first,Symbol second) {
  Symbol a=unary(boolean.P0,first),b=unary(boolean.P1,first);
  Symbol c=unary(boolean.P0,second),d=unary(boolean.P1,second);
  return guard_binary_law(guard,eq_value(a,b),eq_value(c,d),
    meet_from_implication(eq_binary_congruence(op,a,b,c,d)));
}
static Theorem meet_eq_left(Symbol op,Symbol guard,Symbol branches,Symbol fixed) {
  Symbol a=unary(boolean.P0,branches),b=unary(boolean.P1,branches);
  return guard_law(guard,meet_from_implication(eq_pointwise_congruence(op,a,b,fixed)));
}
static Theorem meet_eq_right(Symbol op,Symbol guard,Symbol branches,Symbol fixed) {
  Symbol a=unary(boolean.P0,branches),b=unary(boolean.P1,branches);
  return guard_law(guard,meet_from_implication(eq_right_congruence(op,a,b,fixed)));
}
static ConditionalEquation meet_result(ScratchMark mark,ConditionalEquation a,Symbol left,Symbol right,Theorem t) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==a.condition && h.f==boolean.And && h.x==a.condition && h.y==eq_value(left,right),
    "conditional order equation mismatch");
  a.left=left; a.right=right; a.proof=theory_scratch_return(mark,t); return a;
}
static ConditionalEquation meet_symmetry(ConditionalEquation a) {
  ScratchMark mark=theory_scratch_mark();
  static const ProofRecipe recipe={.name="meet equality symmetry",.arity=3,.derive=meet_eq_symmetry};
  Symbol args[]={a.condition,a.left,a.right};
  return meet_result(mark,a,a.right,a.left,proof_recipe_apply_facts(&recipe,args,1,&a.proof));
}
static ConditionalEquation meet_transitive(ConditionalEquation a,ConditionalEquation b) {
  ScratchMark mark=theory_scratch_mark();
  theory_require(a.condition==b.condition && a.right==b.left,"conditional order chain mismatch");
  static const ProofRecipe recipe={.name="meet equality transitivity",.arity=3,.derive=meet_eq_transitivity};
  Symbol args[]={a.condition,term(boolean.Pair,a.left,a.right),b.right};
  Theorem facts[]={a.proof,b.proof};
  return meet_result(mark,a,a.left,b.right,proof_recipe_apply_facts(&recipe,args,2,facts));
}
static ConditionalEquation meet_argument(Symbol op,ConditionalEquation a,Symbol fixed,bool second) {
  ScratchMark mark=theory_scratch_mark();
  const ProofRecipe recipe={.name=second ? "meet right congruence" : "meet left congruence",.arity=3,
    .derive_for=second ? meet_eq_right : meet_eq_left,.parameter=op};
  Symbol args[]={a.condition,term(boolean.Pair,a.left,a.right),fixed};
  Theorem law=proof_recipe_apply_facts(&recipe,args,1,&a.proof);
  return meet_result(mark,a,second ? term(op,fixed,a.left) : term(op,a.left,fixed),
    second ? term(op,fixed,a.right) : term(op,a.right,fixed),law);
}
static ConditionalEquation meet_congruence(Symbol op,ConditionalEquation a,ConditionalEquation b) {
  ScratchMark mark=theory_scratch_mark(); theory_require(a.condition==b.condition,"conditional order guards differ");
  const ProofRecipe recipe={.name="meet binary congruence",.arity=3,.derive_for=meet_eq_binary,.parameter=op};
  Symbol args[]={a.condition,term(boolean.Pair,a.left,a.right),term(boolean.Pair,b.left,b.right)};
  Theorem facts[]={a.proof,b.proof};
  Theorem law=proof_recipe_apply_facts(&recipe,args,2,facts);
  return meet_result(mark,a,term(op,a.left,b.left),term(op,a.right,b.right),law);
}
static ConditionalEquation tuple_proof(const ConditionalEquation *items,size_t n) {
  if(n==1) return items[0];
  size_t left=(n+1)/2;
  ConditionalEquation a=tuple_proof(items,left),b=tuple_proof(items+left,n-left),out;
  uint64_t start=record_proof_input_steps();
  if(!a.proof && !b.proof) out=identity(a.condition,term(boolean.Pair,a.left,b.left));
  else if(!a.proof) out=meet_mode && !b.selection ? meet_argument(boolean.Pair,b,a.left,true) : conditional_argument(boolean.Pair,b,a.left,true);
  else if(!b.proof) out=meet_mode && !a.selection ? meet_argument(boolean.Pair,a,b.left,false) : conditional_argument(boolean.Pair,a,b.left,false);
  else out=meet_mode && !a.selection ? meet_congruence(boolean.Pair,a,b) : conditional_congruence(boolean.Pair,a,b);
  costs[PAIRS]+=record_proof_input_steps()-start; return out;
}
/* Prepare one congruence theorem per named function, with its body data
 * still universally variable. Expanding f belongs only to this preparation;
 * derive_for tells the recipe instantiator to keep f itself as a constructor. */
static Symbol expanded_body(Theorem expansion, Symbol argument) {
  Symbol value=get_thm(expansion)->f;
  ThmBody h=value==context.Let ? (ThmBody){value,context.Let,X,Y}
                             : *get_thm(theory_node(value).definition);
  theory_require(h.f==context.Let && h.x==argument,"SMT function expands to let");
  return h.y;
}
static Theorem function_eq_derive(Symbol f,Symbol a,Symbol b,Symbol data) {
  uint64_t start=record_proof_input_steps(); ScratchMark mark=theory_scratch_mark();
  Theorem left=proof_expand(f,a,data),right=proof_expand(f,b,data);
  Symbol body=expanded_body(left,a);
  theory_require(expanded_body(right,b)==body,"function body independent of value");
  Theorem t=eq_let_substitution(a,b,body);
  t=logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_symm(left),proof_symm(right)));
  costs[FUNCTION_PREP]+=record_proof_input_steps()-start;
  return theory_scratch_return(mark,t);
}
static Theorem function_meet_derive(Symbol f,Symbol guard,Symbol branches,Symbol data) {
  Symbol a=unary(boolean.P0,branches),b=unary(boolean.P1,branches);
  Theorem t=function_eq_derive(f,a,b,data);
  uint64_t start=record_proof_input_steps();
  t=meet_chain(meet_projection(guard,eq_value(a,b),true),meet_from_implication(t));
  costs[FUNCTION_PREP]+=record_proof_input_steps()-start; return t;
}
static Theorem function_ite_derive(Symbol f,Symbol c,Symbol branches,Symbol data) {
  uint64_t start=record_proof_input_steps(); ScratchMark mark=theory_scratch_mark();
  Symbol a=unary(boolean.P0,branches),b=unary(boolean.P1,branches),selected=ite(c,a,b);
  Theorem left=proof_expand(f,a,data),right=proof_expand(f,b,data),outer=proof_expand(f,selected,data);
  Symbol body=expanded_body(left,a);
  theory_require(expanded_body(right,b)==body && expanded_body(outer,selected)==body,
    "function body independent of value");
  Theorem t=proof_trans(outer,ctx_let_ite(c,a,b,body));
  t=proof_trans(t,ite_rewrite(proof_refl(c),proof_symm(left),proof_symm(right)));
  t=proof_as_application(proof_symm(t),f,selected,data);
  costs[FUNCTION_PREP]+=record_proof_input_steps()-start;
  return theory_scratch_return(mark,t);
}
static ConditionalEquation function_congruence(Symbol f,ConditionalEquation a,Symbol data) {
  ScratchMark mark=theory_scratch_mark();
  if(a.selection) {
    const ProofRecipe recipe={.name="SMT function ite congruence",.arity=3,
      .derive_for=function_ite_derive,.parameter=f};
    Symbol branches=term(boolean.Pair,a.left,a.right),args[]={a.gate,branches,data};
    Theorem fact=proof_as_application(proof_symm(a.proof),conditional.Ite,a.gate,branches);
    a.proof=proof_equation(proof_recipe_apply_facts(&recipe,args,1,&fact));
  } else if(meet_mode) {
    const ProofRecipe recipe={.name="SMT function meet congruence",.arity=3,
      .derive_for=function_meet_derive,.parameter=f};
    Symbol args[]={a.condition,term(boolean.Pair,a.left,a.right),data};
    Theorem law=proof_recipe_apply_facts(&recipe,args,1,&a.proof);
    return meet_result(mark,a,term(f,a.left,data),term(f,a.right,data),law);
  } else {
    const ProofRecipe recipe={.name="SMT function equality congruence",.arity=3,
      .derive_for=function_eq_derive,.parameter=f};
    Theorem law=proof_recipe_apply(&recipe,a.left,a.right,data);
    a.proof=bool_implication_transitive(a.proof,law);
  }
  a.left=term(f,a.left,data); a.right=term(f,a.right,data);
  return conditional_return(mark,a);
}
static void mark_needed(const CCResult *r,bool *needed) {
  if(r->root==SIZE_MAX) return;
  needed[r->root]=true;
  for(size_t i=r->step_count;i--;) if(needed[i]) {
    CCStep s=r->steps[i];
    if(s.kind==CC_SYM || s.kind==CC_TRANS) needed[s.first]=true;
    if(s.kind==CC_TRANS) needed[s.second]=true;
    if(s.kind==CC_CONG) for(size_t j=0;j<s.count;++j) needed[s.children[j]]=true;
  }
}
/* Share the path from the complete guard to each needed leaf. A wide
 * conflict should not re-prove the same prefix for every assumption. */
static void assumption_tree(Symbol node,size_t first,size_t count,Theorem parent,
                            const size_t *needed,Theorem *proofs) {
  if(needed[first+count]==needed[first]) return;
  if(count==1) {
    proofs[first]=parent ? parent : meet_mode ? proof_as_application(proof_symm(bool_and_idempotent(node)),boolean.And,node,node) : logic_assume(node);
    return;
  }
  ThmBody h=*get_thm(theory_node(node).definition);
  theory_require(h.f==boolean.And,"balanced conflict guard");
  size_t left=(count+1)/2;
  for(unsigned side=0;side<2;++side) {
    size_t begin=first+(side ? left : 0),n=side ? count-left : left;
    if(needed[begin+n]==needed[begin]) continue;
    Theorem next;
    if(meet_mode) {
      next=meet_projection(h.x,h.y,side!=0);
      if(parent) next=meet_chain(parent,next);
    } else next=parent ? (side ? logic_and_right(parent) : logic_and_left(parent))
                      : bool_and_projection(h.x,h.y,side!=0);
    assumption_tree(side ? h.y : h.x,begin,n,next,needed,proofs);
  }
}
Theorem smt_prove_conflict(size_t index,const CCResult *r) {
  ScratchMark mark=theory_scratch_mark(); Symbol guard=guards[index]; PrimoClause c=input.conflicts[index];
  ConditionalEquation *proofs=primo_alloc(r->step_count,sizeof(*proofs));
  bool *needed=primo_alloc(r->step_count,sizeof(*needed)); mark_needed(r,needed);
  Theorem *assumptions=primo_alloc(c.count,sizeof(*assumptions));
  size_t *leaves=primo_alloc(c.count+1,sizeof(*leaves));
  leaves[r->witness+1]=1;
  for(size_t i=0;i<r->step_count;++i) if(needed[i] && r->steps[i].kind==CC_ASSUME)
    leaves[r->steps[i].first+1]=1;
  for(size_t i=0;i<c.count;++i) leaves[i+1]+=leaves[i];
  uint64_t assumption_start=record_proof_input_steps();
  if(meet_mode || c.count>2) assumption_tree(guard,0,c.count,0,leaves,assumptions);
  costs[ASSUMPTIONS]+=record_proof_input_steps()-assumption_start;
  for(size_t i=0;i<r->step_count;++i) if(needed[i]) {
    CCStep s=r->steps[i]; ConditionalEquation result={0}; uint64_t start=record_proof_input_steps();
    if(s.kind==CC_ASSUME) {
      theory_require(s.first<c.count && c.literals[s.first].kind==PRIMO_EQ,"positive equality assumption");
      Theorem t=assumptions[s.first] ? assumptions[s.first] : logic_extract(guard,literal(c.literals[s.first]));
      if(conditional_equations_are_ite()) result=conditional_selection(guard,values[s.a],values[s.b],meet_mode ? eq_conditional_select_meet(t) : eq_conditional_select(t));
      else if(meet_mode) result=meet_result(theory_scratch_mark(),identity(guard,values[s.a]),values[s.a],values[s.b],t);
      else result=conditional_equation(t);
      costs[ASSUMPTIONS]+=record_proof_input_steps()-start;
    } else if(s.kind==CC_REFL) result=identity(guard,values[s.a]);
    else if(s.kind==CC_SYM) {
      result=proofs[s.first].proof ? (meet_mode && !proofs[s.first].selection ? meet_symmetry(proofs[s.first]) : conditional_symmetry(proofs[s.first])) : proofs[s.first];
      costs[SYMMETRY]+=record_proof_input_steps()-start;
    } else if(s.kind==CC_TRANS) {
      ConditionalEquation a=proofs[s.first],b=proofs[s.second];
      result=!a.proof ? b : !b.proof ? a : meet_mode && !a.selection ? meet_transitive(a,b) : conditional_transitive(a,b);
      costs[TRANSITIVITY]+=record_proof_input_steps()-start;
    } else {
      PrimoTerm a=input.terms[s.a],b=input.terms[s.b];
      theory_require(a.function==b.function && s.count==input.decls[a.function].arity && s.count,"function congruence shape");
      ConditionalEquation *args=primo_alloc(s.count,sizeof(*args));
      for(size_t j=0;j<s.count;++j) {
        args[j]=proofs[s.children[j]];
        theory_require(args[j].left==values[a.args[j]] && args[j].right==values[b.args[j]],"congruence argument endpoints");
      }
      ConditionalEquation tuple=tuple_proof(args,s.count); free(args);
      if(!tuple.proof) result=identity(guard,values[s.a]);
      else {
        start=record_proof_input_steps(); uint64_t prep=costs[FUNCTION_PREP];
        result=function_congruence(decls[a.function],tuple,Y);
        costs[FUNCTIONS]+=record_proof_input_steps()-start-(costs[FUNCTION_PREP]-prep);
      }
    }
    theory_require(result.left==values[s.a] && result.right==values[s.b],"explanation endpoints");
    proofs[i]=result;
  }
  uint64_t start=record_proof_input_steps(); Theorem t;
  PrimoLiteral witness=c.literals[r->witness];
  if(meet_mode) {
    if(witness.kind==PRIMO_FALSE) t=meet_refute_false(assumptions[r->witness]);
    else {
      ConditionalEquation equality=proofs[r->root];
      Theorem positive=equality.proof ? (equality.selection ? conditional_predicate_meet(equality) : equality.proof)
        : meet_from_truth(guard,proof_equation(eq_reflexive(equality.left)));
      t=meet_refute(positive,assumptions[r->witness]);
    }
  } else if(witness.kind==PRIMO_FALSE) {
    t=assumptions[r->witness] ? assumptions[r->witness] : logic_extract(guard,boolean.False);
    t=proof_trans(proof_equation(t),proof_expand(boolean.Impl,guard,boolean.False));
    t=proof_trans(t,bool_or_false(unary(boolean.Not,guard)));
  } else {
    ConditionalEquation equality=proofs[r->root];
    Theorem positive=equality.proof ? conditional_predicate(equality) : logic_from_truth(guard,proof_equation(eq_reflexive(equality.left)));
    t=logic_refute(positive,assumptions[r->witness] ? assumptions[r->witness] : logic_extract(guard,literal(witness)));
  }
  t=proof_trans(t,proof_equation_symm(complement_tree(guard,c.literals,c.count)));
  t=proof_trans(t,proof_symm(proof_equation(theory_node(named_goals[index]).definition)));
  costs[CLOSURE]+=record_proof_input_steps()-start;
  free(proofs); free(needed); free(assumptions); free(leaves);
  return theory_scratch_return(mark,t);
}
