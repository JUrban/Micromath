#include "lra-boolean.h"
#include "definitions/rationals.h"
#include "prover/logic/fol.h"
#include "prover/logic/meet.h"
#include "prover/core/library.h"
#include "prover/logic/boolean-prover.h"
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
static Theorem involution(Symbol s);
static Theorem gate_selection(LraBoolean gate,Theorem eq) {
  if (gate.kind!=LRA_CONDITIONAL || gate.a>0) return eq;
  Symbol a=lra_literal(gate.a),b=lra_literal(gate.b),c=lra_literal(gate.c);
  Theorem right=proof_congruence(boolean.And,involution(lra_literal(-gate.a)),proof_refl(c));
  return proof_trans(eq,proof_congruence(boolean.Or,proof_refl(term(boolean.And,a,b)),right));
}
static Theorem gate_equation(LraBoolean gate) {
  for (size_t i=0;i<alias_count;++i) if (aliases[i].s==gate.s) return gate_selection(gate,aliases[i].proof);
  Symbol a=gate.a?lra_literal(gate.a):boolean.False,b=gate.b?lra_literal(gate.b):boolean.False;
  if (gate.kind==LRA_EQUIV) {
    Theorem first=lra_proposition(a),second=lra_proposition(b);
    Theorem t=proof_congruence(equality_axioms.Eq,first,second);
    t=proof_trans(t,eq_round_iff(a,b));
    t=proof_trans(t,ite_round_boolean(prover_iff(),a,b));
    t=proof_trans(t,proof_congruence(prover_iff(),proof_symm(first),proof_symm(second)));
    return t;
  }
  if (gate.kind==LRA_CONDITIONAL) return gate_selection(gate,selection(a,b,lra_literal(gate.c)));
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
/* Associative proof trees preserve the source shape until the last step. A
 * split rotates only the path to its boundary; balancing never distributes. */
typedef struct Tree { Symbol s;size_t n;struct Tree *l,*r,*allocated; } Tree;
static Tree *trees;
static Tree *tree(Symbol s,Tree *l,Tree *r) {
  Tree *t=malloc(sizeof(*t));theory_require(t!=NULL,"Boolean proof tree");
  *t=(Tree){s,l?l->n+r->n:1,l,r,trees};trees=t;return t;
}
static Tree *join(Tree *l,Tree *r) { return tree(term(boolean.Or,l->s,r->s),l,r); }
static void free_trees(void) { while (trees) { Tree *t=trees;trees=t->allocated;free(t); } }
static Tree *parse_tree(Symbol s,Symbol op,const int *ls,size_t n,size_t *pos) {
  theory_require(*pos<n,"Boolean tree has too many leaves");
  if (s==lra_literal(ls[*pos])) { ++*pos;return tree(s,NULL,NULL); }
  Theorem d=theory_node(s).definition;theory_require(d && get_thm(d)->f==op,"Boolean tree operator");ThmBody h=*get_thm(d);
  Tree *l=parse_tree(h.x,op,ls,n,pos),*r=parse_tree(h.y,op,ls,n,pos);return tree(s,l,r);
}
static Theorem split_tree(Tree *t,size_t k,Tree **left,Tree **right) {
  theory_require(k && k<t->n && t->l,"Boolean tree split");
  if (k==t->l->n) { *left=t->l;*right=t->r;return proof_refl(t->s); }
  Tree *a,*b;Theorem eq;
  if (k<t->l->n) {
    eq=split_tree(t->l,k,&a,&b);
    eq=proof_congruence(boolean.Or,eq,proof_refl(t->r->s));
    eq=proof_trans(eq,bool_or_associative(a->s,b->s,t->r->s));
    *left=a;*right=join(b,t->r);
  } else {
    eq=split_tree(t->r,k-t->l->n,&a,&b);
    eq=proof_congruence(boolean.Or,proof_refl(t->l->s),eq);
    eq=proof_trans(eq,proof_symm(bool_or_associative(t->l->s,a->s,b->s)));
    *left=join(t->l,a);*right=b;
  }
  return eq;
}
static Theorem balance_tree(Tree *t) {
  if (!t->l) return proof_refl(t->s);
  ScratchMark mark=theory_scratch_mark();Tree *l,*r;
  Theorem eq=split_tree(t,(t->n+1)/2,&l,&r);
  Theorem a=balance_tree(l),b=balance_tree(r);
  return theory_scratch_return(mark,proof_trans(eq,proof_congruence(boolean.Or,a,b)));
}
static Theorem involution(Symbol s) { return proof_equation_symm(proof_instantiate(boolean.involution,s,Y)); }
static Theorem negated_literal(int lit) {
  return lit<0?involution(lra_literal(-lit)):proof_refl(lra_literal(-lit));
}
static Theorem de_morgan(Tree *t,const int *inputs,size_t *pos,Tree **out) {
  if (!t->l) {
    Theorem eq=negated_literal(inputs[(*pos)++]);*out=tree(get_thm(eq)->f,NULL,NULL);return eq;
  }
  ScratchMark mark=theory_scratch_mark();Tree *l,*r;
  Theorem a=de_morgan(t->l,inputs,pos,&l),b=de_morgan(t->r,inputs,pos,&r);
  Theorem eq=proof_trans(bool_not_and(t->l->s,t->r->s),proof_congruence(boolean.Or,a,b));
  *out=join(l,r);return theory_scratch_return(mark,eq);
}

/* The general Boolean prover learns the clause schema from its shape.
 * Arithmetic equality and ite conversions above remain separately checked. */
static Theorem fixed_clause(LraBoolean g,Symbol formula) {
  Symbol atoms[3];size_t count=0;int inputs[]={g.a,g.b,g.c};
  for (size_t i=0;i<3;++i) if (inputs[i]) {
    Symbol a=lra_literal(abs(inputs[i]));bool seen=false;
    for (size_t j=0;j<count;++j) seen|=atoms[j]==a;
    if (!seen) atoms[count++]=a;
  }
  return boolean_tautology(formula,count,atoms);
}

/* Cache source projections by symbol. The conjunction is traversed once;
 * repeated clauses no longer rescan the entire assertion list. */
static Theorem *source_proofs;static size_t source_size;
static bool *source_wanted,*source_seen;
static const bool *selected_clauses;
static unsigned char *source_needed;
void lra_boolean_proofs_select(const bool *needed,size_t count) {
  theory_require(!source_proofs && count==lra_clause_count(),"select source proofs before extraction");
  selected_clauses=needed;
}
static bool mark_source(Symbol node) {
  theory_require(node<source_size,"source conjunction symbol");
  if (source_needed[node]) return source_needed[node]==2;
  bool needed=source_wanted[node];Theorem def=theory_node(node).definition;
  if (def && get_thm(def)->f==boolean.And) {
    ThmBody h=*get_thm(def);bool left=mark_source(h.x),right=mark_source(h.y);
    needed |= left || right;
  }
  source_needed[node]=needed?2:1;return needed;
}
static void source_visit(Symbol node,Theorem parent,const MeetDescent *d) {
  if (node>=source_size || source_needed[node]!=2 || source_seen[node]) return;
  source_seen[node]=true;
  if (source_wanted[node]) source_proofs[node]=theory_retain(parent);
  Theorem def=theory_node(node).definition;
  if (!def || get_thm(def)->f!=boolean.And) return;
  ThmBody h=*get_thm(def);
  bool left=source_needed[h.x]==2 && !source_seen[h.x];
  bool right=h.y!=h.x && source_needed[h.y]==2 && !source_seen[h.y];
  if (!left && !right) return;
  ScratchMark mark=theory_scratch_mark();
  if (left && right) {
    Theorem children=meet_descend_both(d,parent,def);
    source_visit(h.x,children,d);source_visit(h.y,children+1,d);
  } else {
    Theorem child=meet_descend_one(d,parent,def,right);
    source_visit(right?h.y:h.x,child,d);
  }
  theory_scratch_reset(mark);
}
static void prepare_sources(void) {
  Symbol original=lra_assertions();source_size=(size_t)original+1;
  source_proofs=calloc(source_size,sizeof(*source_proofs));source_wanted=calloc(source_size,sizeof(*source_wanted));source_seen=calloc(source_size,sizeof(*source_seen));
  source_needed=calloc(source_size,sizeof(*source_needed));
  theory_require(source_proofs && source_wanted && source_seen && source_needed,"source clause projections");
  for (size_t i=0;i<lra_clause_count();++i) { LraClause cl=lra_clause(i);if (!cl.global && (!selected_clauses || selected_clauses[i])) { theory_require(cl.source<source_size,"source clause provenance");source_wanted[cl.source]=true; } }
  Theorem root=proof_as_application(proof_symm(bool_and_idempotent(original)),boolean.And,original,original);
  Theorem eq=proof_equation(theory_node(original).definition);root=meet_rewrite(root,eq);
  mark_source(get_thm(eq)->f);
  MeetDescent d=meet_prepare_descent();source_visit(get_thm(eq)->f,root,&d);
}

static size_t projection_gate,projection_count;
static Theorem *projections;
static void clear_projections(void) {
  for (size_t i=0;i<projection_count;++i) theory_release(projections[i]);
  free(projections);projections=NULL;projection_count=projection_gate=0;
}
static void project_tree(Tree *t,Theorem parent,bool conjunction,size_t *pos) {
  if (!t->l) { projections[(*pos)++]=theory_retain(parent);return; }
  ScratchMark mark=theory_scratch_mark();
  for (size_t i=0;i<2;++i) {
    Theorem edge=conjunction?bool_and_projection(t->l->s,t->r->s,i):bool_or_intro(t->l->s,t->r->s,i);
    Theorem next=conjunction?bool_implication_transitive(parent,edge):bool_implication_transitive(edge,parent);
    project_tree(i?t->r:t->l,next,conjunction,pos);
  }
  theory_scratch_reset(mark);
}
static Theorem packed_clause(LraClause cl,LraBoolean g,Theorem replacement) {
  Symbol body=get_thm(replacement)->f;bool conjunction=g.kind==LRA_CONJ;
  theory_require(cl.rule<=g.n,"packed Boolean clause rule");
  if (!cl.rule) {
    size_t pos=0;Tree *t=parse_tree(body,conjunction?boolean.And:boolean.Or,g.inputs,g.n,&pos);theory_require(pos==g.n,"packed gate input count");
    Theorem truth;Tree *expanded;
    if (conjunction) {
      pos=0;Tree *negative;Theorem neg=de_morgan(t,g.inputs,&pos,&negative);
      truth=proof_trans(proof_symm(bool_or_complement(body)),proof_congruence(boolean.Or,proof_refl(body),neg));
      expanded=join(tree(body,NULL,NULL),negative);
    } else {
      Symbol neg=unary(boolean.Not,body);
      truth=proof_trans(proof_symm(bool_or_complement(body)),bool_or_commutative(body,neg));
      expanded=join(tree(neg,NULL,NULL),t);
    }
    return proof_trans(truth,balance_tree(expanded));
  }
  if (projection_gate!=cl.gate) {
    clear_projections();projection_gate=cl.gate;projection_count=g.n;
    projections=calloc(g.n,sizeof(*projections));theory_require(projections!=NULL,"packed gate projections");
    size_t pos=0;Tree *t=parse_tree(body,conjunction?boolean.And:boolean.Or,g.inputs,g.n,&pos);theory_require(pos==g.n,"packed gate input count");
    pos=0;Theorem identity=proof_as_application(proof_symm(bool_implies_refl(body)),boolean.Impl,body,body);
    project_tree(t,identity,conjunction,&pos);
  }
  int input=g.inputs[cl.rule-1];Symbol a=lra_literal(input);
  Theorem t=proof_trans(proof_equation(projections[cl.rule-1]),proof_expand(boolean.Impl,conjunction?body:a,conjunction?a:body));
  if (!conjunction) {
    t=proof_trans(t,proof_congruence(boolean.Or,negated_literal(input),proof_refl(body)));
    t=proof_trans(t,bool_or_commutative(lra_literal(-input),body));
  }
  return t;
}
Theorem lra_prove_boolean_clause(size_t index) {
  ScratchMark mark=theory_scratch_mark();LraClause cl=lra_clause(index);Theorem result;
  if (!cl.global) {
    if (!source_proofs) prepare_sources();
    theory_require(cl.source<source_size && source_proofs[cl.source],"clause follows from source assertions");
    theory_require(cl.s==cl.source,"SAT keeps the source clause tree");
    result=source_proofs[cl.source];
  } else {
    LraBoolean g=lra_boolean(cl.gate-1);Theorem replacement=gate_equation(g);
    Theorem expanded=clause_body(&cl,0,cl.n,g.s,replacement),truth;
    if (g.kind==LRA_CONJ || g.kind==LRA_DISJ) truth=packed_clause(cl,g,replacement);
    else if (g.kind==LRA_FIXED_TRUE) truth=proof_refl(boolean.True);
    else if (g.kind==LRA_FIXED_FALSE) truth=proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)));
    else truth=fixed_clause(g,get_thm(expanded)->f);
    result=proof_trans(truth,proof_symm(expanded));
    if (get_thm(result)->f!=cl.s) result=proof_trans(result,proof_symm(proof_equation(theory_node(cl.s).definition)));
  }
  free_trees();return theory_scratch_return(mark,result);
}
void lra_boolean_alias(Symbol s,Theorem proof) {
  theory_require(get_thm(proof)->out==s && get_thm(proof)->x==X && get_thm(proof)->y==Y,"LRA Boolean gate equation");
  aliases=realloc(aliases,(alias_count+1)*sizeof(*aliases));theory_require(aliases!=NULL,"LRA Boolean aliases");
  aliases[alias_count].s=s;aliases[alias_count++].proof=theory_retain(proof);
}
void lra_boolean_proofs_begin(DefinitionState *s) { theory_require(!state,"single LRA Boolean proof session");state=s; }
void lra_boolean_proofs_end(void) {
  clear_projections();
  for (size_t i=0;i<source_size;++i) if (source_proofs[i]) theory_release(source_proofs[i]);
  free(source_proofs);free(source_wanted);free(source_seen);source_proofs=NULL;source_wanted=source_seen=NULL;source_size=0;
  free(source_needed);source_needed=NULL;selected_clauses=NULL;
  for (size_t i=0;i<capacity;++i) if (rounded[i]) theory_release(rounded[i]);
  free(rounded);rounded=NULL;capacity=0;state=NULL;
  for (size_t i=0;i<alias_count;++i) theory_release(aliases[i].proof);
  free(aliases);aliases=NULL;alias_count=0;
}
