#include "formula-order.h"
#include "prover/core/recipes.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/fol.h"
#include "prover/logic/meet-quant.h"
#include <stdlib.h>
#include <stdint.h>

#define require theory_require
static void *allocate(size_t n,size_t size) {
  require(!size || n<=SIZE_MAX/size,"formula order allocation size");
  void *result=calloc(n?n:1,size);require(result!=NULL,"formula order allocation");return result;
}
static Symbol neg(Symbol s) { return unary(boolean.Not,s); }
static Theorem negative_universal(Symbol all) {
  Symbol body=fol_body(all,false),exists=quant_exists(neg(body));
  Theorem law=proof_trans(fol_equal(all,quant_all(body)),quant_all_definition(body));
  law=proof_diagonal_congruence(boolean.Not,law);
  return proof_trans(law,proof_equation_symm(proof_instantiate(boolean.involution,exists,Y)));
}
typedef struct {
  Symbol key;
  uint64_t value;
} WalkEntry;
typedef struct {
  WalkEntry *entries;
  size_t capacity, count;
} WalkMemo;
static uint64_t walk_find(const WalkMemo *m,Symbol s);
static size_t walk_hash(Symbol s) {
  s ^= s >> 30;
  s *= UINT64_C(0xbf58476d1ce4e5b9);
  s ^= s >> 27;
  return (size_t)s;
}
static WalkEntry *walk_entry(WalkMemo *m, Symbol s) {
  if (!m->capacity || m->count * 2 >= m->capacity) {
    size_t size = m->capacity ? m->capacity * 2 : 32;
    WalkEntry *entries = allocate(size, sizeof(*entries));
    for (size_t i = 0; i < m->capacity; ++i)
      if (m->entries[i].key) {
        WalkEntry e = m->entries[i];
        size_t k = walk_hash(e.key - 1) & (size - 1);
        while (entries[k].key)
          k = (k + 1) & (size - 1);
        entries[k] = e;
      }
    free(m->entries);
    m->entries = entries;
    m->capacity = size;
  }
  size_t k = walk_hash(s) & (m->capacity - 1);
  while (m->entries[k].key && m->entries[k].key != s + 1)
    k = (k + 1) & (m->capacity - 1);
  if (!m->entries[k].key) {
    m->entries[k].key = s + 1;
    ++m->count;
  }
  return m->entries + k;
}
static uint64_t walk_find(const WalkMemo *m,Symbol s) {
  if(!m->capacity)return 0;
  size_t k=walk_hash(s)&(m->capacity-1);
  while(m->entries[k].key && m->entries[k].key!=s+1)k=(k+1)&(m->capacity-1);
  return m->entries[k].key?m->entries[k].value:0;
}
/* A conjunction is a source of facts, not a separate implication chain for
 * each requested leaf. Index its DAG once, and share the checked root-to-node
 * projections when assembling a differently shaped target conjunction. */
typedef struct {
  Symbol value;
  size_t parent;
  unsigned depth;
  bool right;
  Theorem proof;
} ProjectionNode;
typedef struct {
  ProjectionNode *nodes;
  size_t count,capacity;
  WalkMemo source,target;
  Symbol op;
} ProjectionRegion;
static void projection_free(ProjectionRegion *r) {
  if(!r)return;
  free(r->nodes);free(r->source.entries);free(r->target.entries);free(r);
}
static void projection_add(ProjectionRegion *r,Symbol s,size_t parent,bool right,unsigned depth) {
  if(walk_find(&r->source,s))return;
  if(r->count==r->capacity) {
    size_t capacity=r->capacity?r->capacity*2:32;
    ProjectionNode *nodes=allocate(capacity,sizeof(*nodes));
    for(size_t i=0;i<r->count;++i)nodes[i]=r->nodes[i];
    free(r->nodes);r->nodes=nodes;r->capacity=capacity;
  }
  r->nodes[r->count]=(ProjectionNode){.value=s,.parent=parent,.right=right,.depth=depth};
  walk_entry(&r->source,s)->value=++r->count;
}
static bool projection_target(ProjectionRegion *r,Symbol b,TptpFormulaHead head,size_t *budget,unsigned depth) {
  if(walk_find(&r->source,b) || walk_find(&r->target,b))return true;
  if(!*budget || !depth)return false;
  --*budget;
  ThmBody h;
  if(!head(b,&h) || h.f!=r->op ||
     !projection_target(r,h.x,head,budget,depth-1) ||
     !projection_target(r,h.y,head,budget,depth-1))return false;
  walk_entry(&r->target,b)->value=1;return true;
}
static ProjectionRegion *projection_plan(Symbol a,Symbol b,Symbol op,TptpFormulaHead head,size_t *budget,unsigned depth) {
  ProjectionRegion *r=allocate(1,sizeof(*r));r->op=op;projection_add(r,a,0,false,0);
  for(size_t i=0;i<r->count;++i) {
    ProjectionNode n=r->nodes[i];ThmBody h;
    if(!*budget || n.depth>=depth){projection_free(r);return NULL;}
    --*budget;
    if(head(n.value,&h) && h.f==op) {
      projection_add(r,h.x,i,false,n.depth+1);
      projection_add(r,h.y,i,true,n.depth+1);
    }
  }
  if(!projection_target(r,b,head,budget,depth)){projection_free(r);return NULL;}
  /* Planning markers are not theorem handles. */
  free(r->target.entries);r->target=(WalkMemo){0};return r;
}
/* The dual of conjunction projection: root=root|node gives root=root|child.
 * Only this fixed three-variable schema uses Boolean search; actual clauses
 * are traversed structurally, with their first-order atoms kept opaque. */
static Theorem clause_left(Symbol root,Symbol a,Symbol b) {
  Symbol d=term(boolean.Or,root,term(boolean.Or,a,b)),atoms[]={root,a,b};
  return proof_as_application(boolean_equation(d,term(boolean.Or,d,a),3,atoms),boolean.Or,d,a);
}
static Theorem clause_right(Symbol root,Symbol a,Symbol b) {
  Symbol d=term(boolean.Or,root,term(boolean.Or,a,b)),atoms[]={root,a,b};
  return proof_as_application(boolean_equation(d,term(boolean.Or,d,b),3,atoms),boolean.Or,d,b);
}
static Theorem clause_combine(Symbol root,Symbol a,Symbol b) {
  return proof_as_application(bool_or_associative(root,a,b),boolean.Or,root,term(boolean.Or,a,b));
}
static Theorem projection_source(ProjectionRegion *r,size_t i,TptpFormulaHead head) {
  ProjectionNode *n=r->nodes+i;
  if(n->proof)return n->proof;
  if(!i)return n->proof=proof_as_application(proof_symm(r->op==boolean.And?bool_and_idempotent(n->value):bool_or_idempotent(n->value)),r->op,n->value,n->value);
  ThmBody h;require(head(r->nodes[n->parent].value,&h),"projection parent");
  if(r->op==boolean.Or) {
    static const ProofRecipe left={.name="TPTP clause projection left.v1",.arity=3,.derive=clause_left};
    static const ProofRecipe right={.name="TPTP clause projection right.v1",.arity=3,.derive=clause_right};
    Symbol args[]={r->nodes[0].value,h.x,h.y};
    Theorem facts[]={projection_source(r,n->parent,head),theory_node(r->nodes[n->parent].value).definition};
    return n->proof=proof_recipe_apply_facts(n->right?&right:&left,args,facts[1]?2:1,facts);
  }
  Theorem child=meet_projection(h.x,h.y,n->right);
  return n->proof=n->parent?meet_chain(projection_source(r,n->parent,head),child):child;
}
static Theorem projection_prove(ProjectionRegion *r,Symbol b,TptpFormulaHead head) {
  size_t i=walk_find(&r->source,b);
  if(i)return projection_source(r,i-1,head);
  Theorem proof=walk_find(&r->target,b);if(proof)return proof;
  ThmBody h;require(head(b,&h) && h.f==r->op,"projection target connective");
  Theorem left=projection_prove(r,h.x,head),right=projection_prove(r,h.y,head);
  if(r->op==boolean.And)proof=meet_conjoin(left,right);
  else if(h.x==r->nodes[0].value)
    proof=proof_rewrite_arguments(left,proof_refl(r->nodes[0].value),proof_equation(right));
  else {
    static const ProofRecipe combine={.name="TPTP clause combine.v1",.arity=3,.derive=clause_combine};
    Symbol args[]={r->nodes[0].value,h.x,h.y};Theorem facts[]={left,right};
    proof=proof_recipe_apply_facts(&combine,args,2,facts);
  }
  walk_entry(&r->target,b)->value=proof;return proof;
}
Theorem tptp_formula_permutation(Symbol a,Symbol b,TptpFormulaHead head,size_t budget,unsigned depth) {
  require(head && budget && depth,"formula permutation options");
  if(a==b)return proof_refl(a);
  ThmBody x,y;
  if(!head(a,&x) || !head(b,&y) || x.f!=y.f || (x.f!=boolean.And && x.f!=boolean.Or))return 0;
  ScratchMark mark=theory_scratch_mark();Theorem result=0;
  if(x.x==y.y && x.y==y.x)
    result=x.f==boolean.And?proof_equation(proof_instantiate(boolean.commutative,x.x,x.y)):bool_or_commutative(x.x,x.y);
  else {
    ProjectionRegion *left=projection_plan(a,b,x.f,head,&budget,depth);
    ProjectionRegion *right=left?projection_plan(b,a,x.f,head,&budget,depth):NULL;
    if(right) {
      Theorem forward=projection_prove(left,b,head),reverse=projection_prove(right,a,head);
      Theorem commute=x.f==boolean.And?proof_equation(proof_instantiate(boolean.commutative,a,b)):bool_or_commutative(a,b);
      result=proof_trans(proof_equation(forward),proof_trans(commute,proof_equation_symm(reverse)));
    }
    projection_free(left);projection_free(right);
  }
  if(!result){theory_scratch_reset(mark);return 0;}
  ThmBody h=*get_thm(result);
  require(h.out==a && h.f==b && h.x==X && h.y==Y,"formula permutation endpoints");
  return theory_scratch_return(mark,result);
}
/* Isinglass continuations present a clause as A -> B -> ... -> !C.
 * Recognize this presentation before falling back to general Boolean search.
 * Planning only builds the disjunction skeleton; failed matches emit no
 * expansion proof, and successful matches reuse the indexed permutation. */
static bool continuation_literal(Symbol atom,bool negative,WalkMemo *leaves,bool target) {
  WalkMemo *set=leaves+negative;
  if(target && !walk_find(set,atom))return false;
  walk_entry(set,atom)->value=target?2:1;return true;
}
static bool continuation_signature(Symbol s,TptpFormulaHead head,WalkMemo *leaves,
                                   WalkMemo *seen,bool target,size_t *budget,unsigned depth) {
  if(walk_find(seen,s))return true;
  if(!*budget || !depth)return false;
  --*budget;ThmBody h;bool ok;
  if(head(s,&h) && (h.f==boolean.Impl || h.f==boolean.Or)) {
    ok=h.f==boolean.Impl?continuation_literal(h.x,true,leaves,target):
       continuation_signature(h.x,head,leaves,seen,target,budget,depth-1);
    ok=ok && continuation_signature(h.y,head,leaves,seen,target,budget,depth-1);
  }else {
    bool negative=head(s,&h) && h.f==boolean.Not;
    ok=continuation_literal(negative?h.x:s,negative,leaves,target);
  }
  if(ok)walk_entry(seen,s)->value=1;
  return ok;
}
static bool continuation_same_literals(Symbol a,Symbol b,TptpFormulaHead head,size_t budget,unsigned depth) {
  WalkMemo leaves[2]={{0}},seen[2]={{0}};
  bool ok=continuation_signature(a,head,leaves,seen,false,&budget,depth) &&
          continuation_signature(b,head,leaves,seen+1,true,&budget,depth);
  for(size_t sign=0;sign<2;++sign) {
    for(size_t i=0;ok && i<leaves[sign].capacity;++i)
      if(leaves[sign].entries[i].key && leaves[sign].entries[i].value!=2)ok=false;
    free(leaves[sign].entries);free(seen[sign].entries);
  }
  return ok;
}
static Symbol continuation_clause(Symbol s,TptpFormulaHead head,WalkMemo *memo,size_t *budget,unsigned depth) {
  uint64_t found=walk_find(memo,s);if(found)return found-1;
  if(!*budget || !depth)return UINT64_MAX;
  --*budget;ThmBody h;Symbol result=s;
  if(head(s,&h) && (h.f==boolean.Impl || h.f==boolean.Or)) {
    Symbol a=h.f==boolean.Impl?neg(h.x):continuation_clause(h.x,head,memo,budget,depth-1);
    Symbol b=continuation_clause(h.y,head,memo,budget,depth-1);
    if(a==UINT64_MAX || b==UINT64_MAX)return UINT64_MAX;
    result=term(boolean.Or,a,b);
  }
  walk_entry(memo,s)->value=result+1;return result;
}
static Theorem continuation_expansion(Symbol s,TptpFormulaHead head,const WalkMemo *plan,WalkMemo *proofs) {
  Theorem found=walk_find(proofs,s);if(found)return found;
  Symbol value=walk_find(plan,s)-1;Theorem result;
  if(s==value)result=proof_refl(s);
  else {
    ThmBody h;require(head(s,&h),"clause continuation head");
    Theorem a=h.f==boolean.Impl?proof_refl(neg(h.x)):continuation_expansion(h.x,head,plan,proofs);
    Theorem b=continuation_expansion(h.y,head,plan,proofs);
    result=proof_congruence(boolean.Or,a,b);
    if(h.f==boolean.Impl)result=proof_trans(proof_expand_once(boolean.Impl,h.x,h.y),result);
  }
  walk_entry(proofs,s)->value=result;return result;
}
Theorem tptp_clause_equivalence(Symbol a,Symbol b,TptpFormulaHead head,size_t budget,unsigned depth) {
  ThmBody x,y;
  if(!head(a,&x) || !head(b,&y) || (x.f!=boolean.Impl && y.f!=boolean.Impl))return 0;
  if(!continuation_same_literals(a,b,head,budget,depth))return 0;
  ScratchMark mark=theory_scratch_mark();WalkMemo plan={0},proofs={0};size_t work=budget;
  Symbol left=continuation_clause(a,head,&plan,&work,depth);
  Symbol right=left!=UINT64_MAX?continuation_clause(b,head,&plan,&work,depth):UINT64_MAX;
  Theorem result=right!=UINT64_MAX?tptp_formula_permutation(left,right,head,budget,depth):0;
  if(result) {
    Theorem first=continuation_expansion(a,head,&plan,&proofs),second=continuation_expansion(b,head,&plan,&proofs);
    result=proof_trans(first,proof_trans(result,proof_symm(second)));
  }
  free(plan.entries);free(proofs.entries);
  if(!result){theory_scratch_reset(mark);return 0;}
  return theory_scratch_return(mark,result);
}
/* Plan cheap structural consequences before replaying an expanded natural
 * deduction proof. Planning emits no proof steps; every accepted edge is
 * subsequently derived from Boolean laws and binder monotonicity. */
typedef struct FormulaOrder {
  Symbol a,b; unsigned kind; Theorem proof;
  ProjectionRegion *projection;
  struct FormulaOrder *next;
  struct FormulaOrder *first,*second;
} FormulaOrder;
enum { ORDER_FAILED, ORDER_SAME, ORDER_QUANT, ORDER_LEFT, ORDER_RIGHT, ORDER_BOTH,
       ORDER_NOT, ORDER_DNE_LEFT, ORDER_DNE_RIGHT, ORDER_MAP,
       ORDER_EITHER, ORDER_OR_LEFT, ORDER_OR_RIGHT, ORDER_PROJECTION };
typedef struct {
  FormulaOrder **table,*nodes;
  size_t capacity,count,remaining;
  unsigned depth,max_depth;
  TptpFormulaHead head;
} OrderContext;
static size_t order_slot(Symbol a,Symbol b,FormulaOrder **table,size_t capacity) {
  size_t at=(walk_hash(a)^walk_hash(b+UINT64_C(0x9e3779b97f4a7c15)))&(capacity-1);
  while(table[at] && (table[at]->a!=a || table[at]->b!=b))at=(at+1)&(capacity-1);
  return at;
}
static void formula_order_free(OrderContext *context) {
  while(context->nodes) {
    FormulaOrder *next=context->nodes->next;projection_free(context->nodes->projection);
    free(context->nodes);context->nodes=next;
  }
  free(context->table);context->table=NULL;context->capacity=context->count=0;
}
static FormulaOrder *formula_order_plan(Symbol a,Symbol b,OrderContext *context);
static bool formula_order_expand(FormulaOrder *p,OrderContext *context);
static FormulaOrder *formula_order_plan(Symbol a,Symbol b,OrderContext *context) {
  if(context->capacity) {
    FormulaOrder *p=context->table[order_slot(a,b,context->table,context->capacity)];
    if(p)return p->kind==ORDER_FAILED?NULL:p;
  }
  if(!context->remaining || context->depth>=context->max_depth)return NULL;
  --context->remaining;
  if(!context->capacity || context->count*2>=context->capacity) {
    size_t capacity=context->capacity?context->capacity*2:64;
    FormulaOrder **table=allocate(capacity,sizeof(*table));
    for(FormulaOrder *p=context->nodes;p;p=p->next)table[order_slot(p->a,p->b,table,capacity)]=p;
    free(context->table);context->table=table;context->capacity=capacity;
  }
  FormulaOrder *p=allocate(1,sizeof(*p));p->a=a;p->b=b;
  p->next=context->nodes;context->nodes=p;++context->count;
  context->table[order_slot(a,b,context->table,context->capacity)]=p;
  ++context->depth;
  bool success=formula_order_expand(p,context);
  --context->depth;
  if(!success)p->kind=ORDER_FAILED;
  return success?p:NULL;
}
static bool formula_order_expand(FormulaOrder *p,OrderContext *context) {
  Symbol a=p->a,b=p->b;
  if(a==b){p->kind=ORDER_SAME;return true;}
  ThmBody x={0},y={0},inner;
  bool ax=context->head(a,&x),by=context->head(b,&y);
  if(ax && by && x.f==boolean.And && y.f==boolean.And) {
    p->projection=projection_plan(a,b,boolean.And,context->head,&context->remaining,context->max_depth-context->depth);
    if(p->projection){p->kind=ORDER_PROJECTION;return true;}
  }
  if(ax && by && x.f==y.f && (x.f==boolean.And || x.f==boolean.Or)) {
    p->kind=ORDER_MAP;
    p->first=formula_order_plan(x.x,y.x,context);
    if(p->first)p->second=formula_order_plan(x.y,y.y,context);
    if(p->second)return true;
    p->first=NULL;
  }
  if(ax && x.f==boolean.Not && context->head(x.x,&inner) && inner.f==boolean.Not) {
    p->kind=ORDER_DNE_LEFT;p->first=formula_order_plan(inner.x,b,context);
  } else if(by && y.f==boolean.Not && context->head(y.x,&inner) && inner.f==boolean.Not) {
    p->kind=ORDER_DNE_RIGHT;p->first=formula_order_plan(a,inner.x,context);
  } else if(ax && by && x.f==y.f && (x.f==quantifiers.All || x.f==quantifiers.Exists)) {
    p->kind=ORDER_QUANT;p->first=formula_order_plan(x.x,y.x,context);
  } else if(ax && by && x.f==boolean.Not && y.f==boolean.Not) {
    p->kind=ORDER_NOT;p->first=formula_order_plan(y.x,x.x,context);
  } else if(ax && by && x.f==y.f && x.f==boolean.Impl) {
    p->kind=ORDER_MAP;
    p->first=formula_order_plan(y.x,x.x,context);
    if(p->first)p->second=formula_order_plan(x.y,y.y,context);
    if(!p->second)return false;
  } else if(by && y.f==boolean.And) {
    p->kind=ORDER_BOTH;
    p->first=formula_order_plan(a,y.x,context);
    if(p->first)p->second=formula_order_plan(a,y.y,context);
    if(!p->second)return false;
  } else if(ax && x.f==boolean.Or) {
    p->kind=ORDER_EITHER;
    p->first=formula_order_plan(x.x,b,context);
    if(p->first)p->second=formula_order_plan(x.y,b,context);
    if(!p->second)return false;
  } else if(by && y.f==boolean.Or) {
    p->kind=ORDER_OR_LEFT;p->first=formula_order_plan(a,y.x,context);
    if(!p->first){p->kind=ORDER_OR_RIGHT;p->first=formula_order_plan(a,y.y,context);}
  } else if(ax && x.f==boolean.And) {
    p->kind=ORDER_LEFT;p->first=formula_order_plan(x.x,b,context);
    if(!p->first){p->kind=ORDER_RIGHT;p->first=formula_order_plan(x.y,b,context);}
  }
  if(!p->first)return false;
  return true;
}
static Theorem formula_order_derive(FormulaOrder *p,OrderContext *context);
static Theorem formula_order_prove(FormulaOrder *p,OrderContext *context) {
  if(!p->proof)p->proof=formula_order_derive(p,context);
  return p->proof;
}
static Theorem schema_instance(Symbol formula,size_t n,const Symbol *formal,const Symbol *actual) {
  BooleanLemma *lemma=NULL;
  require(boolean_lemma_acquire(formula,n,formal,BOOLEAN_DEFAULT_BUDGET,&lemma)==BOOLEAN_PROVED,
          "structural order Boolean schema");
  Theorem result=boolean_lemma_apply(lemma,n,actual);
  boolean_lemma_release(lemma);return result;
}
static Theorem map_schema(Symbol op,const Symbol *actual) {
  Symbol v[]={unary(boolean.P0,X),unary(boolean.P1,X),unary(boolean.P0,Y),unary(boolean.P1,Y)};
  Symbol premise=term(boolean.And,term(boolean.Impl,v[0],v[1]),term(boolean.Impl,v[2],v[3]));
  Symbol a=term(op,op==boolean.Impl?v[1]:v[0],v[2]);
  Symbol b=term(op,op==boolean.Impl?v[0]:v[1],v[3]);
  return schema_instance(term(boolean.Impl,premise,term(boolean.Impl,a,b)),4,v,actual);
}
static Theorem and_schema(const Symbol *v) {return map_schema(boolean.And,v);}
static Theorem or_schema(const Symbol *v) {return map_schema(boolean.Or,v);}
static Theorem implies_schema(const Symbol *v) {return map_schema(boolean.Impl,v);}
static Theorem either_schema(Symbol a,Symbol b,Symbol c) {
  Symbol actual[]={a,b,c},atoms[]={unary(boolean.P0,X),unary(boolean.P1,X),Y};
  a=atoms[0];b=atoms[1];c=atoms[2];
  Symbol premise=term(boolean.And,term(boolean.Impl,a,c),term(boolean.Impl,b,c));
  return schema_instance(term(boolean.Impl,premise,term(boolean.Impl,term(boolean.Or,a,b),c)),3,atoms,actual);
}
/* Carry order premises as checked applications all the way through a
 * connective. The formal a&b and c&d absorb the supplied a<=b, c<=d facts;
 * no conversion to implications and back is needed for each syntax node. */
static Theorem map_order(Symbol op,const Symbol *v) {
  Symbol ab=term(boolean.And,v[0],v[1]),cd=term(boolean.And,v[2],v[3]);
  Symbol source=op==boolean.Impl?term(op,v[1],cd):term(op,ab,cd);
  Symbol target=op==boolean.Impl?term(op,ab,v[3]):term(op,v[1],v[3]);
  return proof_as_application(boolean_equation(source,term(boolean.And,source,target),4,v),
                              boolean.And,source,target);
}
static Theorem and_order(const Symbol *v) {return map_order(boolean.And,v);}
static Theorem or_order(const Symbol *v) {return map_order(boolean.Or,v);}
static Theorem implies_order(const Symbol *v) {return map_order(boolean.Impl,v);}
static Theorem either_order(Symbol a,Symbol b,Symbol c) {
  Symbol v[]={a,b,c},source=term(boolean.Or,term(boolean.And,a,c),term(boolean.And,b,c));
  return proof_as_application(boolean_equation(source,term(boolean.And,source,c),3,v),boolean.And,source,c);
}
static Theorem direct_order_map(FormulaOrder *p,Symbol op,Theorem first,Theorem second) {
  Symbol args[]={p->first->a,p->first->b,p->second->a,p->second->b};
  Theorem facts[]={first,second},result;
  if(p->kind==ORDER_EITHER) {
    static const ProofRecipe r={.name="formula order direct cases.v1",.arity=3,.derive=either_order};
    Symbol values[]={args[0],args[2],args[1]};result=proof_recipe_apply_facts(&r,values,2,facts);
  } else {
    static const ProofRecipe r[]={
      {.name="formula order direct conjunction.v1",.arity=4,.derive_many=and_order},
      {.name="formula order direct disjunction.v1",.arity=4,.derive_many=or_order},
      {.name="formula order direct implication.v1",.arity=4,.derive_many=implies_order}};
    result=proof_recipe_apply_facts(r+(op==boolean.And?0:op==boolean.Or?1:2),args,2,facts);
  }
  ThmBody h=*get_thm(result);
  /* Coincident concrete operands can also reduce the requested target.
   * In that case keep the exact-shape derivation below. */
  return h.out==p->a && h.x==p->a && h.y==p->b?result:0;
}
static Theorem formula_order_derive(FormulaOrder *p,OrderContext *context) {
  if(p->kind==ORDER_PROJECTION)return projection_prove(p->projection,p->b,context->head);
  if(p->kind==ORDER_SAME)
    return proof_as_application(proof_symm(bool_and_idempotent(p->a)),boolean.And,p->a,p->b);
  Theorem first=formula_order_prove(p->first,context);
  ThmBody x={0};context->head(p->a,&x);
  switch(p->kind) {
  case ORDER_QUANT:return meet_quantifier_mono(first,x.f==quantifiers.Exists);
  case ORDER_LEFT:case ORDER_RIGHT:
    return meet_chain(meet_projection(x.x,x.y,p->kind==ORDER_RIGHT),first);
  case ORDER_BOTH:return meet_conjoin(first,formula_order_prove(p->second,context));
  case ORDER_OR_LEFT:case ORDER_OR_RIGHT: {
    ThmBody y;context->head(p->b,&y);
    return meet_chain(first,meet_from_implication(bool_or_intro(y.x,y.y,p->kind==ORDER_OR_RIGHT)));
  }
  case ORDER_EITHER:
  case ORDER_MAP: {
    Theorem second=formula_order_prove(p->second,context);
    Theorem direct=direct_order_map(p,x.f,first,second);
    if(direct)return direct;
    Symbol atoms[]={p->first->a,p->first->b,p->second->a,p->second->b};
    Theorem l=bool_implies_intro(atoms[0],atoms[1],proof_equation_symm(first));
    Theorem r=bool_implies_intro(atoms[2],atoms[3],proof_equation_symm(second));
    Symbol premise=term(boolean.And,term(boolean.Impl,atoms[0],atoms[1]),term(boolean.Impl,atoms[2],atoms[3]));
    /* Prove the fixed schema on distinct formal parameters. Searching with
     * concrete atoms can accidentally hide a connective when one argument
     * contains another, or coincides with the resulting whole formula. */
    Theorem law;
    if(p->kind==ORDER_EITHER) {
      static const ProofRecipe recipe={.name="formula order disjunction elimination.v1",.arity=3,.equation=true,.derive=either_schema};
      law=proof_recipe_apply(&recipe,atoms[0],atoms[2],atoms[1]);
    } else {
      static const ProofRecipe recipes[]={
        {.name="formula order conjunction map.v1",.arity=4,.equation=true,.derive_many=and_schema},
        {.name="formula order disjunction map.v1",.arity=4,.equation=true,.derive_many=or_schema},
        {.name="formula order implication map.v1",.arity=4,.equation=true,.derive_many=implies_schema}};
      law=proof_recipe_apply_many(recipes+(x.f==boolean.And?0:x.f==boolean.Or?1:2),atoms);
    }
    law=proof_as_application(law,boolean.Impl,premise,term(boolean.Impl,p->a,p->b));
    Theorem facts=proof_trans(proof_symm(bool_and_idempotent(boolean.True)),
      proof_congruence(boolean.And,proof_equation(l),proof_equation(r)));
    Theorem conclusion=bool_apply_implication(law,facts);
    return meet_from_implication(proof_as_application(conclusion,boolean.Impl,p->a,p->b));
  }
  case ORDER_NOT: {
    Theorem imp=bool_implies_intro(p->first->a,p->first->b,proof_equation_symm(first));
    imp=proof_trans(proof_equation(imp),bool_implies_contrapositive(p->first->a,p->first->b));
    return meet_from_implication(proof_as_application(imp,boolean.Impl,p->a,p->b));
  }
  case ORDER_DNE_LEFT: {
    Theorem involution=proof_equation_symm(proof_instantiate(boolean.involution,p->first->a,Y));
    Theorem t=proof_trans(involution,proof_equation(first));
    t=proof_trans(t,proof_congruence(boolean.And,proof_symm(involution),proof_refl(p->b)));
    return proof_as_application(t,boolean.And,p->a,p->b);
  }
  case ORDER_DNE_RIGHT:
    return meet_rewrite(first,proof_equation(proof_instantiate(boolean.involution,p->first->b,Y)));
  default:require(false,"structural formula order");return 0;
  }
}
/* Normalize only the logical skeleton, including binder bodies. Atomic
 * predicate/object definitions are never opened. Each signed DAG node gets
 * one checked equality, shared throughout this attempted consequence. */
static Theorem formula_nnf(Symbol s,bool negative,WalkMemo *positive,WalkMemo *negated,OrderContext *context) {
  WalkMemo *memo=negative?negated:positive;
  Theorem found=walk_entry(memo,s)->value;if(found)return found;
  if(!context->remaining || context->depth>=context->max_depth)return 0;
  --context->remaining;++context->depth;
  ThmBody h={0};bool head=context->head(s,&h);
  Theorem result=0;
  if(head && h.f==boolean.Not) {
    Theorem child=formula_nnf(h.x,!negative,positive,negated,context);
    if(!child)return 0;
    result=negative?proof_trans(proof_equation_symm(proof_instantiate(boolean.involution,h.x,Y)),child):child;
  } else if(head && (h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl)) {
    Symbol op=h.f==boolean.Impl?boolean.Or:h.f;
    if(negative)op=op==boolean.And?boolean.Or:boolean.And;
    bool na=h.f==boolean.Impl?!negative:negative;
    Theorem first=formula_nnf(h.x,na,positive,negated,context);
    Theorem second=h.x==h.y && na==negative?first:formula_nnf(h.y,negative,positive,negated,context);
    if(!first || !second)return 0;
    Theorem law;
    if(h.f==boolean.Impl) {
      law=proof_expand_once(boolean.Impl,h.x,h.y);
      if(negative) {
        law=proof_diagonal_congruence(boolean.Not,law);
        law=proof_trans(law,bool_not_or(neg(h.x),h.y));
        law=proof_trans(law,proof_congruence(boolean.And,
          proof_equation_symm(proof_instantiate(boolean.involution,h.x,Y)),proof_refl(neg(h.y))));
      }
    } else law=negative?(h.f==boolean.And?bool_not_and(h.x,h.y):bool_not_or(h.x,h.y)):proof_refl(s);
    result=proof_trans(law,proof_congruence(op,first,second));
  } else if(head && (h.f==quantifiers.All || h.f==quantifiers.Exists)) {
    Symbol op=h.f;
    Theorem law=proof_refl(s);
    if(negative) {
      op=h.f==quantifiers.All?quantifiers.Exists:quantifiers.All;
      if(h.f==quantifiers.All)law=negative_universal(s);
      else {
        law=quant_all_definition(neg(h.x));
        Theorem twice=proof_equation_symm(proof_instantiate(boolean.involution,h.x,Y));
        law=proof_trans(law,proof_diagonal_congruence(boolean.Not,proof_diagonal_congruence(quantifiers.Exists,twice)));
        law=proof_symm(law);
      }
    }
    Theorem child=formula_nnf(h.x,negative,positive,negated,context);
    if(!child)return 0;
    result=proof_trans(law,proof_diagonal_congruence(op,child));
  } else result=proof_refl(negative?neg(s):s);
  --context->depth;
  walk_entry(memo,s)->value=result;
  return result;
}

Theorem tptp_formula_order(Symbol a,Symbol b,TptpFormulaHead head,size_t budget,unsigned depth) {
  require(head && budget && depth,"formula order options");
  ScratchMark mark=theory_scratch_mark();
  OrderContext context={.head=head,.remaining=budget,.max_depth=depth};
  FormulaOrder *plan=formula_order_plan(a,b,&context);
  Theorem left=0,right=0,result=0;
  if(!plan) {
    formula_order_free(&context);
    context.remaining=budget;context.depth=0;
    WalkMemo positive={0},negative={0};
    left=formula_nnf(a,false,&positive,&negative,&context);
    if(left)right=formula_nnf(b,false,&positive,&negative,&context);
    free(positive.entries);free(negative.entries);
    context.remaining=budget;context.depth=0;
    if(right)plan=formula_order_plan(get_thm(left)->f,get_thm(right)->f,&context);
  }
  if(plan) {
    result=formula_order_prove(plan,&context);
    if(left) {
      Theorem equation=proof_trans(left,proof_equation(result));
      equation=proof_trans(equation,proof_congruence(boolean.And,proof_symm(left),proof_symm(right)));
      result=proof_as_application(equation,boolean.And,a,b);
    }
    ThmBody h=*get_thm(result);
    require(h.out==a && h.f==boolean.And && h.x==a && h.y==b,"structural formula order endpoints");
  }
  formula_order_free(&context);
  if(!result){theory_scratch_reset(mark);return 0;}
  return theory_scratch_return(mark,result);
}
