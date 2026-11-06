#include "lra-normalize.h"
#include "definitions/numerals.h"
#include "prover/rationals/theorems.h"
#include "prover/arithmetic/numerals.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include <stdlib.h>

typedef struct Node {
  struct Node *left,*right,*allocated;
  size_t variable,minimum;Symbol value;RationalNumber coefficient;
} Node;
typedef struct { Node *node;Theorem equality; } Normal;
typedef struct { Node *head,*tail;Theorem equality; } Extracted;
struct LraNormalizer {
  DefinitionState *definitions;RationalCalculator *calculator;NumeralProver *numbers;
  Symbol add,mul,sub,div,neg,inv,to,minus;
  Symbol *variables;Theorem *identities;size_t count;
  size_t *variable_index,index_capacity;
  Node *allocated;
  Theorem negative_one;
};
static LraNormalizer *active;
static size_t variable_bucket(Symbol s,size_t mask) {
  s^=s>>30;s*=UINT64_C(0xbf58476d1ce4e5b9);s^=s>>27;return (size_t)s&mask;
}
static size_t variable_index(LraNormalizer *n,Symbol value) {
  size_t i=variable_bucket(value,n->index_capacity-1);
  while (n->variable_index[i]) {
    size_t index=n->variable_index[i]-1;if (n->variables[index]==value) return index;
    i=(i+1)&(n->index_capacity-1);
  }
  return SIZE_MAX;
}
static Theorem chain(Theorem a,Theorem b) {
  if (get_thm(a)->f!=get_thm(b)->out) a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Theorem equation(LraNormalizer *n,const char *name,Symbol x,Symbol y) {
  return rational_equation(n->definitions,name,x,y);
}
static Theorem assoc(LraNormalizer *n,Symbol a,Symbol b,Symbol c) { return equation(n,"rat-add-assoc",term(boolean.Pair,a,b),c); }
static Theorem comm(LraNormalizer *n,Symbol a,Symbol b) { return equation(n,"rat-add-comm",a,b); }
static Theorem mulcomm(LraNormalizer *n,Symbol a,Symbol b) { return equation(n,"rat-mul-comm",a,b); }
static Node *allocate(LraNormalizer *n) {
  Node *p=calloc(1,sizeof(*p));theory_require(p!=NULL,"LRA linear node");p->allocated=n->allocated;n->allocated=p;return p;
}
static bool zero(Node *a) { return a && !a->left && a->coefficient.numerator==boolean.False; }
static bool one(RationalNumber q) { return q.numerator==boolean.True && q.denominator==boolean.True; }
static Symbol number(LraNormalizer *n,RationalNumber q) { return rational_number_value(n->calculator,q); }
static Node *leaf(LraNormalizer *n,size_t v,RationalNumber q) {
  Node *p=allocate(n);if (q.numerator==boolean.False) { v=SIZE_MAX;q.denominator=boolean.True; }
  p->variable=p->minimum=v;p->coefficient=q;
  p->value=v==SIZE_MAX?number(n,q):one(q)?n->variables[v]:term(n->mul,number(n,q),n->variables[v]);return p;
}
static Node *branch(LraNormalizer *n,Node *a,Node *b) {
  Node *p=allocate(n);p->left=a;p->right=b;p->minimum=a->minimum<b->minimum?a->minimum:b->minimum;
  p->value=term(n->add,a->value,b->value);return p;
}
Theorem lra_rational_identity(LraNormalizer *n,Symbol value) {
  size_t i=variable_index(n,value);if (i!=SIZE_MAX) {
    if (!n->identities[i]) {
      Theorem d=proof_equation(theory_node(value).definition);Symbol body=get_thm(d)->f;
      ThmBody h=*get_thm(theory_node(body).definition);theory_require(h.f==n->to,"LRA Real variable normalizes its projection");
      Theorem t=proof_diagonal_congruence(n->to,d);
      t=chain(t,equation(n,"to-rat-idempotent",h.x,h.x));
      t=chain(t,proof_symm(d));n->identities[i]=theory_retain(t);
    }
    return n->identities[i];
  }
  Theorem d=theory_node(value).definition;
  if (d) {
    ThmBody h=*get_thm(d);
    if (h.f==n->to) return equation(n,"to-rat-idempotent",h.x,h.x);
    if (h.f==n->add || h.f==n->mul || h.f==n->sub || h.f==n->div || h.f==n->neg || h.f==n->inv)
      return rational_operation_normalized(n->definitions,h.f,h.x,h.y);
  }
  return rational_number_normalized(n->calculator,(RationalNumber){value,boolean.True});
}
static Theorem addzero(LraNormalizer *n,Node *a) {
  return chain(equation(n,"rat-add-zero",a->value,a->value),lra_rational_identity(n,a->value));
}
static Normal join(LraNormalizer *n,Node *a,Node *b) {
  if (zero(b)) return (Normal){a,addzero(n,a)};
  if (zero(a)) return (Normal){b,chain(comm(n,a->value,b->value),addzero(n,b))};
  if (!a->left && !b->left && a->variable==SIZE_MAX && b->variable==SIZE_MAX) {
    RationalNumber q;Theorem t=rational_calculate_add(n->calculator,a->coefficient,b->coefficient,&q);
    return (Normal){leaf(n,SIZE_MAX,q),t};
  }
  Node *p=branch(n,a,b);return (Normal){p,proof_refl(p->value)};
}
static Theorem multiply_one(LraNormalizer *n,Symbol v) {
  Theorem t=chain(mulcomm(n,boolean.True,v),equation(n,"rat-mul-one",v,v));
  return chain(t,lra_rational_identity(n,v));
}
static Theorem leaf_expanded(LraNormalizer *n,Node *p) {
  theory_require(!p->left && p->variable!=SIZE_MAX,"symbolic monomial");
  return one(p->coefficient)?proof_symm(multiply_one(n,p->value)):proof_refl(p->value);
}
static Normal product(LraNormalizer *n,RationalNumber q,Node *p) {
  Symbol factor=number(n,q);
  if (q.numerator==boolean.False) {
    Theorem t=chain(mulcomm(n,boolean.False,p->value),equation(n,"rat-mul-zero",p->value,p->value));
    return (Normal){leaf(n,SIZE_MAX,(RationalNumber){boolean.False,boolean.True}),t};
  }
  if (one(q)) return (Normal){p,multiply_one(n,p->value)};
  if (p->left) {
    Theorem t=equation(n,"rat-distributive",term(boolean.Pair,factor,p->left->value),p->right->value);
    Normal a=product(n,q,p->left),b=product(n,q,p->right);
    t=chain(t,proof_congruence(n->add,a.equality,b.equality));
    Normal out=join(n,a.node,b.node);out.equality=chain(t,out.equality);return out;
  }
  RationalNumber result;Theorem calculation=rational_calculate_mul(n->calculator,q,p->coefficient,&result);
  if (p->variable==SIZE_MAX) return (Normal){leaf(n,SIZE_MAX,result),calculation};
  Symbol x=n->variables[p->variable],old=number(n,p->coefficient);
  Theorem t=proof_congruence(n->mul,proof_refl(factor),leaf_expanded(n,p));
  t=chain(t,proof_symm(equation(n,"rat-mul-assoc",term(boolean.Pair,factor,old),x)));
  t=chain(t,proof_congruence(n->mul,calculation,proof_refl(x)));
  Node *out=leaf(n,p->variable,result);
  if (zero(out)) t=chain(t,chain(mulcomm(n,boolean.False,x),equation(n,"rat-mul-zero",x,x)));
  else if (one(result)) t=chain(t,multiply_one(n,x));
  return (Normal){out,t};
}
static Theorem negative_as_product(LraNormalizer *n,Symbol v) {
  if (!n->negative_one) {
    Theorem integer=numeral_prove_to_int(n->numbers,boolean.True);
    Theorem t=proof_symm(proof_diagonal_congruence(n->neg,integer));
    t=chain(t,equation(n,"rat-neg-integer",boolean.True,boolean.True));n->negative_one=theory_retain(t);
  }
  Theorem t=proof_diagonal_congruence(n->neg,proof_symm(multiply_one(n,v)));
  t=chain(t,rational_negative_product(n->definitions,boolean.True,v));
  return chain(t,proof_congruence(n->mul,n->negative_one,proof_refl(v)));
}
static Normal normalize(LraNormalizer *n,Symbol value) {
  size_t variable=variable_index(n,value);
  if (variable!=SIZE_MAX) return (Normal){leaf(n,variable,(RationalNumber){boolean.True,boolean.True}),proof_refl(value)};
  Theorem definition=theory_node(value).definition;ThmBody d=definition?*get_thm(definition):(ThmBody){0};
  if (d.f==n->add) {
    Normal a=normalize(n,d.x),b=normalize(n,d.y);Theorem t=proof_congruence(n->add,a.equality,b.equality);
    Normal out=join(n,a.node,b.node);out.equality=chain(t,out.equality);return out;
  }
  if (d.f==n->mul) {
    Normal a=normalize(n,d.x),b=normalize(n,d.y);Theorem t=proof_congruence(n->mul,a.equality,b.equality);Normal out;
    if (!a.node->left && a.node->variable==SIZE_MAX) out=product(n,a.node->coefficient,b.node);
    else {
      theory_require(!b.node->left && b.node->variable==SIZE_MAX,"linear multiplication has a scalar factor");
      t=chain(t,mulcomm(n,a.node->value,b.node->value));out=product(n,b.node->coefficient,a.node);
    }
    out.equality=chain(t,out.equality);return out;
  }
  if (d.f==n->div) {
    Normal a=normalize(n,d.x),b=normalize(n,d.y);
    theory_require(!b.node->left && b.node->variable==SIZE_MAX,"linear division has a scalar denominator");
    RationalNumber inverse;Theorem inverted=rational_calculate_inverse(n->calculator,b.node->coefficient,&inverse);
    Theorem t=proof_congruence(n->div,a.equality,b.equality);
    t=chain(t,rational_open(n->definitions,n->div,a.node->value,b.node->value));
    t=chain(t,proof_congruence(n->mul,proof_refl(a.node->value),inverted));
    t=chain(t,mulcomm(n,a.node->value,number(n,inverse)));
    Normal out=product(n,inverse,a.node);out.equality=chain(t,out.equality);return out;
  }
  if (d.f==n->sub) {
    Theorem t=rational_open(n->definitions,n->sub,d.x,d.y);Normal out=normalize(n,get_thm(t)->f);out.equality=chain(t,out.equality);return out;
  }
  if (d.f==n->neg) {
    Normal a=normalize(n,d.x);Theorem t=proof_diagonal_congruence(n->neg,a.equality);
    t=chain(t,negative_as_product(n,a.node->value));
    Normal out=product(n,(RationalNumber){n->minus,boolean.True},a.node);out.equality=chain(t,out.equality);return out;
  }
  /* Anything else must be a canonical integer numeral. Its validity is
   * subsequently proved by the numeral library, never inferred from syntax. */
  return (Normal){leaf(n,SIZE_MAX,(RationalNumber){value,boolean.True}),proof_refl(value)};
}
static Theorem exchange_derive(Symbol a,Symbol b,Symbol c) {
  LraNormalizer *n=active;Theorem t=assoc(n,a,b,c);
  t=chain(t,proof_congruence(n->add,proof_refl(a),comm(n,b,c)));
  return chain(t,proof_symm(assoc(n,a,c,b)));
}
static Theorem exchange(LraNormalizer *n,Symbol a,Symbol b,Symbol c) {
  active=n;static const ProofRecipe recipe={.name="rational add exchange.v1",.arity=3,.equation=true,.derive=exchange_derive};
  return proof_recipe_apply(&recipe,a,b,c);
}
static Theorem shuffle_derive(const Symbol *a) {
  LraNormalizer *n=active;Symbol ab=term(n->add,a[0],a[1]);
  Theorem t=proof_symm(assoc(n,ab,a[2],a[3]));
  t=chain(t,proof_congruence(n->add,exchange(n,a[0],a[1],a[2]),proof_refl(a[3])));
  return chain(t,assoc(n,term(n->add,a[0],a[2]),a[1],a[3]));
}
static Theorem shuffle(LraNormalizer *n,Symbol a,Symbol b,Symbol c,Symbol d) {
  active=n;static const ProofRecipe recipe={.name="rational add shuffle.v1",.arity=4,.equation=true,.derive_many=shuffle_derive};
  Symbol args[]={a,b,c,d};return proof_recipe_apply_many(&recipe,args);
}
static Normal merge_heads(LraNormalizer *n,Node *a,Node *b) {
  if (a->variable==SIZE_MAX) return join(n,a,b);
  theory_require(a->variable==b->variable,"collect same linear variable");
  Symbol x=n->variables[a->variable],qa=number(n,a->coefficient),qb=number(n,b->coefficient);
  Theorem first=chain(leaf_expanded(n,a),mulcomm(n,qa,x)),second=chain(leaf_expanded(n,b),mulcomm(n,qb,x));
  Theorem t=proof_congruence(n->add,first,second);
  t=chain(t,proof_symm(equation(n,"rat-distributive",term(boolean.Pair,x,qa),qb)));
  RationalNumber q;Theorem calculation=rational_calculate_add(n->calculator,a->coefficient,b->coefficient,&q);
  t=chain(t,proof_congruence(n->mul,proof_refl(x),calculation));
  t=chain(t,mulcomm(n,x,number(n,q)));
  Node *p=leaf(n,a->variable,q);
  if (zero(p)) t=chain(t,chain(mulcomm(n,boolean.False,x),equation(n,"rat-mul-zero",x,x)));
  else if (one(q)) t=chain(t,multiply_one(n,x));
  return (Normal){p,t};
}
static Extracted extract(LraNormalizer *n,Node *p,size_t variable) {
  if (p->minimum!=variable) return (Extracted){NULL,p,proof_refl(p->value)};
  if (!p->left) return (Extracted){p,NULL,proof_refl(p->value)};
  Extracted a=extract(n,p->left,variable),b=extract(n,p->right,variable);
  Theorem t=proof_congruence(n->add,a.equality,b.equality);Node *head,*tail=NULL;
  if (!a.head && !b.head) {
    Normal rest=join(n,a.tail,b.tail);
    return (Extracted){NULL,rest.node,chain(t,rest.equality)};
  }
  if (a.head && b.head) {
    if (a.tail && b.tail) t=chain(t,shuffle(n,a.head->value,a.tail->value,b.head->value,b.tail->value));
    else if (a.tail) t=chain(t,exchange(n,a.head->value,a.tail->value,b.head->value));
    else if (b.tail) t=chain(t,proof_symm(assoc(n,a.head->value,b.head->value,b.tail->value)));
    Normal merged=merge_heads(n,a.head,b.head);head=merged.node;
    if (a.tail && b.tail) {
      Normal rest=join(n,a.tail,b.tail);tail=rest.node;
      t=chain(t,proof_congruence(n->add,merged.equality,rest.equality));
    } else {
      tail=a.tail?a.tail:b.tail;
      t=chain(t,tail?proof_congruence(n->add,merged.equality,proof_refl(tail->value)):merged.equality);
    }
  } else if (a.head) {
    head=a.head;
    if (a.tail) {
      t=chain(t,assoc(n,head->value,a.tail->value,b.tail->value));
      Normal rest=join(n,a.tail,b.tail);tail=rest.node;
      t=chain(t,proof_congruence(n->add,proof_refl(head->value),rest.equality));
    } else tail=b.tail;
  } else {
    theory_require(b.head!=NULL,"minimum variable occurs in a child");head=b.head;
    if (b.tail) {
      t=chain(t,comm(n,a.tail->value,term(n->add,head->value,b.tail->value)));
      t=chain(t,assoc(n,head->value,b.tail->value,a.tail->value));
      Normal rest=join(n,b.tail,a.tail);tail=rest.node;
      t=chain(t,proof_congruence(n->add,proof_refl(head->value),rest.equality));
    } else { tail=a.tail;t=chain(t,comm(n,tail->value,head->value)); }
  }
  /* Zero coefficients are discarded immediately, preserving the remaining
   * balanced tree instead of normalizing its unrelated variables again. */
  if (tail && zero(head)) {
    Normal rest=join(n,head,tail);t=chain(t,rest.equality);head=NULL;tail=rest.node;
  }
  if (!tail && zero(head) && variable!=SIZE_MAX) { tail=head;head=NULL; }
  return (Extracted){head,tail,t};
}
Theorem lra_linear_constant(LraNormalizer *n,Symbol expression,RationalNumber *out) {
  theory_require(!n->allocated,"one linear normalization at a time");ScratchMark mark=theory_scratch_mark();
  Normal result=normalize(n,expression);
  while (result.node->minimum!=SIZE_MAX) {
    Extracted e=extract(n,result.node,result.node->minimum);
    theory_require(!e.head,"linear combination must cancel every variable");
    result.equality=chain(result.equality,e.equality);result.node=e.tail;
  }
  if (result.node->left) {
    Extracted e=extract(n,result.node,SIZE_MAX);theory_require(e.head && !e.tail,"constant collection");
    result.equality=chain(result.equality,e.equality);result.node=e.head;
  }
  *out=result.node->coefficient;
  while (n->allocated) { Node *p=n->allocated;n->allocated=p->allocated;free(p); }
  return theory_scratch_return(mark,result.equality);
}
LraNormalizer *lra_normalizer_begin(DefinitionState *s) {
  LraNormalizer *n=calloc(1,sizeof(*n));theory_require(n!=NULL,"LRA normalizer");n->definitions=s;
  n->calculator=rational_calculator_begin(s);n->numbers=numeral_prover_begin(s);
  n->add=require_rational_add(s);n->mul=require_rational_mul(s);n->sub=require_rational_sub(s);n->div=require_rational_div(s);
  n->neg=require_rational_neg(s);n->inv=require_rational_inv(s);n->to=require_to_rat(s);n->minus=unary(require_integer_neg(s),boolean.True);
  n->count=lra_variable_count();n->variables=calloc(n->count?n->count:1,sizeof(*n->variables));n->identities=calloc(n->count?n->count:1,sizeof(*n->identities));
  theory_require(n->variables && n->identities,"LRA variable identities");
  for (size_t i=0;i<n->count;++i) n->variables[i]=lra_variable(i).sort==LRA_REAL?lra_variable(i).s:UINT64_MAX;
  n->index_capacity=16;
  while (n->index_capacity/2<n->count) { theory_require(n->index_capacity<=SIZE_MAX/2,"LRA variable map capacity");n->index_capacity*=2; }
  n->variable_index=calloc(n->index_capacity,sizeof(*n->variable_index));theory_require(n->variable_index!=NULL,"LRA variable map");
  for (size_t i=0;i<n->count;++i) if (n->variables[i]!=UINT64_MAX) {
    size_t slot=variable_bucket(n->variables[i],n->index_capacity-1);
    while (n->variable_index[slot]) slot=(slot+1)&(n->index_capacity-1);
    n->variable_index[slot]=i+1;
  }
  return n;
}
RationalCalculator *lra_normalizer_calculator(LraNormalizer *n) { return n->calculator; }
void lra_normalizer_end(LraNormalizer *n) {
  for (size_t i=0;i<n->count;++i) if (n->identities[i]) theory_release(n->identities[i]);
  if (n->negative_one) theory_release(n->negative_one);
  free(n->variable_index);free(n->identities);free(n->variables);rational_calculator_end(n->calculator);numeral_prover_end(n->numbers);free(n);
}
