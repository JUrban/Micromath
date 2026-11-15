#include "linear-normalize.h"
#include "definitions/numerals.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include <stdlib.h>

/* A branch carries value=add(left.value,right.value) as a kernel theorem.
 * Its original definition need not describe the current children. */
typedef struct Node {
  struct Node *left,*right,*allocated;
  size_t variable,minimum;Symbol value;Theorem application;LinearNumber coefficient;bool deferred;
} Node;
/* equality relates the input expression to node->value. */
typedef struct { Node *node;Theorem equality; } Normal;
/* With both parts present, application represents their sum and equality
 * keeps the original root. With one part, equality selects that part. */
typedef struct { Node *head,*tail;Theorem equality,application; } Extracted;
struct LinearNormalizer {
  LinearArithmetic arithmetic;
  Symbol add,mul,sub,div,neg,inv,to,numeral_neg;
  Symbol *variables;Theorem *identities;size_t count;
  size_t *variable_index,index_capacity;
  Node *allocated;
  bool defer_constants;
};
static LinearNormalizer *active;
static size_t variable_bucket(Symbol s,size_t mask) {
  s^=s>>30;s*=UINT64_C(0xbf58476d1ce4e5b9);s^=s>>27;return (size_t)s&mask;
}
static size_t variable_index(LinearNormalizer *n,Symbol value) {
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
/* Arithmetic helpers sometimes expose a definitionally equal expanded
 * source. Align it before rewriting, just as chain does for equalities. */
static Theorem rewrite(Theorem app,Theorem a,Theorem b) {
  ThmBody h=*get_thm(app);
  if (h.x!=get_thm(a)->out) a=chain(fol_equal(h.x,get_thm(a)->out),a);
  if (h.y!=get_thm(b)->out) b=chain(fol_equal(h.y,get_thm(b)->out),b);
  return proof_rewrite_arguments(app,a,b);
}
static Theorem equation(LinearNormalizer *n,const char *name,Symbol x,Symbol y) {
  return n->arithmetic.equation(n->arithmetic.data,name,x,y);
}
static Theorem assoc(LinearNormalizer *n,Symbol a,Symbol b,Symbol c) { return equation(n,"add-assoc",term(boolean.Pair,a,b),c); }
static Theorem comm(LinearNormalizer *n,Symbol a,Symbol b) { return equation(n,"add-comm",a,b); }
static Theorem mulcomm(LinearNormalizer *n,Symbol a,Symbol b) { return equation(n,"mul-comm",a,b); }
static Node *allocate(LinearNormalizer *n) {
  Node *p=calloc(1,sizeof(*p));theory_require(p!=NULL,"linear expression node");p->allocated=n->allocated;n->allocated=p;return p;
}
static bool zero(Node *a) { return a && !a->left && !a->deferred && a->coefficient.numerator==boolean.False; }
static bool one(LinearNumber q) { return q.numerator==boolean.True && q.denominator==boolean.True; }
static Symbol number(LinearNormalizer *n,LinearNumber q) { return n->arithmetic.value(n->arithmetic.data,q); }
/* Coefficients remain signed numbers, but term syntax keeps the sign outside
 * the monomial: -x and -(2*x), never (-1)*x or (-2)*x. */
static bool magnitude(LinearNormalizer *n,LinearNumber q,LinearNumber *positive) {
  *positive=q;Theorem d=theory_node(q.numerator).definition;
  if (d && get_thm(d)->f==n->numeral_neg) { positive->numerator=get_thm(d)->x;return true; }
  return false;
}
static LinearNumber opposite_number(LinearNormalizer *n,LinearNumber q) {
  LinearNumber positive;
  if (magnitude(n,q,&positive)) return positive;
  if (q.numerator!=boolean.False) q.numerator=unary(n->numeral_neg,q.numerator);
  return q;
}
static Theorem cancel_pair(LinearNormalizer *n,Symbol a,Symbol b) {
  Theorem d=theory_node(b).definition;
  if (d && get_thm(d)->f==n->neg && get_thm(d)->x==a) return equation(n,"add-neg",a,a);
  d=theory_node(a).definition;
  if (d && get_thm(d)->f==n->neg && get_thm(d)->x==b)
    return chain(comm(n,a,b),equation(n,"add-neg",b,b));
  return 0;
}
static Node *leaf(LinearNormalizer *n,size_t v,LinearNumber q) {
  Node *p=allocate(n);if (q.numerator==boolean.False) { v=SIZE_MAX;q.denominator=boolean.True; }
  p->variable=p->minimum=v;p->coefficient=q;
  if (v==SIZE_MAX) p->value=number(n,q);
  else {
    LinearNumber positive;bool negative=magnitude(n,q,&positive);
    p->value=one(positive)?n->variables[v]:term(n->mul,number(n,positive),n->variables[v]);
    if (negative) p->value=unary(n->neg,p->value);
  }
  return p;
}
static Node *deferred_constant(LinearNormalizer *n,Symbol value) {
  Node *p=allocate(n);p->variable=p->minimum=SIZE_MAX;p->value=value;p->deferred=true;return p;
}
static Node *branch(LinearNormalizer *n,Node *a,Node *b) {
  Node *p=allocate(n);p->left=a;p->right=b;p->minimum=a->minimum<b->minimum?a->minimum:b->minimum;
  p->application=proof_app(n->add,a->value,b->value);p->value=get_thm(p->application)->out;return p;
}
Theorem linear_identity(LinearNormalizer *n,Symbol value) {
  size_t i=variable_index(n,value);if (i!=SIZE_MAX) {
    if (!n->identities[i]) {
      Theorem d=proof_equation(theory_node(value).definition);Symbol body=get_thm(d)->f;
      ThmBody h=body==n->to?(ThmBody){body,n->to,X,X}:*get_thm(theory_node(body).definition);
      theory_require(h.f==n->to,"numeric input variable normalizes its projection");
      Theorem t=proof_diagonal_congruence(n->to,d);
      t=chain(t,equation(n,"normalize-idempotent",h.x,h.x));
      t=chain(t,proof_symm(d));n->identities[i]=theory_retain(t);
    }
    return n->identities[i];
  }
  Theorem d=theory_node(value).definition;
  if (d) {
    ThmBody h=*get_thm(d);
    if (h.f==n->to) return equation(n,"normalize-idempotent",h.x,h.x);
    if (h.f==n->add || h.f==n->mul || h.f==n->sub || (n->div && h.f==n->div) || h.f==n->neg || (n->inv && h.f==n->inv))
      return n->arithmetic.normalized(n->arithmetic.data,h.f,h.x,h.y);
  }
  return n->arithmetic.number_normalized(n->arithmetic.data,(LinearNumber){value,boolean.True});
}
static Theorem addzero(LinearNormalizer *n,Node *a) {
  return chain(equation(n,"add-zero",a->value,a->value),linear_identity(n,a->value));
}
static Normal normalize(LinearNormalizer *,Symbol);
static Normal join(LinearNormalizer *n,Node *a,Node *b) {
  if (zero(b)) return (Normal){a,addzero(n,a)};
  if (zero(a)) return (Normal){b,chain(comm(n,a->value,b->value),addzero(n,b))};
  if (!a->left && !b->left && a->variable==SIZE_MAX && b->variable==SIZE_MAX) {
    Theorem cancelled=cancel_pair(n,a->value,b->value);
    if (cancelled) return (Normal){leaf(n,SIZE_MAX,(LinearNumber){boolean.False,boolean.True}),cancelled};
    if (n->defer_constants) {
      Symbol value=term(n->add,a->value,b->value);
      if (n->arithmetic.constant_is_zero && n->arithmetic.constant_is_zero(n->arithmetic.data,value)) {
        n->defer_constants=false;Normal out=normalize(n,value);n->defer_constants=true;
        theory_require(zero(out.node),"checked constant cancellation");return out;
      }
      Node *p=deferred_constant(n,value);return (Normal){p,proof_refl(p->value)};
    }
    LinearNumber q;Theorem t=n->arithmetic.add_numbers(n->arithmetic.data,a->coefficient,b->coefficient,&q);
    return (Normal){leaf(n,SIZE_MAX,q),t};
  }
  Node *p=branch(n,a,b);return (Normal){p,proof_refl(p->value)};
}
/* Keep a sum's output node and its checked representation together. The
 * kernel definition may describe an earlier shape; never use it as the
 * representation of a rearranged Node. Only simplifying to a leaf needs an
 * ordinary equality here. */
static Normal join_application(LinearNormalizer *n,Theorem app,Node *a,Node *b) {
  ThmBody h=*get_thm(app);
  theory_require(h.f==n->add && h.x==a->value && h.y==b->value,"linear sum representation");
  if (zero(a) || zero(b) || (!a->left && !b->left && a->variable==SIZE_MAX && b->variable==SIZE_MAX)) {
    Normal out=join(n,a,b);out.equality=chain(proof_equation(app),out.equality);return out;
  }
  Node *p=allocate(n);p->left=a;p->right=b;p->minimum=a->minimum<b->minimum?a->minimum:b->minimum;
  p->value=h.out;p->application=app;return (Normal){p,proof_refl(h.out)};
}
/* Materialize the canonical syntax once, at the public polynomial boundary. */
static Theorem materialize(LinearNormalizer *n,Node *p) {
  if (!p->left) return proof_refl(p->value);
  Theorem a=materialize(n,p->left),b=materialize(n,p->right);
  return proof_equation(rewrite(p->application,a,b));
}
static Theorem multiply_one(LinearNormalizer *n,Symbol v) {
  Theorem t=chain(mulcomm(n,boolean.True,v),equation(n,"mul-one",v,v));
  return chain(t,linear_identity(n,v));
}
static Theorem leaf_expanded(LinearNormalizer *n,Node *p) {
  theory_require(!p->left && p->variable!=SIZE_MAX,"symbolic monomial");
  LinearNumber positive;
  if (!magnitude(n,p->coefficient,&positive))
    return one(p->coefficient)?proof_symm(multiply_one(n,p->value)):proof_refl(p->value);
  Symbol x=n->variables[p->variable],q=number(n,positive);
  Theorem t=one(positive)?proof_diagonal_congruence(n->neg,proof_symm(multiply_one(n,x))):proof_refl(p->value);
  t=chain(t,n->arithmetic.negative_factor(n->arithmetic.data,q,x));
  LinearNumber ignored;Theorem coefficient=n->arithmetic.negate_number(n->arithmetic.data,positive,&ignored);
  return chain(t,proof_congruence(n->mul,coefficient,proof_refl(x)));
}
static Theorem raw_negate_add(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;LinearNormalizer *n=active;
  return proof_as_application(equation(n,"neg-add",a,b),op,unary(n->neg,a),unary(n->neg,b));
}
static Theorem raw_distribute(Symbol op,Symbol factor,Symbol a,Symbol b) {
  LinearNormalizer *n=active;
  return proof_as_application(equation(n,"distributive",term(boolean.Pair,factor,a),b),
                              op,term(n->mul,factor,a),term(n->mul,factor,b));
}
static Normal negate(LinearNormalizer *n,Node *p) {
  if (n->defer_constants && p->minimum==SIZE_MAX && !zero(p)) {
    Theorem d=theory_node(p->value).definition;
    if (d && get_thm(d)->f==n->neg) {
      Symbol v=get_thm(d)->x;
      Theorem t=chain(equation(n,"neg-involution",v,v),linear_identity(n,v));
      return (Normal){deferred_constant(n,v),t};
    }
    Node *out=deferred_constant(n,unary(n->neg,p->value));return (Normal){out,proof_refl(out->value)};
  }
  if (p->left) {
    active=n;
    const ProofRecipe recipe={.name="linear raw negated sum.v1",.arity=2,.parameter=n->add,.derive_for=raw_negate_add};
    Symbol args[]={p->left->value,p->right->value};
    Theorem t=proof_recipe_apply_facts(&recipe,args,1,&p->application);
    Normal a=negate(n,p->left),b=negate(n,p->right);
    return join_application(n,rewrite(t,a.equality,b.equality),a.node,b.node);
  }
  if (p->variable==SIZE_MAX) {
    LinearNumber q;Theorem t=n->arithmetic.negate_number(n->arithmetic.data,p->coefficient,&q);
    return (Normal){leaf(n,SIZE_MAX,q),t};
  }
  Node *out=leaf(n,p->variable,opposite_number(n,p->coefficient));
  LinearNumber positive;
  if (!magnitude(n,p->coefficient,&positive)) return (Normal){out,proof_refl(out->value)};
  Theorem t=equation(n,"neg-involution",out->value,out->value);
  return (Normal){out,chain(t,linear_identity(n,out->value))};
}
static Normal product(LinearNormalizer *n,LinearNumber q,Node *p) {
  Symbol factor=number(n,q);
  if (q.numerator==boolean.False) {
    Theorem t=chain(mulcomm(n,boolean.False,p->value),equation(n,"mul-zero",p->value,p->value));
    return (Normal){leaf(n,SIZE_MAX,(LinearNumber){boolean.False,boolean.True}),t};
  }
  if (one(q)) return (Normal){p,multiply_one(n,p->value)};
  LinearNumber positive;
  if (magnitude(n,q,&positive)) {
    LinearNumber ignored;Theorem coefficient=n->arithmetic.negate_number(n->arithmetic.data,positive,&ignored);
    Theorem t=proof_congruence(n->mul,proof_symm(coefficient),proof_refl(p->value));
    t=chain(t,proof_symm(n->arithmetic.negative_factor(n->arithmetic.data,number(n,positive),p->value)));
    Normal multiplied=product(n,positive,p);
    t=chain(t,proof_diagonal_congruence(n->neg,multiplied.equality));
    Normal out=negate(n,multiplied.node);out.equality=chain(t,out.equality);return out;
  }
  if (n->defer_constants && p->minimum==SIZE_MAX && !zero(p)) {
    Node *out=deferred_constant(n,term(n->mul,factor,p->value));return (Normal){out,proof_refl(out->value)};
  }
  if (p->left) {
    active=n;
    const ProofRecipe recipe={.name="linear raw distributed sum.v1",.arity=3,.parameter=n->add,.derive_for=raw_distribute};
    Symbol args[]={factor,p->left->value,p->right->value};
    Theorem t=proof_recipe_apply_facts(&recipe,args,1,&p->application);
    Normal a=product(n,q,p->left),b=product(n,q,p->right);
    return join_application(n,rewrite(t,a.equality,b.equality),a.node,b.node);
  }
  /* A positive scalar times an unscaled variable already has its final
   * syntax. Do not expand x to 1*x just to evaluate q*1 and fold it again. */
  if (p->variable!=SIZE_MAX && one(p->coefficient)) {
    Node *out=leaf(n,p->variable,q);return (Normal){out,proof_refl(out->value)};
  }
  LinearNumber result;Theorem calculation=n->arithmetic.mul_numbers(n->arithmetic.data,q,p->coefficient,&result);
  if (p->variable==SIZE_MAX) return (Normal){leaf(n,SIZE_MAX,result),calculation};
  Symbol x=n->variables[p->variable],old=number(n,p->coefficient);
  Theorem t=proof_congruence(n->mul,proof_refl(factor),leaf_expanded(n,p));
  t=chain(t,proof_symm(equation(n,"mul-assoc",term(boolean.Pair,factor,old),x)));
  t=chain(t,proof_congruence(n->mul,calculation,proof_refl(x)));
  Node *out=leaf(n,p->variable,result);
  if (zero(out)) t=chain(t,chain(mulcomm(n,boolean.False,x),equation(n,"mul-zero",x,x)));
  else if (one(result)) t=chain(t,multiply_one(n,x));
  else { LinearNumber positive;if (magnitude(n,result,&positive)) t=chain(t,proof_symm(leaf_expanded(n,out))); }
  return (Normal){out,t};
}
static Normal normalize(LinearNormalizer *,Symbol);
static Normal exact_scalar(LinearNormalizer *n,Normal a) {
  if (!a.node->left && !a.node->deferred) return a;
  bool saved=n->defer_constants;n->defer_constants=false;
  Normal b=normalize(n,a.node->value);n->defer_constants=saved;
  b.equality=chain(a.equality,b.equality);return b;
}
static bool constant_input(LinearNormalizer *n,Symbol value) {
  if (variable_index(n,value)!=SIZE_MAX) return false;
  Theorem t=theory_node(value).definition;if (!t) return true;ThmBody d=*get_thm(t);
  if (d.f==n->neg || d.f==n->to || (n->inv && d.f==n->inv)) return constant_input(n,d.x);
  if (d.f==n->add || d.f==n->sub || d.f==n->mul || (n->div && d.f==n->div)) return constant_input(n,d.x) && constant_input(n,d.y);
  return true;
}
static Normal normalize_scalar(LinearNormalizer *n,Symbol value) {
  bool saved=n->defer_constants;n->defer_constants=false;Normal result=normalize(n,value);n->defer_constants=saved;return result;
}
static Normal normalize(LinearNormalizer *n,Symbol value) {
  size_t variable=variable_index(n,value);
  if (variable!=SIZE_MAX) return (Normal){leaf(n,variable,(LinearNumber){boolean.True,boolean.True}),proof_refl(value)};
  Theorem definition=theory_node(value).definition;ThmBody d=definition?*get_thm(definition):(ThmBody){0};
  if (d.f==n->add) {
    Normal a=normalize(n,d.x),b=normalize(n,d.y);
    return join_application(n,rewrite(definition,a.equality,b.equality),a.node,b.node);
  }
  if (d.f==n->mul) {
    Normal a,b,out;
    if (n->defer_constants) {
      bool left_scalar=constant_input(n,d.x);
      if (left_scalar && constant_input(n,d.y)) {
        a=normalize(n,d.x);b=normalize(n,d.y);
        Theorem t=proof_congruence(n->mul,a.equality,b.equality);
        if (!a.node->left && !a.node->deferred) out=product(n,a.node->coefficient,b.node);
        else if (!b.node->left && !b.node->deferred) {
          t=chain(t,mulcomm(n,a.node->value,b.node->value));out=product(n,b.node->coefficient,a.node);
        } else {
          Node *p=deferred_constant(n,term(n->mul,a.node->value,b.node->value));out=(Normal){p,proof_refl(p->value)};
        }
        out.equality=chain(t,out.equality);return out;
      }
      /* Evaluate a scalar exactly from its original syntax, avoiding a
       * deferred fraction followed immediately by a second evaluation. */
      if (left_scalar) { a=normalize_scalar(n,d.x);b=normalize(n,d.y); }
      else { a=normalize(n,d.x);b=normalize_scalar(n,d.y); }
    } else { a=normalize(n,d.x);b=normalize(n,d.y); }
    bool left_scalar=a.node->minimum==SIZE_MAX;
    if ((a.node->left || a.node->deferred) && b.node->minimum==SIZE_MAX && !b.node->left && !b.node->deferred) left_scalar=false;
    if (left_scalar) a=exact_scalar(n,a);
    else { theory_require(b.node->minimum==SIZE_MAX,"linear multiplication has a scalar factor");b=exact_scalar(n,b); }
    Theorem t=proof_congruence(n->mul,a.equality,b.equality);
    if (left_scalar) out=product(n,a.node->coefficient,b.node);
    else { t=chain(t,mulcomm(n,a.node->value,b.node->value));out=product(n,b.node->coefficient,a.node); }
    out.equality=chain(t,out.equality);return out;
  }
  if (n->div && d.f==n->div) {
    /* A fraction already in coefficient syntax needs no evaluation. Its
     * numeral/type facts are proved when arithmetic actually uses it. */
    LinearNumber q;
    if (n->arithmetic.read_number && n->arithmetic.read_number(n->arithmetic.data,value,&q) && number(n,q)==value)
      return (Normal){leaf(n,SIZE_MAX,q),proof_refl(value)};
    Normal a=normalize(n,d.x),b=normalize_scalar(n,d.y);
    theory_require(b.node->minimum==SIZE_MAX,"linear division has a scalar denominator");b=exact_scalar(n,b);
    LinearNumber inverse;Theorem inverted=n->arithmetic.inverse_number(n->arithmetic.data,b.node->coefficient,&inverse);
    Theorem t=proof_congruence(n->div,a.equality,b.equality);
    t=chain(t,n->arithmetic.open(n->arithmetic.data,n->div,a.node->value,b.node->value));
    t=chain(t,proof_congruence(n->mul,proof_refl(a.node->value),inverted));
    t=chain(t,mulcomm(n,a.node->value,number(n,inverse)));
    Normal out=product(n,inverse,a.node);out.equality=chain(t,out.equality);return out;
  }
  if (d.f==n->sub) {
    Theorem t=n->arithmetic.open(n->arithmetic.data,n->sub,d.x,d.y);Normal out=normalize(n,get_thm(t)->f);out.equality=chain(t,out.equality);return out;
  }
  if (d.f==n->neg) {
    Normal a=normalize(n,d.x);Theorem t=proof_diagonal_congruence(n->neg,a.equality);
    Normal out=negate(n,a.node);out.equality=chain(t,out.equality);return out;
  }
  /* Anything else must be a canonical integer numeral. Its validity is
   * subsequently proved by the numeral library, never inferred from syntax. */
  return (Normal){leaf(n,SIZE_MAX,(LinearNumber){value,boolean.True}),proof_refl(value)};
}
static Theorem exchange_derive(Symbol a,Symbol b,Symbol c) {
  LinearNormalizer *n=active;Theorem t=assoc(n,a,b,c);
  t=chain(t,proof_congruence(n->add,proof_refl(a),comm(n,b,c)));
  return chain(t,proof_symm(assoc(n,a,c,b)));
}
static Theorem exchange(LinearNormalizer *n,Symbol a,Symbol b,Symbol c) {
  active=n;const ProofRecipe recipe={.name=n->arithmetic.exchange_key,.arity=3,.equation=true,.derive=exchange_derive};
  return proof_recipe_apply(&recipe,a,b,c);
}
static Theorem shuffle_derive(const Symbol *a) {
  LinearNormalizer *n=active;Symbol ab=term(n->add,a[0],a[1]);
  Theorem t=proof_symm(assoc(n,ab,a[2],a[3]));
  t=chain(t,proof_congruence(n->add,exchange(n,a[0],a[1],a[2]),proof_refl(a[3])));
  return chain(t,assoc(n,term(n->add,a[0],a[2]),a[1],a[3]));
}
static Theorem raw_assoc(Symbol op,Symbol a,Symbol b,Symbol c) {
  return proof_as_application(assoc(active,a,b,c),op,a,term(op,b,c));
}
static Theorem raw_unassoc(Symbol op,Symbol a,Symbol b,Symbol c) {
  return proof_as_application(proof_symm(assoc(active,a,b,c)),op,term(op,a,b),c);
}
static Theorem raw_comm(Symbol op,Symbol a,Symbol b,Symbol c) {
  (void)c;return proof_as_application(comm(active,a,b),op,b,a);
}
static Theorem raw_exchange(Symbol op,Symbol a,Symbol b,Symbol c) {
  return proof_as_application(exchange_derive(a,b,c),op,term(op,a,c),b);
}
static Theorem raw_shuffle(const Symbol *a) {
  Symbol op=active->add;
  return proof_as_application(shuffle_derive(a),op,term(op,a[0],a[2]),term(op,a[1],a[3]));
}
enum { ASSOC, UNASSOC, COMM, EXCHANGE, SHUFFLE };
static Theorem rearrange(LinearNormalizer *n,unsigned kind,const Symbol *args,
                          Theorem parent,Theorem left,Theorem right) {
  static const ProofRecipe recipes[]={
    {.name="linear raw add association.v1",.arity=3,.derive_for=raw_assoc},
    {.name="linear raw add reverse association.v1",.arity=3,.derive_for=raw_unassoc},
    {.name="linear raw add commutation.v1",.arity=2,.derive_for=raw_comm},
    {.name="linear raw add exchange.v1",.arity=3,.derive_for=raw_exchange},
  };
  ProofRecipe recipe=kind==SHUFFLE ? (ProofRecipe){.name=n->arithmetic.shuffle_key,.arity=4,.derive_many=raw_shuffle} : recipes[kind];
  recipe.parameter=n->add;active=n;
  Theorem facts[3]={parent};size_t count=1;
  if (left) facts[count++]=left;
  if (right) facts[count++]=right;
  Theorem result=proof_recipe_apply_facts(&recipe,args,count,facts);
  theory_require(get_thm(result)->out==get_thm(parent)->out && get_thm(result)->f==n->add,
                 "rearrangement preserves sum output");
  return result;
}
static Theorem collect_derive(Symbol a,Symbol b,Symbol x) {
  LinearNormalizer *n=active;
  Theorem t=proof_congruence(n->add,mulcomm(n,a,x),mulcomm(n,b,x));
  t=chain(t,proof_symm(equation(n,"distributive",term(boolean.Pair,x,a),b)));
  return chain(t,mulcomm(n,x,term(n->add,a,b)));
}
static Theorem collect(LinearNormalizer *n,Symbol a,Symbol b,Symbol x) {
  active=n;const ProofRecipe recipe={.name=n->arithmetic.collect_key,.arity=3,.equation=true,.derive=collect_derive};
  return proof_recipe_apply(&recipe,a,b,x);
}
static Normal merge_heads(LinearNormalizer *n,Node *a,Node *b) {
  if (a->variable==SIZE_MAX) return join(n,a,b);
  theory_require(a->variable==b->variable,"collect same linear variable");
  Theorem cancelled=cancel_pair(n,a->value,b->value);
  if (cancelled) return (Normal){leaf(n,SIZE_MAX,(LinearNumber){boolean.False,boolean.True}),cancelled};
  Symbol x=n->variables[a->variable],qa=number(n,a->coefficient),qb=number(n,b->coefficient);
  Theorem t=proof_congruence(n->add,leaf_expanded(n,a),leaf_expanded(n,b));
  t=chain(t,collect(n,qa,qb,x));
  LinearNumber q;Theorem calculation=n->arithmetic.add_numbers(n->arithmetic.data,a->coefficient,b->coefficient,&q);
  t=chain(t,proof_congruence(n->mul,calculation,proof_refl(x)));
  Node *p=leaf(n,a->variable,q);
  if (zero(p)) t=chain(t,chain(mulcomm(n,boolean.False,x),equation(n,"mul-zero",x,x)));
  else if (one(q)) t=chain(t,multiply_one(n,x));
  else { LinearNumber positive;if (magnitude(n,q,&positive)) t=chain(t,proof_symm(leaf_expanded(n,p))); }
  return (Normal){p,t};
}
static Extracted extract(LinearNormalizer *n,Node *p,size_t variable) {
  if (p->minimum!=variable) return (Extracted){.tail=p,.equality=proof_refl(p->value)};
  if (!p->left) return (Extracted){.head=p,.equality=proof_refl(p->value)};
  Extracted a=extract(n,p->left,variable),b=extract(n,p->right,variable);
  Theorem t=rewrite(p->application,a.equality,b.equality);Node *head,*tail=NULL;
  if (!a.head && !b.head) {
    Normal rest=join_application(n,t,a.tail,b.tail);
    return (Extracted){.tail=rest.node,.equality=rest.equality};
  }
  if (a.head && b.head) {
    if (a.tail && b.tail) {
      Symbol args[]={a.head->value,a.tail->value,b.head->value,b.tail->value};
      t=rearrange(n,SHUFFLE,args,t,a.application,b.application);
    } else if (a.tail) {
      Symbol args[]={a.head->value,a.tail->value,b.head->value};
      t=rearrange(n,EXCHANGE,args,t,a.application,0);
    } else if (b.tail) {
      Symbol args[]={a.head->value,b.head->value,b.tail->value};
      t=rearrange(n,UNASSOC,args,t,0,b.application);
    }
    Normal merged=merge_heads(n,a.head,b.head);head=merged.node;
    if (a.tail && b.tail) {
      Normal rest=join(n,a.tail,b.tail);tail=rest.node;
      t=rewrite(t,merged.equality,rest.equality);
    } else {
      tail=a.tail?a.tail:b.tail;
      if (!tail) {
        Theorem equal=chain(proof_equation(t),merged.equality);
        if (zero(head) && variable!=SIZE_MAX) return (Extracted){.tail=head,.equality=equal};
        return (Extracted){.head=head,.equality=equal};
      }
      t=rewrite(t,merged.equality,proof_refl(tail->value));
    }
  } else if (a.head) {
    head=a.head;
    if (a.tail) {
      Symbol args[]={head->value,a.tail->value,b.tail->value};
      t=rearrange(n,ASSOC,args,t,a.application,0);
      Normal rest=join(n,a.tail,b.tail);tail=rest.node;
      t=rewrite(t,proof_refl(head->value),rest.equality);
    } else tail=b.tail;
  } else {
    theory_require(b.head!=NULL,"minimum variable occurs in a child");head=b.head;
    Symbol args[]={get_thm(t)->x,get_thm(t)->y};
    t=rearrange(n,COMM,args,t,0,0);
    if (b.tail) {
      Symbol args[]={head->value,b.tail->value,a.tail->value};
      t=rearrange(n,ASSOC,args,t,b.application,0);
      Normal rest=join(n,b.tail,a.tail);tail=rest.node;
      t=rewrite(t,proof_refl(head->value),rest.equality);
    } else tail=a.tail;
  }
  if (zero(head)) {
    Normal rest=join_application(n,t,head,tail);
    return (Extracted){.tail=rest.node,.equality=rest.equality};
  }
  return (Extracted){head,tail,proof_refl(p->value),t};
}
/* Collect a group's variables before its common scalar is introduced.
 * Nonzero coefficients remain monomials; constants stay unevaluated. */
static Normal collect_polynomial(LinearNormalizer *n,Node *p) {
  if (p->minimum==SIZE_MAX) return (Normal){p,proof_refl(p->value)};
  Extracted e=extract(n,p,p->minimum);
  if (!e.tail) return (Normal){e.head,e.equality};
  Normal rest=collect_polynomial(n,e.tail);
  if (!e.head) {rest.equality=chain(e.equality,rest.equality);return rest;}
  Theorem app=rewrite(e.application,proof_refl(e.head->value),rest.equality);
  Normal result=join_application(n,app,e.head,rest.node);
  result.equality=chain(e.equality,result.equality);return result;
}
Theorem linear_polynomial_expression(LinearNormalizer *n,Symbol expression) {
  theory_require(!n->allocated,"one linear normalization at a time");ScratchMark mark=theory_scratch_mark();n->defer_constants=true;
  Normal input=normalize(n,expression),result=collect_polynomial(n,input.node);
  Theorem t=chain(chain(input.equality,result.equality),materialize(n,result.node));n->defer_constants=false;
  while (n->allocated) { Node *p=n->allocated;n->allocated=p->allocated;free(p); }
  return theory_scratch_return(mark,t);
}
static Theorem collect_constant(LinearNormalizer *n,Symbol expression,LinearNumber *out) {
  theory_require(!n->allocated,"one linear normalization at a time");ScratchMark mark=theory_scratch_mark();
  Normal result=normalize(n,expression);
  while (result.node->minimum!=SIZE_MAX) {
    Extracted e=extract(n,result.node,result.node->minimum);
    theory_require(!e.head,"linear combination must cancel every variable");
    result.equality=chain(result.equality,e.equality);result.node=e.tail;
  }
  if (!n->defer_constants && result.node->left) {
    Extracted e=extract(n,result.node,SIZE_MAX);theory_require(e.head && !e.tail,"constant collection");
    result.equality=chain(result.equality,e.equality);result.node=e.head;
  }
  if (out) *out=result.node->coefficient;
  while (n->allocated) { Node *p=n->allocated;n->allocated=p->allocated;free(p); }
  return theory_scratch_return(mark,result.equality);
}
Theorem linear_constant(LinearNormalizer *n,Symbol expression,LinearNumber *out) {
  return collect_constant(n,expression,out);
}
Theorem linear_constant_expression(LinearNormalizer *n,Symbol expression) {
  n->defer_constants=true;Theorem t=collect_constant(n,expression,NULL);n->defer_constants=false;return t;
}
LinearNormalizer *linear_normalizer_begin(const LinearArithmetic *a) {
  LinearNormalizer *n=calloc(1,sizeof(*n));theory_require(n!=NULL,"linear normalizer");n->arithmetic=*a;
  n->add=a->add;n->mul=a->mul;n->sub=a->sub;n->div=a->div;
  n->neg=a->neg;n->inv=a->inv;n->to=a->to;n->numeral_neg=a->numeral_neg;
  n->count=lra_variable_count();n->variables=calloc(n->count?n->count:1,sizeof(*n->variables));n->identities=calloc(n->count?n->count:1,sizeof(*n->identities));
  theory_require(n->variables && n->identities,"linear variable identities");
  for (size_t i=0;i<n->count;++i) n->variables[i]=lra_variable(i).sort==LRA_REAL?lra_variable(i).s:UINT64_MAX;
  n->index_capacity=16;
  while (n->index_capacity/2<n->count) { theory_require(n->index_capacity<=SIZE_MAX/2,"linear variable map capacity");n->index_capacity*=2; }
  n->variable_index=calloc(n->index_capacity,sizeof(*n->variable_index));theory_require(n->variable_index!=NULL,"linear variable map");
  for (size_t i=0;i<n->count;++i) if (n->variables[i]!=UINT64_MAX) {
    size_t slot=variable_bucket(n->variables[i],n->index_capacity-1);
    while (n->variable_index[slot]) slot=(slot+1)&(n->index_capacity-1);
    n->variable_index[slot]=i+1;
  }
  return n;
}
void linear_normalizer_end(LinearNormalizer *n) {
  for (size_t i=0;i<n->count;++i) if (n->identities[i]) theory_release(n->identities[i]);
  free(n->variable_index);free(n->identities);free(n->variables);free(n);
}
