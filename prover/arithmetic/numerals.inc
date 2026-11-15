#include "definitions/numerals.h"
/* Canonical radix blocks. rank r denotes radix square^r(two); constants 0/1
 * have rank -1. Comparing ranks never materializes a huge power of two. */
typedef struct NumeralNode NumeralNode;
struct NumeralNode {
  Symbol symbol;
  Theorem natural;
  Theorem positive,block_form;
  unsigned normal_requests;
  int rank;
  unsigned small;
  bool power;
  Symbol constructor;
  NumeralNode *high,*low,*radix,*next;
};
typedef struct { Symbol a,b;Theorem proof;unsigned op; } NumeralMemo;
enum { NUMERAL_MEMO_LIMIT=4096, NUMERAL_MEMO_CAPACITY=8192 };
enum { NUMERAL_MEMO_ADD, NUMERAL_MEMO_MUL, NUMERAL_MEMO_SHIFT };
struct NumeralProver {
  DefinitionState *definitions;
  Symbol add,mul,square;
  NumeralNode **table,*nodes,*zero,*one,*two;
  size_t capacity,count,root_capacity;
  Symbol *root_symbols;
  TheoryRoots *roots;
  Theorem small[16][16],products[16][16],one_successor,two_successor,one_normal,two_normal,one_plus_one;
  Theorem signed_small[2][33][33];
  struct { Symbol key;Theorem proof; } normals[256];
  unsigned normal_count;
  bool prepared,mul_prepared,cache_small,share_work,memo_active;
  NumeralMemo *memo;size_t memo_count;
  Symbol last_leq_small,last_leq_large;Theorem last_leq;
  NumeralProofStats stats;
};
/* Radix-specific identities keep the fixed multiplier out of every
 * instantiation. These are proved from ordinary integer algebra. */
static Theorem numeral_digi_zero_derive(Symbol f,Symbol h,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol r=definition_numeral_digicons_radix(state,f);
  Symbol product=term(require_integer_mul(state),h,r);
  Theorem t=opened(f,h,boolean.False);
  t=proof_trans(t,exact_arithmetic("int-add-zero-right",product,product));
  return proof_trans(t,known_integer_normalized(product));
}
static Theorem numeral_digi_zero(Symbol f,Symbol h) {
  ProofRecipe recipe={.name="numeral digiCons zero.v1",.arity=1,.equation=true,
    .derive_for=numeral_digi_zero_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,Y,Y);
}
static Theorem numeral_digi_normal_derive(Symbol f,Symbol h,Symbol l,Symbol unused) {
  (void)unused;
  Theorem d=opened(f,h,l);
  Theorem t=proof_trans(proof_congruence(to_int,d,d),known_integer_normalized(get_thm(d)->f));
  return proof_trans(t,proof_symm(d));
}
static Theorem numeral_digi_normal(Symbol f,Symbol h,Symbol l) {
  ProofRecipe recipe={.name="numeral digiCons normalized.v1",.arity=2,.equation=true,
    .derive_for=numeral_digi_normal_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,l,Y);
}
static Theorem numeral_digi_natural(NumeralProver *,NumeralNode *);
static Theorem numeral_digi_finish(NumeralProver *,NumeralNode *,NumeralNode *,NumeralNode *);
static Theorem numeral_digi_add_aligned(NumeralProver *,NumeralNode *,NumeralNode *);
static size_t numeral_hash(Symbol s) {
  s^=s>>30;s*=UINT64_C(0xbf58476d1ce4e5b9);s^=s>>27;
  return (size_t)(s^(s>>31));
}
/* Bounded sharing within one multiplication. No per-problem products survive
 * the call; only the small named tables are kept in the library. At capacity
 * stop inserting, so callers can safely borrow cached facts without copies. */
static size_t numeral_memo_slot(NumeralProver *p,unsigned op,Symbol a,Symbol b) {
  size_t i=numeral_hash(numeral_hash(a)^((uint64_t)numeral_hash(b)<<1)^op)&(NUMERAL_MEMO_CAPACITY-1);
  while (p->memo[i].proof && (p->memo[i].op!=op || p->memo[i].a!=a || p->memo[i].b!=b))
    i=(i+1)&(NUMERAL_MEMO_CAPACITY-1);
  return i;
}
static Theorem numeral_memo_get(NumeralProver *p,unsigned op,Symbol a,Symbol b) {
  if (!p->memo_active) return 0;
  Theorem t=p->memo[numeral_memo_slot(p,op,a,b)].proof;
  if (t) ++p->stats.work_hits;
  return t;
}
static void numeral_memo_put(NumeralProver *p,unsigned op,Symbol a,Symbol b,Theorem t) {
  if (!p->memo_active || p->memo_count==NUMERAL_MEMO_LIMIT) return;
  size_t i=numeral_memo_slot(p,op,a,b);if (p->memo[i].proof) return;
  p->memo[i]=(NumeralMemo){a,b,theory_retain(t),op};++p->memo_count;
  if (p->memo_count>p->stats.work_peak) p->stats.work_peak=p->memo_count;
}
static NumeralNode *numeral_lookup(NumeralProver *p,Symbol s) {
  if (!p->capacity) return NULL;
  size_t i=numeral_hash(s)&(p->capacity-1);
  while (p->table[i] && p->table[i]->symbol!=s) i=(i+1)&(p->capacity-1);
  return p->table[i];
}
static void numeral_insert(NumeralProver *p,NumeralNode *n) {
  if (p->count>=p->capacity/2) {
    size_t capacity=p->capacity?p->capacity*2:64;
    theory_require(capacity>p->capacity && capacity<=SIZE_MAX/sizeof(*p->table),"numeral table size");
    NumeralNode **table=calloc(capacity,sizeof(*table));theory_require(table!=NULL,"numeral table");
    for (NumeralNode *v=p->nodes;v;v=v->next) {
      size_t i=numeral_hash(v->symbol)&(capacity-1);
      while (table[i]) i=(i+1)&(capacity-1);
      table[i]=v;
    }
    free(p->table);p->table=table;p->capacity=capacity;
  }
  if (p->count==p->root_capacity) {
    size_t capacity=p->root_capacity?p->root_capacity*2:64;
    theory_require(capacity>p->root_capacity && capacity<=SIZE_MAX/sizeof(Symbol),"numeral roots size");
    Symbol *symbols=calloc(capacity,sizeof(*symbols));theory_require(symbols!=NULL,"numeral roots");
    if (p->count) memcpy(symbols,p->root_symbols,p->count*sizeof(*symbols));
    TheoryRoots *roots=theory_roots(symbols,capacity);
    if (p->roots) theory_roots_end(p->roots);
    free(p->root_symbols);p->roots=roots;p->root_symbols=symbols;p->root_capacity=capacity;
  }
  p->root_symbols[p->count++]=n->symbol;
  size_t i=numeral_hash(n->symbol)&(p->capacity-1);
  while (p->table[i]) i=(i+1)&(p->capacity-1);
  p->table[i]=n;n->next=p->nodes;p->nodes=n;
}
static NumeralNode *numeral_node(NumeralProver *p,Symbol s) {
  NumeralNode *found=numeral_lookup(p,s);if (found) return found;
  NumeralNode value={.symbol=s,.rank=-1};
  if (s==boolean.False || s==boolean.True) value.small=s==boolean.True;
  else if (s==sets.Two) {
    value.rank=0;value.small=2;value.power=true;
    value.high=p->one;value.low=p->zero;
  } else {
    Theorem d=theory_node(s).definition;
    theory_require(d!=0,"canonical numeral definition");ThmBody h=*get_thm(d);
    theory_require(h.f<s && h.x<s && h.y<s,"acyclic canonical numeral");
    Symbol radix=0;
    if (h.f!=p->square)
      radix=definition_numeral_digicons_radix(p->definitions,h.f);
    theory_require(h.f==p->square || radix,"canonical numeral operation");
    NumeralNode *a=numeral_node(p,h.x),*b=h.x==h.y?a:numeral_node(p,h.y);
    if (radix) {
      NumeralNode *r=numeral_node(p,radix);
      theory_require(r->power && a!=p->zero && a->rank<r->rank && b->rank<r->rank &&
                     !(a==p->one && b==p->zero),"canonical digiCons digits");
      value.rank=r->rank;value.high=a;value.low=b;value.radix=r;value.constructor=h.f;
      proof_recipes_add_constructor(h.f);
    } else if (h.f==p->square) {
      theory_require(a==b && a->power && a->rank<INT_MAX,"canonical squared radix");
      value.rank=a->rank+1;value.power=true;
      value.high=p->one;value.low=p->zero;
    }
    if (value.rank<2) {
      unsigned radix=value.rank?4:2;
      value.small=value.power?radix:value.high->small*radix+value.low->small;
    }
  }
  NumeralNode *n=malloc(sizeof(*n));theory_require(n!=NULL,"numeral node");*n=value;
  if (n->power) n->radix=n;
  numeral_insert(p,n);return n;
}
static int numeral_compare_nodes(const NumeralNode *a,const NumeralNode *b) {
  if (a==b) return 0;
  if (a->rank!=b->rank) return a->rank<b->rank?-1:1;
  if (a->rank<0) return a->small<b->small?-1:1;
  int high=numeral_compare_nodes(a->high,b->high);
  return high?high:numeral_compare_nodes(a->low,b->low);
}
int numeral_compare(NumeralProver *p,Symbol a,Symbol b) {
  theory_require(p!=NULL,"numeral comparison context");
  return numeral_compare_nodes(numeral_node(p,a),numeral_node(p,b));
}
static NumeralNode *numeral_compose(NumeralProver *p,NumeralNode *high,NumeralNode *radix,NumeralNode *low) {
  theory_require(radix->power && high->rank<radix->rank && low->rank<radix->rank,"numeral difference block bounds");
  if (high==p->zero) return low;
  if (high==p->one && low==p->zero) return radix;
  return numeral_node(p,definition_term(p->definitions,
    definition_numeral_digicons(p->definitions,radix->symbol),high->symbol,low->symbol));
}
static NumeralNode *numeral_subtract_nodes(NumeralProver *,NumeralNode *,NumeralNode *);
/* For 0<k<r, construct the canonical block representation of r-k. The
 * recursion descends through square roots of r; it never expands r into bits. */
static NumeralNode *numeral_radix_minus(NumeralProver *p,NumeralNode *r,NumeralNode *k) {
  theory_require(r->power && k!=p->zero && k->rank<r->rank,"numeral radix complement bounds");
  if (r==p->two) { theory_require(k==p->one,"base radix complement");return p->one; }
  NumeralNode *s=numeral_node(p,app(r->symbol,p->square).x);
  NumeralNode *kh=k->rank<s->rank?p->zero:k->high,*kl=k->rank<s->rank?k:k->low;
  if (kl==p->zero) return numeral_compose(p,numeral_subtract_nodes(p,s,kh),s,p->zero);
  NumeralNode *h=numeral_subtract_nodes(p,numeral_subtract_nodes(p,s,kh),p->one);
  NumeralNode *l=numeral_subtract_nodes(p,s,kl);
  return numeral_compose(p,h,s,l);
}
static NumeralNode *numeral_subtract_nodes(NumeralProver *p,NumeralNode *a,NumeralNode *b) {
  int cmp=numeral_compare_nodes(a,b);
  theory_require(cmp>=0,"numeral difference must be nonnegative");
  if (!cmp) return p->zero;
  if (b==p->zero) return a;
  if (a==p->one) return p->one;
  if (a==p->two && b==p->one) return p->one;
  NumeralNode *r=a->radix;
  NumeralNode *ah=a->high,*al=a->low;
  NumeralNode *bh=b->rank<r->rank?p->zero:b->high,*bl=b->rank<r->rank?b:b->low;
  int low_cmp=numeral_compare_nodes(al,bl);
  NumeralNode *high=numeral_subtract_nodes(p,ah,bh);
  if (low_cmp>=0) return numeral_compose(p,high,r,numeral_subtract_nodes(p,al,bl));
  theory_require(high!=p->zero,"numeral borrow has a high block");
  NumeralNode *borrowed=numeral_subtract_nodes(p,high,p->one);
  NumeralNode *low=numeral_radix_minus(p,r,numeral_subtract_nodes(p,bl,al));
  return numeral_compose(p,borrowed,r,low);
}
Symbol numeral_difference(NumeralProver *p,Symbol bigger,Symbol smaller) {
  theory_require(p!=NULL,"numeral difference context");
  return numeral_subtract_nodes(p,numeral_node(p,bigger),numeral_node(p,smaller))->symbol;
}
static Theorem numeral_natural(NumeralProver *,NumeralNode *);
static Theorem numeral_natural_uncached(NumeralProver *p,NumeralNode *n) {
  if (n==p->zero) return proof_equation(nat_zero());
  if (n==p->one || n==p->two) {
    Theorem predecessor=n==p->one?proof_equation(nat_zero()):numeral_natural(p,p->one);
    Theorem value=successor_number(logic_from_truth(boolean.True,predecessor));
    Theorem successor=n==p->one?p->one_successor:p->two_successor;
    return proof_equation(logic_close(logic_rewrite(value,proof_congruence(nat,successor,successor))));
  }
  if (n->constructor) return numeral_digi_natural(p,n);
  theory_require(n->power,"canonical numeral naturalness");
  ThmBody definition=app(n->symbol,p->square);
  Theorem first=logic_from_truth(boolean.True,numeral_natural(p,numeral_node(p,definition.x)));
  Theorem value=natural_product(first,first);
  Theorem expansion=opened(p->square,definition.x,definition.x);
  value=logic_rewrite_reverse(value,proof_congruence(nat,expansion,expansion));
  return proof_equation(logic_close(value));
}
static Theorem numeral_natural(NumeralProver *p,NumeralNode *n) {
  ++p->stats.natural_requests;
  if (n->natural) { ++p->stats.natural_hits;return n->natural; }
  n->natural=theory_retain(numeral_natural_uncached(p,n));
  return n->natural;
}
Theorem numeral_prove_natural(NumeralProver *p,Symbol n) {
  theory_require(p!=NULL,"numeral natural proof context");
  numeral_prover_prepare(p);
  return numeral_natural(p,numeral_node(p,n));
}
static Theorem numeral_nonnegative_derive(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol less=require_integer_less(state),comparison=term(less,n,boolean.False);
  Symbol member=set_in(n,boolean.False),claim=eq_value(comparison,member),guard=un(nat,n);
  Symbol assumptions=and(guard,un(nat,boolean.False));
  Theorem law=align(arith_law("int-less-natural",n,boolean.False),term(boolean.Impl,assumptions,claim));
  law=proof_as_application(law,boolean.Impl,assumptions,claim);
  Theorem facts=bool_implications_conjoin(logic_assume(guard),logic_from_truth(guard,proof_equation(nat_zero())));
  Theorem equal=bool_implication_transitive(facts,law);
  equal=logic_eq_transitive(equal,logic_from_truth(guard,proof_equation(eq_introduce(set_empty(n)))));
  Theorem negation=logic_eq_congruence(boolean.Not,equal,equal);
  Theorem truth=logic_from_truth(guard,proof_symm(bool_evaluate(un(boolean.Not,boolean.False))));
  return logic_eq_rewrite(truth,logic_eq_symmetry(negation));
}
static Theorem numeral_nonnegative(NumeralProver *p,NumeralNode *n) {
  static const ProofRecipe recipe={.name="numeral natural nonnegative.v1",.arity=1,.derive=numeral_nonnegative_derive};
  Theorem law=proof_recipe_apply(&recipe,n->symbol,Y,Y),fact=numeral_natural(p,n);
  fact=proof_trans(fact,fol_equal(get_thm(fact)->f,get_thm(law)->x));
  return bool_apply_implication(law,fact);
}
Theorem numeral_prove_nonnegative(NumeralProver *p,Symbol n) {
  theory_require(p!=NULL,"numeral nonnegative proof context");
  numeral_prover_prepare(p);
  return numeral_nonnegative(p,numeral_node(p,n));
}
static Theorem numeral_normal(NumeralProver *,NumeralNode *);
/* Give callers an ordinary scratch theorem while the bounded cache owns the
 * original. Eviction cannot invalidate a theorem already returned to them. */
static Theorem numeral_copy(Theorem theorem) {
  ScratchMark mark=theory_scratch_mark();ThmBody h=*get_thm(theorem);
  Theorem a=proof_refl(h.x),b=h.x==h.y?a:proof_refl(h.y),out=proof_refl(h.out);
  Theorem copy=theory_scratch_reserve(1);
  theory_require(rule_substitute1(theorem,a,b,out,copy),"numeral cached proof copy");
  return theory_scratch_return(mark,copy);
}
Theorem numeral_prove_leq(NumeralProver *p,Symbol smaller,Symbol larger) {
  theory_require(p!=NULL && numeral_compare(p,smaller,larger)<=0,"numeral order arguments");
  numeral_prover_prepare(p);
  ++p->stats.order_requests;
  if (p->last_leq && p->last_leq_small==smaller && p->last_leq_large==larger) {
    ++p->stats.order_hits;return numeral_copy(p->last_leq);
  }
  if (p->last_leq) { theory_release(p->last_leq);p->last_leq=0; }
  Symbol less=require_integer_less(state),goal=un(boolean.Not,term(less,larger,smaller));
  if (smaller==larger) {
    p->last_leq_small=smaller;p->last_leq_large=larger;
    p->last_leq=theory_retain(align(arith_law("int-less-irreflexive",smaller,smaller),goal));
    return numeral_copy(p->last_leq);
  }
  Symbol difference=numeral_difference(p,larger,smaller);
  Theorem sum=numeral_prove_add(p,smaller,difference);
  theory_require(get_thm(sum)->f==larger,"numeral difference addition witness");
  Symbol premise=un(boolean.Not,term(less,difference,boolean.False));
  Symbol left=term(p->add,smaller,difference),right=term(p->add,smaller,boolean.False);
  Symbol conclusion=un(boolean.Not,term(less,left,right));
  Symbol packed=term(boolean.Pair,boolean.False,difference);
  Theorem law=align(arith_law("int-le-translate-left",packed,smaller),term(boolean.Impl,premise,conclusion));
  law=proof_as_application(law,boolean.Impl,premise,conclusion);
  Theorem translated=bool_apply_implication(law,numeral_nonnegative(p,numeral_node(p,difference)));
  Theorem zero=proof_trans(exact_arithmetic("int-add-zero-right",smaller,smaller),numeral_normal(p,numeral_node(p,smaller)));
  Theorem endpoints=proof_congruence(less,sum,zero);
  p->last_leq_small=smaller;p->last_leq_large=larger;
  p->last_leq=theory_retain(proof_trans(translated,proof_congruence(boolean.Not,endpoints,endpoints)));
  return numeral_copy(p->last_leq);
}
Theorem numeral_prove_min(NumeralProver *p,Symbol a,Symbol b) {
  theory_require(p!=NULL,"numeral minimum context");
  numeral_prover_prepare(p);
  int cmp=numeral_compare(p,a,b);
  Symbol smaller=cmp<=0?a:b,larger=cmp<=0?b:a;
  if (!cmp) return proof_trans(minimum_law("int-min-idempotent",a,a),numeral_normal(p,numeral_node(p,a)));
  Theorem order=numeral_prove_leq(p,smaller,larger);
  Theorem selected=positive_exact(proof_trans(order,nonstrict_definition(larger,smaller)));
  if (cmp<0) selected=proof_trans(minimum_law("int-min-comm",a,b),selected);
  return proof_trans(selected,numeral_normal(p,numeral_node(p,smaller)));
}
Theorem numeral_prove_max(NumeralProver *p,Symbol a,Symbol b) {
  theory_require(p!=NULL,"numeral maximum context");
  numeral_prover_prepare(p);
  int cmp=numeral_compare(p,a,b);
  Symbol smaller=cmp<=0?a:b,larger=cmp<=0?b:a,max=require_integer_max(state),minus=require_integer_neg(state);
  if (!cmp) return proof_trans(exact_arithmetic("int-max-idempotent",a,a),numeral_normal(p,numeral_node(p,a)));
  Theorem order=numeral_prove_leq(p,smaller,larger);
  Symbol ns=un(minus,smaller),nl=un(minus,larger),less=require_integer_less(state);
  Symbol reversed=term(less,ns,nl),ordinary=term(less,larger,smaller);
  Theorem sign=positive_exact(align(arith_law("int-less-negate",smaller,larger),eq_value(reversed,ordinary)));
  Theorem selected=proof_trans(order,proof_symm(proof_congruence(boolean.Not,sign,sign)));
  selected=positive_exact(proof_trans(selected,nonstrict_definition(ns,nl)));
  Theorem result=opened(max,smaller,larger);
  result=proof_trans(result,proof_congruence(minus,selected,selected));
  Theorem normalized=known_integer_normalized(nl);
  result=proof_trans(result,proof_congruence(minus,normalized,normalized));
  result=proof_trans(result,exact_arithmetic("int-neg-involution",larger,larger));
  result=proof_trans(result,numeral_normal(p,numeral_node(p,larger)));
  if (cmp>0) {
    Theorem comm=exact_arithmetic("int-max-comm",a,b);
    if (get_thm(comm)->out!=term(max,a,b)) comm=proof_trans(opened(max,a,b),comm);
    result=proof_trans(comm,result);
  }
  return result;
}
static Theorem numeral_positive(NumeralProver *,NumeralNode *);
static Theorem numeral_positive_sum(NumeralProver *p,NumeralNode *a,NumeralNode *b,NumeralNode *sum) {
  Symbol less=require_integer_less(state),add=p->add,zero=boolean.False;
  Symbol ab=term(add,zero,a->symbol),bb=term(add,b->symbol,a->symbol);
  Symbol shifted=term(less,ab,bb),base=term(less,zero,b->symbol);
  Theorem translation=positive_exact(align(arith_law("int-less-translate",term(boolean.Pair,zero,b->symbol),a->symbol),eq_value(shifted,base)));
  Theorem fact=proof_trans(numeral_positive(p,b),proof_symm(translation));
  Theorem left=proof_trans(exact_arithmetic("int-add-zero-left",a->symbol,a->symbol),numeral_normal(p,a));
  Theorem right=numeral_prove_add(p,b->symbol,a->symbol);
  theory_require(get_thm(right)->f==sum->symbol,"numeral positive sum");
  fact=proof_trans(fact,proof_congruence(less,left,right));
  Symbol first=term(less,zero,a->symbol),second=term(less,a->symbol,sum->symbol),goal=term(less,zero,sum->symbol);
  Symbol premise=and(first,second);
  Theorem law=align(arith_law("int-less-transitive",term(boolean.Pair,zero,a->symbol),sum->symbol),term(boolean.Impl,premise,goal));
  law=proof_as_application(law,boolean.Impl,premise,goal);
  Theorem facts=logic_close(bool_implications_conjoin(
    logic_from_truth(boolean.True,numeral_positive(p,a)),logic_from_truth(boolean.True,fact)));
  return bool_apply_implication(law,facts);
}
static Theorem numeral_positive_product(NumeralProver *p,NumeralNode *a,NumeralNode *b) {
  Symbol less=require_integer_less(state),product=term(p->mul,a->symbol,b->symbol);
  Symbol premise=and(term(less,boolean.False,a->symbol),term(less,boolean.False,b->symbol));
  Symbol goal=term(less,boolean.False,product);
  Theorem law=align(arith_law("int-positive-mul",a->symbol,b->symbol),term(boolean.Impl,premise,goal));
  law=proof_as_application(law,boolean.Impl,premise,goal);
  Theorem facts=logic_close(bool_implications_conjoin(
    logic_from_truth(boolean.True,numeral_positive(p,a)),
    logic_from_truth(boolean.True,numeral_positive(p,b))));
  Theorem result=bool_apply_implication(law,facts);
  return result;
}
static Theorem numeral_positive_uncached(NumeralProver *p,NumeralNode *n) {
  theory_require(n!=p->zero,"zero is not a positive numeral");
  if (n==p->one) return proof_trans(arith_law("int-less-zero-one",boolean.False,boolean.True),
    proof_congruence(require_integer_less(state),proof_refl(boolean.False),p->one_successor));
  if (n==p->two) return numeral_positive_sum(p,p->one,p->one,n);
  if (n->constructor) {
    if (n->low==p->zero) {
      Theorem fold=proof_symm(numeral_digi_zero(n->constructor,n->high->symbol));
      return proof_trans(numeral_positive_product(p,n->high,n->radix),
        proof_congruence(require_integer_less(state),proof_refl(boolean.False),fold));
    }
    NumeralNode *product=numeral_compose(p,n->high,n->radix,p->zero);
    return numeral_positive_sum(p,product,n->low,n);
  }
  theory_require(n->power,"canonical positive numeral");
  NumeralNode *a=numeral_node(p,app(n->symbol,p->square).x);
  Theorem result=numeral_positive_product(p,a,a);
  Theorem expansion=opened(p->square,a->symbol,a->symbol);
  result=proof_trans(result,proof_congruence(require_integer_less(state),proof_refl(boolean.False),proof_symm(expansion)));
  return result;
}
static Theorem numeral_positive(NumeralProver *p,NumeralNode *n) {
  if (!n->positive) n->positive=theory_retain(numeral_positive_uncached(p,n));
  return n->positive;
}
Theorem numeral_prove_less(NumeralProver *p,Symbol smaller,Symbol larger) {
  theory_require(p!=NULL && numeral_compare(p,smaller,larger)<0,"strict numeral order arguments");
  numeral_prover_prepare(p);
  NumeralNode *d=numeral_node(p,numeral_difference(p,larger,smaller));
  Symbol less=require_integer_less(state),zero=boolean.False;
  Symbol base=term(less,zero,d->symbol);
  Symbol shifted=term(less,term(p->add,zero,smaller),term(p->add,d->symbol,smaller));
  Theorem translation=positive_exact(align(arith_law("int-less-translate",term(boolean.Pair,zero,d->symbol),smaller),eq_value(shifted,base)));
  Theorem positivity=numeral_positive(p,d);
  Theorem result=proof_trans(positivity,proof_symm(translation));
  Theorem left=proof_trans(exact_arithmetic("int-add-zero-left",smaller,smaller),numeral_normal(p,numeral_node(p,smaller)));
  Theorem right=numeral_prove_add(p,d->symbol,smaller);
  theory_require(get_thm(right)->f==larger,"strict numeral difference witness");
  return proof_trans(result,proof_congruence(less,left,right));
}
/* Connect the set constants True/Two to the successor-based arithmetic
 * library. Both equalities follow from their membership characterizations
 * and extensionality; no numeral facts are admitted. */
static Theorem numeral_successor_membership(bool second,Symbol element) {
  Symbol zero=boolean.False,one=boolean.True;
  Symbol a=second?one:zero,succ=require_successor(state);
  Theorem def=opened(succ,a,a);
  Theorem left=proof_congruence(sets.In,proof_refl(element),def);
  left=proof_trans(left,set_union2_membership(element,a,set_singleton(a)));
  Theorem truth_single=set_truth();
  Theorem first=second?proof_trans(proof_congruence(sets.In,proof_refl(element),truth_single),set_singleton_membership(element,zero)):set_empty(element);
  left=proof_trans(left,proof_congruence(boolean.Or,first,set_singleton_membership(element,a)));
  Theorem right;
  if (second) {
    right=proof_congruence(sets.In,proof_refl(element),proof_equation(theory_node(sets.Two).definition));
    right=proof_trans(right,set_upair_membership(element,zero,one));
  } else {
    left=proof_trans(left,proof_trans(bool_or_commutative(boolean.False,eq_value(element,zero)),bool_or_false(eq_value(element,zero))));
    right=proof_trans(proof_congruence(sets.In,proof_refl(element),truth_single),set_singleton_membership(element,zero));
  }
  return proof_trans(left,proof_symm(right));
}
static Theorem numeral_successor_base(void *data) {
  bool second=*(bool *)data;
  Symbol a=un(require_successor(state),second?boolean.True:boolean.False),b=second?sets.Two:boolean.True;
  Theorem sides[2];
  for (unsigned i=0;i<2;++i) {
    Symbol left=i?b:a,right=i?a:b,w=set_subset_witness(left,right);
    Theorem at=numeral_successor_membership(second,w);
    if (i) at=proof_symm(at);
    Theorem forward=logic_rewrite(logic_assume(set_in(w,left)),at);
    sides[i]=set_subset_intro(left,right,logic_from_truth(boolean.True,proof_equation(forward)));
  }
  return positive_exact(logic_close(logic_rewrite(bool_implications_conjoin(sides[0],sides[1]),set_extensionality(a,b))));
}
typedef struct { NumeralProver *p; bool second; } NumeralBase;
static Theorem numeral_base_normal(void *data) {
  NumeralBase *request=data;NumeralProver *p=request->p;
  Theorem one=successor_number(logic_from_truth(boolean.True,nat_zero()));
  one=logic_rewrite(one,proof_congruence(nat,p->one_successor,p->one_successor));
  Theorem chosen=one;Symbol s=boolean.True;
  if (request->second) {
    chosen=successor_number(one);
    chosen=logic_rewrite(chosen,proof_congruence(nat,p->two_successor,p->two_successor));
    s=sets.Two;
  }
  Theorem integer_fact=bool_implication_transitive(chosen,int_natural_at(s));
  return positive_exact(logic_close(bool_implication_transitive(integer_fact,normalize_case(to_int,integer,s,true))));
}
static Theorem numeral_one_plus_one(void *data) {
  NumeralProver *p=data;Symbol add=p->add;
  Theorem t=proof_congruence(add,proof_refl(boolean.True),proof_symm(p->one_successor));
  t=proof_trans(t,sum_one(boolean.True));
  Theorem number=successor_number(logic_from_truth(boolean.True,nat_zero()));
  number=logic_rewrite(number,proof_congruence(nat,p->one_successor,p->one_successor));
  t=proof_trans(t,positive_exact(logic_close(natural_unary_branch(require_integer_successor(state),number))));
  return proof_trans(t,p->two_successor);
}
static Theorem numeral_normal_uncached(NumeralProver *p,NumeralNode *n) {
  if (n==p->zero) return normal_zero(to_int);
  if (n==p->one) return p->one_normal;
  if (n==p->two) return p->two_normal;
  if (n->constructor) {
    return numeral_digi_normal(n->constructor,n->high->symbol,n->low->symbol);
  }
  theory_require(n->power,"canonical numeral normalization");
  Theorem d=opened(p->square,app(n->symbol,p->square).x,app(n->symbol,p->square).x);
  Theorem t=proof_congruence(to_int,d,d);
  t=proof_trans(t,known_integer_normalized(get_thm(d)->f));
  return proof_trans(t,proof_symm(d));
}
/* Admit a normalization after its second use; bound retained facts. */
static Theorem numeral_normal(NumeralProver *p,NumeralNode *n) {
  unsigned slot=(n->symbol*UINT64_C(11400714819323198485))&255;
  for (unsigned k=0;k<256;++k) {
    unsigned i=(slot+k)&255;
    if (p->normals[i].proof) { if (p->normals[i].key==n->symbol) return p->normals[i].proof; }
    else break;
  }
  Theorem t=numeral_normal_uncached(p,n);
  if (n->normal_requests<2) ++n->normal_requests;
  if (n->normal_requests==2 && p->normal_count<256) {
    while (p->normals[slot].proof) slot=(slot+1)&255;
    p->normals[slot].key=n->symbol;p->normals[slot].proof=theory_retain(t);++p->normal_count;
  }
  return t;
}
/* 1*x = N(x), with the numeral 1 (True), rather than succ(False). */
static Theorem numeral_one_product_derive(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  bool second=false;Symbol succ=require_successor(state),mul=require_integer_mul(state);
  Theorem one=lemma_require("lemma.numeral.successor-zero.v1",(ThmBody){un(succ,boolean.False),boolean.True,X,Y},numeral_successor_base,&second);
  Theorem t=proof_congruence(mul,proof_symm(one),proof_refl(x));
  return proof_trans(t,exact_arithmetic("int-mul-one-left",x,x));
}
static Theorem numeral_one_product(Symbol x) {
  static const ProofRecipe r={.name="numeral one multiplication.v1",.arity=1,.equation=true,.derive=numeral_one_product_derive};
  return proof_recipe_apply(&r,x,Y,Y);
}
/* (a*r+b)+(c*r+d) = (a+c)*r+(b+d). */
static Theorem numeral_add_blocks_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],d=v[3],r=v[4],add=require_integer_add(state),mul=require_integer_mul(state);
  Theorem t=sum_shuffle(term(mul,a,r),b,term(mul,c,r),d);
  Theorem product=proof_symm(exact_arithmetic("int-mul-add-left",term(boolean.Pair,a,c),r));
  return proof_trans(t,proof_congruence(add,product,proof_refl(term(add,b,d))));
}
static const ProofRecipe numeral_add_blocks_recipe={.library=true,.name="numeral addition blocks.v1",.arity=5,.equation=true,.derive_many=numeral_add_blocks_derive};
static Theorem numeral_add_blocks(Symbol a,Symbol b,Symbol c,Symbol d,Symbol r) {
  Symbol args[]={a,b,c,d,r};return proof_recipe_apply_many(&numeral_add_blocks_recipe,args);
}
/* h*r+(r+l) = (h+1)*r+l. */
static Theorem numeral_carry_derive(Symbol h,Symbol r,Symbol l) {
  Symbol add=require_integer_add(state),mul=require_integer_mul(state);
  Theorem product=exact_arithmetic("int-mul-add-left",term(boolean.Pair,h,boolean.True),r);
  product=proof_trans(product,proof_congruence(add,proof_refl(term(mul,h,r)),numeral_one_product(r)));
  product=proof_trans(product,normalized_argument(add,term(mul,h,r),r,true));
  Theorem t=proof_symm(sum_associate(term(mul,h,r),r,l));
  return proof_trans(t,proof_congruence(add,proof_symm(product),proof_refl(l)));
}
static const ProofRecipe numeral_carry_recipe={.library=true,.name="numeral addition carry.v1",.arity=3,.equation=true,.derive=numeral_carry_derive};
static Theorem numeral_carry(Symbol h,Symbol r,Symbol l) {
  return proof_recipe_apply(&numeral_carry_recipe,h,r,l);
}
/* The two pair arguments carry four digits; the radix is part of f, not
 * another substituted parameter. Only the template derivation unfolds f. */
static Theorem numeral_digi_add_derive(Symbol f,Symbol ab,Symbol cd,Symbol unused) {
  (void)unused;
  Symbol a=un(boolean.P0,ab),b=un(boolean.P1,ab);
  Symbol c=un(boolean.P0,cd),d=un(boolean.P1,cd);
  Symbol r=definition_numeral_digicons_radix(state,f),add=require_integer_add(state);
  Theorem t=proof_congruence(add,opened(f,a,b),opened(f,c,d));
  t=proof_trans(t,numeral_add_blocks(a,b,c,d,r));
  return proof_trans(t,proof_symm(opened(f,term(add,a,c),term(add,b,d))));
}
static Theorem numeral_digi_add(Symbol f,Symbol a,Symbol b,Symbol c,Symbol d) {
  ProofRecipe recipe={.name="numeral digiCons addition.v1",.arity=2,.equation=true,
    .derive_for=numeral_digi_add_derive,.parameter=f};
  return proof_recipe_apply(&recipe,term(boolean.Pair,a,b),term(boolean.Pair,c,d),Y);
}
static Theorem numeral_digi_add_tail_derive(Symbol f,Symbol h,Symbol l,Symbol b) {
  Symbol add=require_integer_add(state),mul=require_integer_mul(state);
  Symbol r=definition_numeral_digicons_radix(state,f);
  Theorem t=proof_congruence(add,opened(f,h,l),proof_refl(b));
  t=proof_trans(t,sum_associate(term(mul,h,r),l,b));
  return proof_trans(t,proof_symm(opened(f,h,term(add,l,b))));
}
static Theorem numeral_digi_add_tail(Symbol f,Symbol h,Symbol l,Symbol b) {
  ProofRecipe recipe={.name="numeral digiCons low addition.v1",.arity=3,.equation=true,
    .derive_for=numeral_digi_add_tail_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,l,b);
}
static Theorem numeral_digi_carry_derive(Symbol f,Symbol h,Symbol l,Symbol unused) {
  (void)unused;
  Symbol r=definition_numeral_digicons_radix(state,f),add=require_integer_add(state);
  Theorem t=opened(f,h,term(add,r,l));
  t=proof_trans(t,numeral_carry(h,r,l));
  return proof_trans(t,proof_symm(opened(f,term(add,h,boolean.True),l)));
}
/* D(1,l)=r+l: integer addition absorbs the normalization of r. This is
 * unconditional; D(1,0)=r additionally uses the radix's normalization fact. */
static Theorem numeral_digi_one_derive(Symbol f,Symbol l,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol r=definition_numeral_digicons_radix(state,f),add=require_integer_add(state);
  Theorem t=opened(f,boolean.True,l);
  t=proof_trans(t,proof_congruence(add,numeral_one_product(r),proof_refl(l)));
  return proof_trans(t,normalized_argument(add,r,l,false));
}
static Theorem numeral_digi_one(Symbol f,Symbol l) {
  ProofRecipe recipe={.name="numeral digiCons leading one.v1",.arity=1,.equation=true,
    .derive_for=numeral_digi_one_derive,.parameter=f};
  return proof_recipe_apply(&recipe,l,Y,Y);
}
static Theorem numeral_digi_carry(Symbol f,Symbol h,Symbol l) {
  ProofRecipe recipe={.name="numeral digiCons carry.v1",.arity=2,.equation=true,
    .derive_for=numeral_digi_carry_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,l,Y);
}
/* Bridge an expanded h*r+l (e.g. binary input conversion) to a numeral. */
static Theorem numeral_pack(NumeralProver *p,NumeralNode *h,NumeralNode *r,NumeralNode *l) {
  theory_require(r->power && h->rank<r->rank && l->rank<r->rank,"numeral block bounds");
  if (h!=p->zero && !(h==p->one && l==p->zero)) {
    Symbol constructor=definition_numeral_digicons(p->definitions,r->symbol);
    proof_recipes_add_constructor(constructor);
    Theorem t=proof_symm(opened(constructor,h->symbol,l->symbol));
    numeral_node(p,get_thm(t)->f);return t;
  }
  Symbol product=term(p->mul,h->symbol,r->symbol);
  Theorem t=proof_refl(product);
  if (h==p->zero) t=exact_arithmetic("int-mul-zero-left",r->symbol,r->symbol);
  else if (h==p->one) t=proof_trans(numeral_one_product(r->symbol),numeral_normal(p,r));
  t=proof_congruence(p->add,t,proof_refl(l->symbol));
  if (h==p->zero) {
    t=proof_trans(t,exact_arithmetic("int-add-zero-left",l->symbol,l->symbol));
    t=proof_trans(t,numeral_normal(p,l));
  } else if (l==p->zero) {
    Symbol value=get_thm(t)->f;value=app(value,p->add).x;
    t=proof_trans(t,exact_arithmetic("int-add-zero-right",value,value));
    t=proof_trans(t,numeral_normal(p,numeral_node(p,value)));
  }
  numeral_node(p,get_thm(t)->f);return t;
}
static Theorem numeral_radix_plus(NumeralProver *p,NumeralNode *r,NumeralNode *l) {
  if (l==p->zero)
    return proof_trans(exact_arithmetic("int-add-zero-right",r->symbol,r->symbol),numeral_normal(p,r));
  Symbol f=definition_numeral_digicons(p->definitions,r->symbol);
  proof_recipes_add_constructor(f);
  return proof_symm(numeral_digi_one(f,l->symbol));
}

static Theorem numeral_add_at(NumeralProver *,NumeralNode *,NumeralNode *);
static Theorem numeral_add_digicons(NumeralProver *p,NumeralNode *a,NumeralNode *b) {
  Symbol f=a->constructor;NumeralNode *h,*l;Theorem t;
  if (b->rank<a->rank) {
    t=numeral_digi_add_tail(f,a->high->symbol,a->low->symbol,b->symbol);
    Theorem low=numeral_add_at(p,a->low,b);
    t=proof_trans(t,proof_congruence(f,proof_refl(a->high->symbol),low));
    h=a->high;l=numeral_node(p,get_thm(low)->f);
  } else {
    t=numeral_digi_add(f,a->high->symbol,a->low->symbol,b->high->symbol,b->low->symbol);
    Theorem low=numeral_add_at(p,a->low,b->low),high=numeral_add_at(p,a->high,b->high);
    t=proof_trans(t,proof_congruence(f,high,low));
    h=numeral_node(p,get_thm(high)->f);l=numeral_node(p,get_thm(low)->f);
  }
  return proof_trans(t,numeral_digi_finish(p,h,a->radix,l));
}
/* Align at the larger radix. Low and high sums recurse on smaller blocks;
 * a low overflow contributes one to the high sum. A high overflow creates
 * the next square radix. Intermediate equality proofs stay in caller scratch. */
static Theorem numeral_add_uncached(NumeralProver *p,NumeralNode *a,NumeralNode *b) {
  if (a==p->zero || b==p->zero) {
    NumeralNode *other=a==p->zero?b:a;
    return proof_trans(exact_arithmetic(a==p->zero?"int-add-zero-left":"int-add-zero-right",other->symbol,other->symbol),numeral_normal(p,other));
  }
  if (a==p->one && b==p->one) return p->one_plus_one;
  if (a->power && b->rank<a->rank) return numeral_radix_plus(p,a,b);
  if (b->power && a->rank<b->rank)
    return proof_trans(sum_commute(a->symbol,b->symbol),numeral_radix_plus(p,b,a));
  if (a->constructor && (a->constructor==b->constructor || b->rank<a->rank))
    return numeral_add_digicons(p,a,b);
  if (b->constructor && a->rank<b->rank)
    return proof_trans(sum_commute(a->symbol,b->symbol),numeral_add_digicons(p,b,a));
  return numeral_digi_add_aligned(p,a,b);
}
typedef struct { NumeralProver *p;NumeralNode *a,*b; } SmallAddition;
static Theorem numeral_small_build(void *data) {
  SmallAddition *r=data;++r->p->stats.small_builds;
  return numeral_add_uncached(r->p,r->a,r->b);
}
static Theorem numeral_add_at(NumeralProver *p,NumeralNode *a,NumeralNode *b) {
  ScratchMark mark=theory_scratch_mark();++p->stats.additions;
  Theorem t=numeral_memo_get(p,NUMERAL_MEMO_ADD,a->symbol,b->symbol);if (t) return t;
  if (p->cache_small && a->rank<2 && b->rank<2) {
    ++p->stats.small_requests;
    t=p->small[a->small][b->small];
    if (t) { ++p->stats.small_hits;return theory_scratch_return(mark,t); }
    /* Computing the expected small result constructs only its definition. */
    Symbol expected=definition_numeral_u64(p->definitions,a->small+b->small);
    char key[80];snprintf(key,sizeof(key),"lemma.numeral.add.small.%s/%u/%u","digicons.v1",a->small,b->small);
    SmallAddition request={p,a,b};uint64_t before=p->stats.small_builds;
    t=lemma_require(key,(ThmBody){term(p->add,a->symbol,b->symbol),expected,X,Y},numeral_small_build,&request);
    if (p->stats.small_builds==before) ++p->stats.small_hits;
    p->small[a->small][b->small]=t;
  } else {
    t=numeral_add_uncached(p,a,b);numeral_memo_put(p,NUMERAL_MEMO_ADD,a->symbol,b->symbol,t);
  }
  return theory_scratch_return(mark,t);
}
/* (h*s+l)*b = (h*b)*s + l*b. */
static Theorem numeral_product_block_derive(const Symbol *v) {
  Symbol h=v[0],s=v[1],l=v[2],b=v[3],mul=require_integer_mul(state),add=require_integer_add(state);
  Theorem t=exact_arithmetic("int-mul-add-left",term(boolean.Pair,term(mul,h,s),l),b);
  return proof_trans(t,proof_congruence(add,product_exchange(h,s,b),proof_refl(term(mul,l,b))));
}
static const ProofRecipe numeral_product_block_recipe={.library=true,.name="numeral product block.v1",.arity=4,.equation=true,.derive_many=numeral_product_block_derive};
static Theorem numeral_product_block(Symbol h,Symbol s,Symbol l,Symbol b) {
  Symbol args[]={h,s,l,b};return proof_recipe_apply_many(&numeral_product_block_recipe,args);
}
static Theorem numeral_digi_product_derive(Symbol f,Symbol h,Symbol l,Symbol b) {
  Symbol r=definition_numeral_digicons_radix(state,f),mul=require_integer_mul(state);
  Theorem t=proof_congruence(mul,opened(f,h,l),proof_refl(b));
  return proof_trans(t,numeral_product_block(h,r,l,b));
}
static Theorem numeral_digi_product(Symbol f,Symbol h,Symbol l,Symbol b) {
  ProofRecipe recipe={.name="numeral digiCons multiplication.v1",.arity=3,.equation=true,
    .derive_for=numeral_digi_product_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,l,b);
}
/* (h*r+l)*r = h*square(r)+l*r. Matching radices need no general addition. */
static Theorem numeral_shift_block_derive(Symbol h,Symbol r,Symbol l) {
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),square=require_integer_square(state);
  Theorem t=exact_arithmetic("int-mul-add-left",term(boolean.Pair,term(mul,h,r),l),r);
  Theorem high=exact_arithmetic("int-mul-assoc",term(boolean.Pair,h,r),r);
  high=proof_trans(high,proof_congruence(mul,proof_refl(h),proof_symm(opened(square,r,r))));
  return proof_trans(t,proof_congruence(add,high,proof_refl(term(mul,l,r))));
}
static const ProofRecipe numeral_shift_block_recipe={.library=true,.name="numeral shift block.v1",.arity=3,.equation=true,.derive=numeral_shift_block_derive};
static Theorem numeral_shift_block(Symbol h,Symbol r,Symbol l) {
  return proof_recipe_apply(&numeral_shift_block_recipe,h,r,l);
}
/* h*r+(k*r+l) = (h+k)*r+l; collect a low block's overflow directly. */
static Theorem numeral_join_derive(const Symbol *v) {
  Symbol h=v[0],k=v[1],r=v[2],l=v[3],mul=require_integer_mul(state),add=require_integer_add(state);
  Theorem t=proof_symm(sum_associate(term(mul,h,r),term(mul,k,r),l));
  Theorem high=proof_symm(exact_arithmetic("int-mul-add-left",term(boolean.Pair,h,k),r));
  return proof_trans(t,proof_congruence(add,high,proof_refl(l)));
}
static const ProofRecipe numeral_join_recipe={.library=true,.name="numeral collect blocks.v1",.arity=4,.equation=true,.derive_many=numeral_join_derive};
static Theorem numeral_join(Symbol h,Symbol k,Symbol r,Symbol l) {
  Symbol args[]={h,k,r,l};return proof_recipe_apply_many(&numeral_join_recipe,args);
}
#include "prover/arithmetic/numeral-digicons.inc"
/* Normalize h*r+l with h,l<r*r (and h+floor(l/r)<r*r). Unlike general
 * addition, this already has aligned coefficients and only needs one carry. */

static Theorem numeral_shift(NumeralProver *,NumeralNode *,NumeralNode *);
static Theorem numeral_shift_derive(NumeralProver *p,NumeralNode *a,NumeralNode *r) {
  theory_require(r->power,"numeral shift radix");
  if (a==p->zero) return exact_arithmetic("int-mul-zero-left",r->symbol,r->symbol);
  if (a==p->one) return proof_trans(numeral_one_product(r->symbol),numeral_normal(p,r));
  if (a->rank<r->rank) {
    Symbol f=definition_numeral_digicons(p->definitions,r->symbol);
    proof_recipes_add_constructor(f);
    return proof_symm(numeral_digi_zero(f,a->symbol));
  }
  if (a==r) return proof_symm(opened(p->square,r->symbol,r->symbol));
  if (a->power) {
    Theorem t=product_commute(a->symbol,r->symbol);
    Symbol f=definition_numeral_digicons(p->definitions,a->symbol);
    proof_recipes_add_constructor(f);
    return proof_trans(t,proof_symm(numeral_digi_zero(f,r->symbol)));
  }
  return numeral_digi_shift(p,a,r);
}
/* Multiplication by a radix is a structural bit shift, not repeated doubling. */
static Theorem numeral_shift(NumeralProver *p,NumeralNode *a,NumeralNode *r) {
  ScratchMark mark=theory_scratch_mark();++p->stats.shifts;
  Theorem t=numeral_memo_get(p,NUMERAL_MEMO_SHIFT,a->symbol,r->symbol);if (t) return t;
  t=numeral_shift_derive(p,a,r);numeral_node(p,get_thm(t)->f);
  numeral_memo_put(p,NUMERAL_MEMO_SHIFT,a->symbol,r->symbol,t);
  return theory_scratch_return(mark,t);
}
static Theorem numeral_mul_at(NumeralProver *,NumeralNode *,NumeralNode *);
static Theorem numeral_mul_uncached(NumeralProver *p,NumeralNode *a,NumeralNode *b) {
  if (a==p->zero || b==p->zero) {
    NumeralNode *other=a==p->zero?b:a;
    return exact_arithmetic(a==p->zero?"int-mul-zero-left":"int-mul-zero",other->symbol,other->symbol);
  }
  if (a==p->one) return proof_trans(numeral_one_product(b->symbol),numeral_normal(p,b));
  if (b==p->one) return proof_trans(product_commute(a->symbol,b->symbol),numeral_mul_at(p,b,a));
  if (b->power) return numeral_shift(p,a,b);
  if (a->power || a->rank<b->rank)
    return proof_trans(product_commute(a->symbol,b->symbol),numeral_mul_at(p,b,a));
  NumeralNode *r=a->radix,*h=a->high,*l=a->low;
  Theorem high=numeral_mul_at(p,h,b);
  Theorem shifted=numeral_shift(p,numeral_node(p,get_thm(high)->f),r);
  if (l==p->zero) {
    Theorem t=product_exchange(h->symbol,r->symbol,b->symbol);
    t=proof_trans(proof_congruence(p->mul,numeral_digi_zero(a->constructor,h->symbol),proof_refl(b->symbol)),t);
    t=proof_trans(t,proof_congruence(p->mul,high,proof_refl(r->symbol)));
    return proof_trans(t,shifted);
  }
  Theorem t=numeral_digi_product(a->constructor,h->symbol,l->symbol,b->symbol);
  high=proof_trans(proof_congruence(p->mul,high,proof_refl(r->symbol)),shifted);
  Theorem low=numeral_mul_at(p,l,b);
  t=proof_trans(t,proof_congruence(p->add,high,low));
  return proof_trans(t,numeral_add_at(p,numeral_node(p,get_thm(high)->f),numeral_node(p,get_thm(low)->f)));
}
typedef struct { NumeralProver *p;NumeralNode *a,*b; } SmallProduct;
static Theorem numeral_small_product_build(void *data) {
  SmallProduct *r=data;++r->p->stats.product_builds;
  return numeral_mul_uncached(r->p,r->a,r->b);
}
static Theorem numeral_mul_at(NumeralProver *p,NumeralNode *a,NumeralNode *b) {
  ScratchMark mark=theory_scratch_mark();++p->stats.multiplications;
  Theorem t=numeral_memo_get(p,NUMERAL_MEMO_MUL,a->symbol,b->symbol);if (t) return t;
  if (p->cache_small && a->rank<2 && b->rank<2) {
    ++p->stats.product_requests;t=p->products[a->small][b->small];
    if (t) { ++p->stats.product_hits;return theory_scratch_return(mark,t); }
    Symbol expected=definition_numeral_u64(p->definitions,a->small*b->small);
    char key[80];snprintf(key,sizeof(key),"lemma.numeral.mul.small.%s/%u/%u","digicons.v1",a->small,b->small);
    SmallProduct request={p,a,b};uint64_t before=p->stats.product_builds;
    t=lemma_require(key,(ThmBody){term(p->mul,a->symbol,b->symbol),expected,X,Y},numeral_small_product_build,&request);
    if (p->stats.product_builds==before) ++p->stats.product_hits;
    p->products[a->small][b->small]=t;
  } else {
    t=numeral_mul_uncached(p,a,b);numeral_memo_put(p,NUMERAL_MEMO_MUL,a->symbol,b->symbol,t);
  }
  numeral_node(p,get_thm(t)->f);
  return theory_scratch_return(mark,t);
}
NumeralProver *numeral_prover_begin(DefinitionState *definitions) {
  theory_require(lemma_store_active(),"numeral prover requires a lemma store");
  arithmetic_prepare(definitions);
  NumeralProver *p=calloc(1,sizeof(*p));theory_require(p!=NULL,"numeral prover");
  p->definitions=definitions;p->cache_small=p->share_work=true;
  p->add=require_integer_add(state);p->mul=require_integer_mul(state);p->square=require_integer_square(state);
  p->zero=numeral_node(p,boolean.False);p->one=numeral_node(p,boolean.True);p->two=numeral_node(p,sets.Two);
  return p;
}
void numeral_prover_prepare(NumeralProver *p) {
  arithmetic_prepare(p->definitions);if (p->prepared) return;
  bool second=false;Symbol succ=require_successor(state);
  p->one_successor=lemma_require("lemma.numeral.successor-zero.v1",(ThmBody){un(succ,boolean.False),boolean.True,X,Y},numeral_successor_base,&second);
  second=true;
  p->two_successor=lemma_require("lemma.numeral.successor-one.v1",(ThmBody){un(succ,boolean.True),sets.Two,X,Y},numeral_successor_base,&second);
  NumeralBase base={p,false};
  p->one_normal=lemma_require("lemma.numeral.one-normal.v1",(ThmBody){un(to_int,boolean.True),boolean.True,X,Y},numeral_base_normal,&base);
  base.second=true;
  p->two_normal=lemma_require("lemma.numeral.two-normal.v1",(ThmBody){un(to_int,sets.Two),sets.Two,X,Y},numeral_base_normal,&base);
  p->one_plus_one=lemma_require("lemma.numeral.one-plus-one.v1",(ThmBody){term(p->add,boolean.True,boolean.True),sets.Two,X,Y},numeral_one_plus_one,p);
  /* Prepare generic block equations once, independently of numeral sizes. */
  proof_recipe_library_template(&numeral_add_blocks_recipe);
  proof_recipe_library_template(&numeral_carry_recipe);
  p->prepared=true;
}
Theorem numeral_prove_add(NumeralProver *p,Symbol a,Symbol b) {
  numeral_prover_prepare(p);
  return numeral_add_at(p,numeral_node(p,a),numeral_node(p,b));
}
/* A power-of-two-width digit block is an affine map of its input.
 * Join equal-width blocks by distributivity, never by evaluating prefixes. */
typedef struct { Theorem law;Symbol radix,value; } BinaryBlock;
/* These raw templates attach a representation to the existing output node.
 * Supplied application facts identify subexpressions without rebuilding any
 * of their parents. Exact equalities are needed only at the public boundary. */
static Theorem binary_leaf_derive(Symbol x,Symbol bit,Symbol unused) {
  (void)unused;Symbol add=require_integer_add(state),mul=require_integer_mul(state);
  Theorem t=proof_congruence(add,product_commute(sets.Two,x),proof_refl(bit));
  return proof_as_application(t,add,term(mul,x,sets.Two),bit);
}
static Theorem binary_shift_derive(Symbol h,Symbol r,Symbol l) {
  Symbol add=require_integer_add(state),mul=require_integer_mul(state),square=require_integer_square(state);
  return proof_as_application(numeral_shift_block(h,r,l),add,term(mul,h,un(square,r)),term(mul,l,r));
}
static Theorem binary_associate_derive(Symbol a,Symbol b,Symbol c) {
  Symbol add=require_integer_add(state);
  return proof_as_application(sum_associate(a,b,c),add,a,term(add,b,c));
}
static BinaryBlock numeral_binary_block(NumeralProver *p,const unsigned char *bits,size_t n) {
  if(n==1){
    theory_require(bits[0]<=1,"binary numeral digit");
    Symbol digit=bits[0]?boolean.True:boolean.False;
    static const ProofRecipe leaf={.name="binary digit representation.v1",.arity=2,.derive=binary_leaf_derive};
    return (BinaryBlock){proof_recipe_apply(&leaf,X,digit,Y),sets.Two,digit};
  }
  BinaryBlock h=numeral_binary_block(p,bits,n/2),l=numeral_binary_block(p,bits+n/2,n/2);
  theory_require(h.radix==l.radix,"equal-width binary blocks");
  Symbol r=h.radix,square=un(p->square,r);
  Theorem outer=proof_application_instantiate_facts(l.law,get_thm(h.law)->out,Y,0,NULL);
  Theorem product=proof_app(p->mul,get_thm(h.law)->out,r);
  static const ProofRecipe shift={.name="binary block shift representation.v1",.arity=3,.derive=binary_shift_derive};
  Symbol args[]={X,r,h.value};Theorem facts[]={h.law,product};
  Theorem changed=proof_recipe_apply_facts(&shift,args,2,facts);
  theory_require(get_thm(changed)->out==get_thm(outer)->x,"binary shift retains child node");
  Theorem packed=numeral_pack(p,numeral_node(p,h.value),numeral_node(p,r),numeral_node(p,l.value));
  Theorem packed_rep=proof_as_application(proof_symm(packed),p->add,term(p->mul,h.value,r),l.value);
  static const ProofRecipe assoc={.name="binary block association representation.v1",.arity=3,.derive=binary_associate_derive};
  Symbol combine[]={term(p->mul,X,square),term(p->mul,h.value,r),l.value};
  Theorem known[]={outer,changed,packed_rep};
  Theorem result=proof_recipe_apply_facts(&assoc,combine,3,known);
  theory_require(get_thm(result)->out==get_thm(outer)->out,"binary association retains parent node");
  return (BinaryBlock){result,square,get_thm(packed)->f};
}
static Theorem numeral_binary_slice(NumeralProver *p,const unsigned char *bits,size_t n) {
  if(!n)return proof_refl(boolean.False);
  size_t split=1;while(split<=(n-1)/2)split*=2;
  size_t high_count=n==1?0:n-split;
  Theorem high=numeral_binary_slice(p,bits,high_count);
  BinaryBlock low=numeral_binary_block(p,bits+high_count,n-high_count);
  Theorem outer=proof_application_instantiate_facts(low.law,get_thm(high)->out,Y,0,NULL);
  Theorem product=proof_app(p->mul,get_thm(high)->out,low.radix);
  Theorem changed=proof_rewrite_arguments(product,high,proof_refl(low.radix));
  /* The outer application still mentions the very same product node. */
  Theorem packed=numeral_pack(p,numeral_node(p,get_thm(high)->f),numeral_node(p,low.radix),numeral_node(p,low.value));
  Theorem canonical=proof_as_application(proof_symm(packed),p->add,term(p->mul,get_thm(high)->f,low.radix),low.value);
  Theorem represented=proof_rewrite_arguments(canonical,proof_equation_symm(changed),proof_refl(low.value));
  Theorem result=theory_scratch_reserve(3);
  unique_out(outer,represented,result,result+1);
  return result;
}
Theorem numeral_prove_binary(NumeralProver *p,const unsigned char *bits,size_t count) {
  numeral_prover_prepare(p);
  NumeralProofStats before=p->stats;
  Theorem t=numeral_binary_slice(p,bits,count);
  theory_require(p->stats.additions==before.additions && p->stats.multiplications==before.multiplications,
    "binary rearrangement must not evaluate numeral arithmetic");
  return t;
}
void numeral_prover_prepare_mul(NumeralProver *p) {
  numeral_prover_prepare(p);if (p->mul_prepared) return;
  proof_recipe_library_template(&numeral_product_block_recipe);
  proof_recipe_library_template(&numeral_shift_block_recipe);
  proof_recipe_library_template(&numeral_join_recipe);
  p->mul_prepared=true;
}
Theorem numeral_prove_mul(NumeralProver *p,Symbol a,Symbol b) {
  numeral_prover_prepare_mul(p);
  NumeralNode *x=numeral_node(p,a),*y=numeral_node(p,b);
  if (!p->share_work || (x->rank<2 && y->rank<2)) return numeral_mul_at(p,x,y);
  ScratchMark mark=theory_scratch_mark();
  if (!p->memo) {
    p->memo=calloc(NUMERAL_MEMO_CAPACITY,sizeof(*p->memo));
    theory_require(p->memo!=NULL,"numeral work cache");
  }
  p->memo_active=true;
  Theorem t=numeral_mul_at(p,x,y);
  /* Copy just the final equality out of the disposable cache. The subproofs
   * can then be released without retaining any large-product theorem. */
  if (p->memo_count) {
    Theorem u=proof_refl(X),v=proof_refl(Y),out=proof_refl(get_thm(t)->out),copy=theory_scratch_reserve(1);
    theory_require(rule_substitute1(t,u,v,out,copy),"numeral product result");t=copy;
    for (size_t i=0;i<NUMERAL_MEMO_CAPACITY;++i) if (p->memo[i].proof) theory_release(p->memo[i].proof);
    memset(p->memo,0,NUMERAL_MEMO_CAPACITY*sizeof(*p->memo));p->memo_count=0;
  }
  p->memo_active=false;
  return theory_scratch_return(mark,t);
}
NumeralProofStats numeral_prover_stats(const NumeralProver *p) { return p->stats; }
void numeral_prover_cache_small(NumeralProver *p,bool enabled) { p->cache_small=enabled; }
void numeral_prover_share_work(NumeralProver *p,bool enabled) { p->share_work=enabled; }
void numeral_prover_end(NumeralProver *p) {
  for (unsigned i=0;i<256;++i) if (p->normals[i].proof) theory_release(p->normals[i].proof);
  if (p->last_leq) theory_release(p->last_leq);
  free(p->memo);
  theory_roots_end(p->roots);free(p->root_symbols);free(p->table);
  while (p->nodes) { NumeralNode *next=p->nodes->next;if (p->nodes->natural) theory_release(p->nodes->natural);if (p->nodes->positive) theory_release(p->nodes->positive);if (p->nodes->block_form) theory_release(p->nodes->block_form);free(p->nodes);p->nodes=next; }
  free(p);
}

/* Signed arithmetic reuses the nonnegative small tables and only proves the
 * surrounding group identities. In particular subtraction is witnessed by
 * an addition, so there is no second implementation of numeral borrowing. */
static Theorem numeral_signed_chain(Theorem a,Theorem b) {
  if (get_thm(a)->f!=get_thm(b)->out)
    a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Symbol numeral_magnitude(NumeralProver *p,Symbol value,bool *negative) {
  ThmBody h;*negative=group_head(value,require_integer_neg(state),&h);
  Symbol magnitude=*negative?h.x:value;
  numeral_node(p,magnitude);
  theory_require(!*negative || magnitude!=boolean.False,"canonical negative numeral is nonzero");
  return magnitude;
}
static Theorem numeral_signed_cancel(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_integer_add(state),minus=require_integer_neg(state);
  return group_equal(term(add,term(add,a,b),un(minus,a)),un(to_int,b));
}
static Theorem numeral_signed_negative_difference(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_integer_add(state),minus=require_integer_neg(state);
  return group_equal(term(add,a,un(minus,term(add,a,b))),un(minus,b));
}
/* Sign laws expose the exact operation expected by the magnitude evaluator.
 * Definitional alignment belongs to template preparation, not each numeral. */
static Theorem numeral_sign_law_derive(Symbol kind,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),neg=require_integer_neg(state);
  Symbol na=un(neg,a),nb=un(neg,b),lhs,rhs;Theorem t;
  if (kind==0) {
    lhs=term(mul,na,b);rhs=un(neg,term(mul,a,b));
    t=exact_arithmetic("int-mul-neg-left",a,b);
  } else if (kind==1) {
    lhs=term(mul,a,nb);rhs=un(neg,term(mul,a,b));
    t=numeral_signed_chain(exact_arithmetic("int-mul-comm",a,nb),exact_arithmetic("int-mul-neg-left",b,a));
    t=numeral_signed_chain(t,proof_diagonal_congruence(neg,product_commute(b,a)));
  } else if (kind==2) {
    lhs=term(mul,na,nb);rhs=term(mul,a,b);
    t=exact_arithmetic("int-mul-neg-left",a,nb);
    Theorem inside=numeral_signed_chain(exact_arithmetic("int-mul-comm",a,nb),exact_arithmetic("int-mul-neg-left",b,a));
    inside=numeral_signed_chain(inside,proof_diagonal_congruence(neg,product_commute(b,a)));
    t=numeral_signed_chain(t,proof_diagonal_congruence(neg,inside));
    t=numeral_signed_chain(t,exact_arithmetic("int-neg-involution",rhs,rhs));
    t=numeral_signed_chain(t,known_integer_normalized(rhs));
  } else {
    theory_require(kind==3,"signed arithmetic lemma kind");
    lhs=term(add,na,nb);rhs=un(neg,term(add,a,b));
    t=proof_symm(exact_arithmetic("int-neg-add",a,b));
  }
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
  return kind==2?proof_as_application(t,mul,a,b):proof_as_application(t,neg,term(kind==3?add:mul,a,b),term(kind==3?add:mul,a,b));
}
static Theorem numeral_sign_law(unsigned kind,Symbol a,Symbol b) {
  proof_recipes_add_constructor(require_integer_add(state));
  proof_recipes_add_constructor(require_integer_mul(state));
  proof_recipes_add_constructor(require_integer_neg(state));
  ProofRecipe recipe={.name="numeral sign interface.v1",.arity=2,
    .derive_for=numeral_sign_law_derive,.parameter=kind};
  return proof_equation(proof_recipe_apply(&recipe,a,b,Y));
}
static Theorem numeral_signed_negate(Theorem equality) {
  Symbol minus=require_integer_neg(state);Theorem t=proof_diagonal_congruence(minus,equality);
  if (get_thm(equality)->f==boolean.False) t=numeral_signed_chain(t,exact_arithmetic("int-neg-zero",X,Y));
  return t;
}
static Theorem numeral_signed_add_uncached(NumeralProver *p,Symbol a,Symbol b) {
  proof_recipes_add_constructor(require_integer_add(p->definitions));
  proof_recipes_add_constructor(require_integer_neg(p->definitions));
  numeral_prover_prepare(p);ScratchMark mark=theory_scratch_mark();
  bool na,nb;Symbol ma=numeral_magnitude(p,a,&na),mb=numeral_magnitude(p,b,&nb),minus=require_integer_neg(state);
  Theorem t;
  if (!na && !nb) t=numeral_prove_add(p,a,b);
  else if (na && nb) {
    t=numeral_sign_law(3,ma,mb);
    t=proof_trans(t,numeral_signed_negate(numeral_prove_add(p,ma,mb)));
  } else {
    Symbol pos=na?b:a,mag=na?ma:mb;
    int comparison=numeral_compare(p,pos,mag);
    Symbol d=numeral_difference(p,comparison<0?mag:pos,comparison<0?pos:mag);
    if (comparison>=0) {
      Theorem sum=numeral_prove_add(p,mag,d);
      t=proof_congruence(p->add,proof_symm(sum),proof_refl(un(minus,mag)));
      const ProofRecipe recipe={.name="numeral signed cancel.v1",.arity=2,.equation=true,.derive=numeral_signed_cancel};
      t=proof_trans(t,proof_recipe_apply(&recipe,mag,d,Y));
      t=proof_trans(t,numeral_normal(p,numeral_node(p,d)));
    } else {
      Theorem sum=numeral_prove_add(p,pos,d);
      t=proof_congruence(p->add,proof_refl(pos),proof_diagonal_congruence(minus,proof_symm(sum)));
      const ProofRecipe recipe={.name="numeral signed negative difference.v1",.arity=2,.equation=true,.derive=numeral_signed_negative_difference};
      t=proof_trans(t,proof_recipe_apply(&recipe,pos,d,Y));
    }
    if (na) t=proof_trans(sum_commute(a,b),t);
  }
  Symbol requested=term(p->add,a,b);
  theory_require(get_thm(t)->out==requested,"signed addition interface");
  return theory_scratch_return(mark,t);
}
Theorem numeral_prove_negate(NumeralProver *p,Symbol value) {
  numeral_prover_prepare(p);bool negative;
  Symbol magnitude=numeral_magnitude(p,value,&negative),minus=require_integer_neg(state);
  if (value==boolean.False) return exact_arithmetic("int-neg-zero",X,Y);
  if (!negative) return proof_refl(un(minus,value));
  return numeral_signed_chain(exact_arithmetic("int-neg-involution",magnitude,magnitude),
                              numeral_prove_to_int(p,magnitude));
}
static Theorem numeral_signed_mul_uncached(NumeralProver *p,Symbol a,Symbol b) {
  numeral_prover_prepare_mul(p);ScratchMark mark=theory_scratch_mark();
  bool na,nb;Symbol ma=numeral_magnitude(p,a,&na),mb=numeral_magnitude(p,b,&nb);
  Theorem magnitude=numeral_prove_mul(p,ma,mb),t;
  if (!na && !nb) t=magnitude;
  else {
    t=numeral_sign_law(na?(nb?2:0):1,ma,mb);
    t=proof_trans(t,na && nb?magnitude:numeral_signed_negate(magnitude));
  }
  theory_require(get_thm(t)->out==term(p->mul,a,b),"signed multiplication interface");
  return theory_scratch_return(mark,t);
}
/* Cache only bounded operand pairs; the result may be larger than 16.
 * Existing natural tables already cover nonnegative operands below 16. */
typedef struct { NumeralProver *p;Symbol a,b;bool multiply; } SignedCalculation;
static Theorem numeral_signed_build(void *data) {
  SignedCalculation *r=data;++r->p->stats.signed_builds;
  return r->multiply?numeral_signed_mul_uncached(r->p,r->a,r->b):numeral_signed_add_uncached(r->p,r->a,r->b);
}
static bool numeral_signed_small_value(NumeralProver *p,Symbol a,int *value) {
  bool negative;Symbol magnitude=numeral_magnitude(p,a,&negative);
  NumeralNode *n=numeral_node(p,magnitude);
  if (n->rank<2) *value=(int)n->small;
  else if (magnitude==definition_numeral_u64(p->definitions,16)) *value=16;
  else return false;
  if (negative) *value=-*value;
  return true;
}
static Theorem numeral_signed_calculate(NumeralProver *p,Symbol a,Symbol b,bool multiply) {
  numeral_prover_prepare(p);ScratchMark mark=theory_scratch_mark();
  SignedCalculation request={p,a,b,multiply};int x,y;Theorem t;
  if (!p->cache_small || !numeral_signed_small_value(p,a,&x) || !numeral_signed_small_value(p,b,&y) ||
      (x>=0 && x<16 && y>=0 && y<16))
    return theory_scratch_return(mark,multiply?numeral_signed_mul_uncached(p,a,b):numeral_signed_add_uncached(p,a,b));
  ++p->stats.signed_requests;
  t=p->signed_small[multiply][x+16][y+16];
  if (t) { ++p->stats.signed_hits;return theory_scratch_return(mark,t); }
  int result=multiply?x*y:x+y;
  Symbol expected=definition_numeral_u64(p->definitions,result<0?-result:result);
  if (result<0) expected=un(require_integer_neg(state),expected);
  char key[100];snprintf(key,sizeof(key),"lemma.numeral.signed.%s.%s/%d/%d",multiply?"mul":"add",
    "digicons.v1",x,y);
  uint64_t builds=p->stats.signed_builds;
  t=lemma_require(key,(ThmBody){term(multiply?p->mul:p->add,a,b),expected,X,Y},numeral_signed_build,&request);
  if (p->stats.signed_builds==builds) ++p->stats.signed_hits;
  p->signed_small[multiply][x+16][y+16]=t;
  return theory_scratch_return(mark,t);
}
Theorem numeral_prove_signed_add(NumeralProver *p,Symbol a,Symbol b) { return numeral_signed_calculate(p,a,b,false); }
Theorem numeral_prove_signed_mul(NumeralProver *p,Symbol a,Symbol b) { return numeral_signed_calculate(p,a,b,true); }

Theorem numeral_prove_integer(NumeralProver *p,Symbol n) {
  numeral_prover_prepare(p);bool negative;Symbol magnitude=numeral_magnitude(p,n,&negative);
  if (negative) return align(arith_law("int-neg-closed",magnitude,magnitude),un(integer,n));
  return proof_equation(bool_apply_implication(int_natural_at(n),numeral_prove_natural(p,n)));
}
Theorem numeral_prove_to_int(NumeralProver *p,Symbol n) {
  numeral_prover_prepare(p);bool negative;Symbol magnitude=numeral_magnitude(p,n,&negative);
  return negative?known_integer_normalized(n):numeral_normal(p,numeral_node(p,magnitude));
}
