/* Small propositional schemas over arbitrary Boolean-algebra values. */
#include "boolean-prover.h"
#include "prover/core/recipes.h"
#include "prover/core/library.h"
#include <stdlib.h>
#include "prover/core/cache.h"
#include "prover/core/lemma-store.h"
#include <inttypes.h>
#include <string.h>

typedef struct { Theorem equality;Symbol yes,no; } BoolSplit;

/* Library results and outer-scope scratch identities are borrowed. Own a
 * checked copy so memo cleanup cannot release their storage. */
static Theorem boolean_own(Theorem proof) {
  ScratchMark mark=theory_scratch_mark();ThmBody h=*get_thm(proof);Theorem copy=theory_scratch_reserve(1);
  theory_require(rule_substitute1(proof,proof_refl(h.x),proof_refl(h.y),proof_refl(h.out),copy),"own Boolean certificate");
  theory_retain(copy);theory_scratch_reset(mark);return copy;
}
struct BooleanLemma { Theorem proof;size_t count,arity;size_t *positions; };
static BooleanProverStats boolean_stats;
BooleanProverStats boolean_prover_stats(void) { return boolean_stats; }

typedef struct { Symbol key,other,x,y;Theorem proof;size_t index;bool used; } BooleanEntry;
typedef struct { BooleanEntry *entries;size_t count,capacity; } BooleanMap;
static size_t boolean_hash(Symbol a,Symbol b) {
  uint64_t x=a^(b+UINT64_C(0x9e3779b97f4a7c15)+(a<<6)+(a>>2));
  x^=x>>30;x*=UINT64_C(0xbf58476d1ce4e5b9);x^=x>>27;return (size_t)(x^(x>>31));
}
static BooleanEntry *boolean_entry(BooleanMap *m,Symbol key,Symbol other,bool insert) {
  if (insert && (!m->capacity || m->count>=m->capacity/2)) {
    size_t old=m->capacity,next=old?old*2:32;
    theory_require(next>old && next<=SIZE_MAX/sizeof(*m->entries),"Boolean memo size");
    BooleanEntry *entries=calloc(next,sizeof(*entries));theory_require(entries!=NULL,"Boolean memo allocation");
    for (size_t i=0;i<old;++i) if (m->entries[i].used) {
      BooleanEntry e=m->entries[i];size_t j=boolean_hash(e.key,e.other)&(next-1);
      while (entries[j].used) j=(j+1)&(next-1);
      entries[j]=e;
    }
    free(m->entries);m->entries=entries;m->capacity=next;
  }
  if (!m->capacity) return NULL;
  size_t i=boolean_hash(key,other)&(m->capacity-1);
  while (m->entries[i].used) {
    if (m->entries[i].key==key && m->entries[i].other==other) return m->entries+i;
    i=(i+1)&(m->capacity-1);
  }
  if (!insert) return NULL;
  m->entries[i]=(BooleanEntry){.key=key,.other=other,.used=true};++m->count;return m->entries+i;
}
static void boolean_map_end(BooleanMap *m) {
  for (size_t i=0;i<m->capacity;++i) if (m->entries[i].proof) theory_release(m->entries[i].proof);
  free(m->entries);
}
typedef struct { Symbol op;size_t a,b; } BooleanNode;
typedef struct {
  size_t left,work,arity,count,capacity;
  BooleanStatus status;
  BooleanMap supplied,seen,atoms,normal,split,proved;
  BooleanNode *nodes;size_t *positions;
  Symbol *parameters;Theorem decomposition[3];
} BooleanSearch;
static unsigned boolean_depth_limit = 512;
void boolean_set_depth_limit(unsigned depth) {
  theory_require(depth != 0, "positive Boolean depth limit required");
  boolean_depth_limit = depth;
}
static bool boolean_work(BooleanSearch *s,unsigned depth) {
  if (s->status!=BOOLEAN_PROVED) return false;
  if (!s->left || depth>boolean_depth_limit) { s->status=BOOLEAN_BUDGET_EXCEEDED;return false; }
  --s->left;++s->work;return true;
}
static bool boolean_connective(Symbol s,ThmBody *h) {
  if (s==boolean.Not || s==boolean.And || s==boolean.Or || s==boolean.Impl ||
      prover_library_matches(s,LIB_IFF) || prover_library_matches(s,LIB_XOR)) {
    *h=(ThmBody){s,s,X,s==boolean.Not?X:Y};return true;
  }
  Theorem d=theory_node(s).definition;if (!d) return false;*h=*get_thm(d);
  return h->f==boolean.Not || h->f==boolean.And || h->f==boolean.Or || h->f==boolean.Impl ||
    prover_library_matches(h->f,LIB_IFF) || prover_library_matches(h->f,LIB_XOR);
}
static size_t boolean_shape(BooleanSearch *s,Symbol formula,unsigned depth) {
  if (!boolean_work(s,depth)) return 0;
  BooleanEntry *found=boolean_entry(&s->seen,formula,0,false);if (found) return found->index;
  BooleanNode node={0};
  BooleanEntry *atom=boolean_entry(&s->supplied,formula,0,false);
  if (formula==boolean.True || formula==boolean.False) node.op=formula;
  else if (atom) {
    node.op=X;node.a=s->arity;s->positions[s->arity++]=atom->index;
  } else {
    ThmBody h;
    if (!boolean_connective(formula,&h)) { s->status=BOOLEAN_UNSUPPORTED;return 0; }
    node.op=h.f;node.a=boolean_shape(s,h.x,depth+1);
    node.b=h.f==boolean.Not?node.a:boolean_shape(s,h.y,depth+1);
    if (s->status!=BOOLEAN_PROVED) return 0;
  }
  if (s->count==s->capacity) {
    size_t next=s->capacity?s->capacity*2:32;
    theory_require(next>s->capacity && next<=SIZE_MAX/sizeof(*s->nodes),"Boolean shape size");
    s->nodes=realloc(s->nodes,next*sizeof(*s->nodes));theory_require(s->nodes!=NULL,"Boolean shape allocation");s->capacity=next;
  }
  size_t index=s->count;s->nodes[s->count++]=node;
  boolean_entry(&s->seen,formula,0,true)->index=index;return index;
}
static void boolean_parameters(Symbol *out,size_t n,Symbol root) {
  if (!n) return;
  if (n==1) { *out=root;return; }
  size_t m=(n+1)/2;boolean_parameters(out,m,unary(boolean.P0,root));boolean_parameters(out+m,n-m,unary(boolean.P1,root));
}
static Symbol boolean_pack(const Symbol *a,size_t n) {
  if (!n) return Y;
  if (n==1) return *a;
  size_t m=(n+1)/2;Symbol l=boolean_pack(a,m),r=boolean_pack(a+m,n-m);return term(boolean.Pair,l,r);
}
#include "boolean-algebra.inc"
static Theorem boolean_involution(Symbol a) { return proof_equation_symm(proof_instantiate(boolean.involution,a,Y)); }
static bool boolean_negation(Symbol a,Symbol b) {
  if (a==boolean.True) return b==boolean.False;
  ThmBody h;return boolean_connective(a,&h) && h.f==boolean.Not && h.x==b;
}
static Theorem boolean_reduce(Symbol op,Symbol a,Symbol b) {
  if (op==boolean.Not) {
    if (a==boolean.False) return proof_refl(boolean.True);
    if (a==boolean.True) return boolean_involution(boolean.False);
    ThmBody h;if (boolean_connective(a,&h) && h.f==boolean.Not) return boolean_involution(h.x);
  } else if (op==boolean.And) {
    if (b==boolean.False) return bool_and_false(a);
    if (a==boolean.False) return proof_trans(ba_commute(a,b),bool_and_false(b));
    if (b==boolean.True) return proof_equation_symm(proof_instantiate(boolean.identity,a,Y));
    if (a==boolean.True) return proof_trans(ba_commute(a,b),ba_identity(b));
    if (a==b) return bool_and_idempotent(a);
    if (boolean_negation(b,a)) return proof_equation_symm(proof_instantiate(boolean.complement,a,Y));
    if (boolean_negation(a,b)) return proof_trans(proof_equation(proof_instantiate(boolean.commutative,a,b)),proof_equation_symm(proof_instantiate(boolean.complement,b,Y)));
  } else if (op==boolean.Or) {
    if (b==boolean.False) return bool_or_false(a);
    if (a==boolean.False) return proof_trans(bool_or_commutative(a,b),bool_or_false(b));
    if (b==boolean.True) return bool_or_true(a);
    if (a==boolean.True) return proof_trans(bool_or_commutative(a,b),bool_or_true(b));
    if (a==b) return bool_or_idempotent(a);
    if (boolean_negation(b,a)) return bool_or_complement(a);
    if (boolean_negation(a,b)) return proof_trans(bool_or_commutative(a,b),bool_or_complement(b));
  }
  return proof_refl(term(op,a,b));
}
static Theorem boolean_normal(BooleanSearch *s,Symbol formula,unsigned depth) {
  if (!boolean_work(s,depth)) return 0;
  BooleanEntry *e=boolean_entry(&s->normal,formula,0,false);if (e) { ++boolean_stats.memo_hits;return e->proof; }
  ScratchMark mark=theory_scratch_mark();Theorem result;
  if (formula==boolean.True || formula==boolean.False || boolean_entry(&s->atoms,formula,0,false)) result=proof_refl(formula);
  else {
    ThmBody h;theory_require(boolean_connective(formula,&h),"formal Boolean connective");
    Theorem a=boolean_normal(s,h.x,depth+1),b=0;
    if (!a) { theory_scratch_reset(mark);return 0; }
    /* A decisive operand makes the entire other operand irrelevant. */
    Symbol av=get_thm(a)->f;
    bool decisive=(h.f==boolean.And && av==boolean.False) || (h.f==boolean.Or && av==boolean.True);
    b=h.f==boolean.Not?a:decisive?proof_refl(h.y):boolean_normal(s,h.y,depth+1);
    if (!b) { theory_scratch_reset(mark);return 0; }
    result=proof_congruence(h.f,a,b);
    if (get_thm(result)->out!=formula) result=proof_trans(proof_equation(theory_node(formula).definition),result);
    Symbol bv=get_thm(b)->f;
    if (h.f==boolean.Not || h.f==boolean.And || h.f==boolean.Or) result=proof_trans(result,boolean_reduce(h.f,av,bv));
    else {
      Theorem expanded=proof_expand(h.f,av,bv);
      Theorem reduced=boolean_normal(s,get_thm(expanded)->f,depth+1);
      if (!reduced) { theory_scratch_reset(mark);return 0; }
      result=proof_trans(result,proof_trans(expanded,reduced));
    }
  }
  boolean_entry(&s->normal,formula,0,true)->proof=boolean_own(result);
  return theory_scratch_return(mark,result);
}
static BoolSplit boolean_split(BooleanSearch *s,Symbol formula,Symbol atom,unsigned depth) {
  if (!boolean_work(s,depth)) return (BoolSplit){0};
  BooleanEntry *e=boolean_entry(&s->split,formula,atom,false);
  if (e) { ++boolean_stats.memo_hits;return (BoolSplit){e->proof,e->x,e->y}; }
  ScratchMark mark=theory_scratch_mark();BoolSplit result;
  if (formula==atom) {
    Theorem yes=ba_identity(atom),no=bool_and_false(BN(atom));
    Theorem eq=proof_trans(proof_congruence(boolean.Or,yes,no),bool_or_false(atom));
    result=(BoolSplit){proof_symm(eq),boolean.True,boolean.False};
  } else if (formula==boolean.True || formula==boolean.False || boolean_entry(&s->atoms,formula,0,false))
    result=(BoolSplit){proof_symm(boolean_selection_diagonal(atom,formula)),formula,formula};
  else {
    ThmBody h;theory_require(boolean_connective(formula,&h),"split Boolean connective");
    BoolSplit a=boolean_split(s,h.x,atom,depth+1),b={0};
    if (a.equality) b=h.f==boolean.Not?a:boolean_split(s,h.y,atom,depth+1);
    if (!b.equality) { theory_scratch_reset(mark);return (BoolSplit){0}; }
    Theorem eq=proof_congruence(h.f,a.equality,b.equality);
    eq=proof_trans(eq,boolean_selection_congruence(h.f,atom,a.yes,a.no,b.yes,b.no,s->decomposition));
    Symbol yes=term(h.f,a.yes,b.yes),no=term(h.f,a.no,b.no);
    Theorem y=boolean_normal(s,yes,depth+1),n=0;if (y) n=boolean_normal(s,no,depth+1);
    if (!n) { theory_scratch_reset(mark);return (BoolSplit){0}; }
    eq=proof_trans(eq,boolean_selection_rewrite(atom,y,n));
    result=(BoolSplit){eq,get_thm(y)->f,get_thm(n)->f};
  }
  e=boolean_entry(&s->split,formula,atom,true);e->proof=boolean_own(result.equality);e->x=result.yes;e->y=result.no;
  result.equality=theory_scratch_return(mark,result.equality);return result;
}
static Symbol boolean_choose(BooleanSearch *s,Symbol formula) {
  /* Normal forms contain only Not/And/Or and the registered opaque atoms.
   * Following one child suffices: constant-only subtrees were reduced. */
  for (;;) {
    if (boolean_entry(&s->atoms,formula,0,false)) return formula;
    ThmBody h;theory_require(boolean_connective(formula,&h),"residual Boolean atom");formula=h.x;
  }
}
static Theorem boolean_search(BooleanSearch *s,Symbol formula,unsigned depth) {
  if (!boolean_work(s,depth)) return 0;
  BooleanEntry *e=boolean_entry(&s->proved,formula,0,false);if (e) { ++boolean_stats.memo_hits;return e->proof; }
  ScratchMark mark=theory_scratch_mark();Theorem norm=boolean_normal(s,formula,0);
  if (!norm) { theory_scratch_reset(mark);return 0; }
  Symbol reduced=get_thm(norm)->f;Theorem result;
  if (reduced==boolean.False) { s->status=BOOLEAN_NOT_TAUTOLOGY;theory_scratch_reset(mark);return 0; }
  if (reduced==boolean.True) { ++boolean_stats.closed_branches;result=norm; }
  else if (reduced!=formula) {
    Theorem sub=boolean_search(s,reduced,depth+1);
    if (!sub) { theory_scratch_reset(mark);return 0; }
    result=proof_trans(norm,sub);
  } else {
    Symbol atom=boolean_choose(s,reduced);++boolean_stats.splits;
    BoolSplit split=boolean_split(s,reduced,atom,0);
    Theorem yes=0,no=0;
    if (split.equality) yes=boolean_search(s,split.yes,depth+1);
    if (yes) no=split.yes==split.no?yes:boolean_search(s,split.no,depth+1);
    if (!no) { theory_scratch_reset(mark);return 0; }
    result=proof_trans(split.equality,boolean_selection_rewrite(atom,yes,no));
    result=proof_trans(result,boolean_selection_diagonal(atom,boolean.True));
  }
  boolean_entry(&s->proved,formula,0,true)->proof=boolean_own(result);
  return theory_scratch_return(mark,result);
}
static void boolean_search_end(BooleanSearch *s) {
  boolean_stats.work+=s->work;
  boolean_map_end(&s->supplied);boolean_map_end(&s->seen);boolean_map_end(&s->atoms);
  boolean_map_end(&s->normal);boolean_map_end(&s->split);boolean_map_end(&s->proved);
  free(s->nodes);free(s->positions);free(s->parameters);
  for (size_t i=0;i<3;++i) if (s->decomposition[i]) theory_release(s->decomposition[i]);
}
BooleanStatus boolean_lemma_acquire(Symbol formula,size_t count,const Symbol *atoms,size_t budget,BooleanLemma **out) {
  theory_require(out && (!count || atoms),"Boolean lemma arguments");*out=NULL;
  ScratchMark mark=theory_scratch_mark();BooleanSearch s={.left=budget,.status=BOOLEAN_PROVED};
  if (count>budget || count>SIZE_MAX/sizeof(size_t)) return BOOLEAN_BUDGET_EXCEEDED;
  s.positions=calloc(count?count:1,sizeof(*s.positions));theory_require(s.positions!=NULL,"Boolean parameter positions");
  for (size_t i=0;i<count;++i) { theory_require(atoms[i]<theory_symbol_count(),"Boolean atom symbol");
    if (!boolean_entry(&s.supplied,atoms[i],0,false)) boolean_entry(&s.supplied,atoms[i],0,true)->index=i;
  }
  size_t root=boolean_shape(&s,formula,0);
  if (s.status!=BOOLEAN_PROVED) { BooleanStatus status=s.status;boolean_search_end(&s);theory_scratch_reset(mark);return status; }
  /* Keep formal leaves away from bare X/Y: otherwise Impl(X,Y) is the
   * operator itself, so unfolding it can intern back to the same symbol. */
  size_t slots=s.arity<3?3:s.arity;
  s.parameters=calloc(slots,sizeof(Symbol));
  Symbol *values=calloc(s.count,sizeof(Symbol));theory_require(s.parameters && values,"Boolean formal parameters");
  size_t left=(slots+1)/2;boolean_parameters(s.parameters,left,X);boolean_parameters(s.parameters+left,slots-left,Y);
  for (size_t i=0;i<s.arity;++i) { boolean_entry(&s.atoms,s.parameters[i],0,true)->index=i; }
  for (size_t i=0;i<s.count;++i) {
    BooleanNode n=s.nodes[i];values[i]=n.op==X?s.parameters[n.a]:n.op==boolean.True || n.op==boolean.False?n.op:term(n.op,values[n.a],values[n.b]);
  }
  Symbol formal=values[root];free(values);
  ProofCacheKey cache={PROOF_CACHE_BOOLEAN_SCHEMA,formal,s.arity,0};uint64_t started=proof_cache_stats().requests;
  ThmBody expected={boolean.True,formal,X,Y};char key[128];
  snprintf(key,sizeof(key),"lemma.boolean.shape.v1/%zu/%" PRIu64,s.arity,formal);
  Theorem proof=proof_cache_get(cache);if (!proof) proof=lemma_find(key,&expected);
  if (proof) ++boolean_stats.cache_hits;
  else {
    ++boolean_stats.builds;Theorem equality=boolean_search(&s,formal,0);
    if (equality) { proof=proof_symm(equality);proof_cache_put(cache,proof,started); }
  }
  if (proof) {
    lemma_store_publish(key,proof);
    BooleanLemma *lemma=malloc(sizeof(*lemma));theory_require(lemma!=NULL,"Boolean lemma handle");
    *lemma=(BooleanLemma){boolean_own(proof),count,s.arity,s.positions};s.positions=NULL;*out=lemma;
  }
  BooleanStatus status=s.status;boolean_search_end(&s);theory_scratch_reset(mark);return status;
}
Theorem boolean_lemma_apply(const BooleanLemma *lemma,size_t count,const Symbol *arguments) {
  theory_require(lemma && count==lemma->count && (!count || arguments),"Boolean lemma signature");
  ScratchMark mark=theory_scratch_mark();size_t n=lemma->arity;
  Symbol *args=calloc(n?n:1,sizeof(Symbol));theory_require(args!=NULL,"Boolean lemma instance");
  for (size_t i=0;i<n;++i) { args[i]=arguments[lemma->positions[i]];theory_require(args[i]<theory_symbol_count(),"Boolean lemma argument"); }
  size_t left=(n+1)/2;Symbol x=X,y=Y;
  if (n && n<3) x=term(boolean.Pair,args[0],n==2?args[1]:Y);
  else if (n) { x=boolean_pack(args,left);y=boolean_pack(args+left,n-left); }
  Theorem result=proof_template_instantiate(lemma->proof,x,y);
  if (result==lemma->proof) {
    ThmBody h=*get_thm(result);Theorem copy=theory_scratch_reserve(1);
    theory_require(rule_substitute1(result,proof_refl(h.x),proof_refl(h.y),proof_refl(h.out),copy),"Boolean lemma instance lifetime");result=copy;
  }
  free(args);return theory_scratch_return(mark,result);
}
void boolean_lemma_release(BooleanLemma *lemma) { if (lemma) { theory_release(lemma->proof);free(lemma->positions);free(lemma); } }
static Theorem boolean_align(Symbol original,Symbol canonical) {
  if (original==canonical) return proof_refl(original);
  ScratchMark mark=theory_scratch_mark();ThmBody a,b;
  theory_require(boolean_connective(original,&a) && boolean_connective(canonical,&b) && a.f==b.f,"Boolean instance shape");
  Theorem x=boolean_align(a.x,b.x),y=a.f==boolean.Not?x:boolean_align(a.y,b.y);
  Theorem t=proof_congruence(a.f,x,y);
  if (get_thm(t)->out!=original) t=proof_trans(proof_equation(theory_node(original).definition),t);
  return theory_scratch_return(mark,t);
}
BooleanStatus boolean_prove(Symbol formula,size_t count,const Symbol *atoms,size_t budget,Theorem *out) {
  theory_require(out && (!count || atoms),"Boolean prover arguments");*out=0;
  ScratchMark mark=theory_scratch_mark();BooleanLemma *lemma=NULL;
  BooleanStatus status=boolean_lemma_acquire(formula,count,atoms,budget,&lemma);
  if (status==BOOLEAN_PROVED) {
    Theorem proof=boolean_lemma_apply(lemma,count,atoms);
    proof=proof_trans(proof,proof_symm(boolean_align(formula,get_thm(proof)->f)));
    boolean_lemma_release(lemma);*out=theory_scratch_return(mark,proof);
  } else theory_scratch_reset(mark);
  return status;
}
/* Association is a semilattice proof, not a truth-table search. Descend once
 * through each tree, then reconstruct the other tree from the resulting leaf
 * inequalities. This is linear in the traversed occurrences, even when one
 * tree is balanced and the other is a long spine. The two small schemas are
 * shared across problems; their arguments (including whole subtrees) stay
 * opaque during instantiation. */
static Theorem association_left(Symbol op,Symbol root,Symbol a,Symbol b) {
  Symbol node=term(op,a,b),d=term(op,root,node),atoms[]={root,a,b};
  return proof_as_application(boolean_equation(d,term(op,d,a),3,atoms),op,d,a);
}
static Theorem association_right(Symbol op,Symbol root,Symbol a,Symbol b) {
  Symbol node=term(op,a,b),d=term(op,root,node),atoms[]={root,a,b};
  return proof_as_application(boolean_equation(d,term(op,d,b),3,atoms),op,d,b);
}
static Theorem association_conjoin(Symbol op,Symbol root,Symbol a,Symbol b) {
  Theorem law=op==boolean.And ? proof_equation(proof_instantiate3(boolean.associative,root,a,b)) :
    bool_or_associative(root,a,b);
  return proof_as_application(law,op,root,term(op,a,b));
}
static bool association_binary(Symbol s,Symbol op,ThmBody *h) {
  return boolean_connective(s,h) && h->f==op;
}
typedef struct { Symbol *items;size_t count,capacity; } AssociationLeaves;
static bool association_leaves(Symbol s,Symbol op,AssociationLeaves *leaves,size_t *work,unsigned depth) {
  if (!*work || depth>boolean_depth_limit) return false;
  --*work;
  ThmBody h;
  if (association_binary(s,op,&h))
    return association_leaves(h.x,op,leaves,work,depth+1) &&
           association_leaves(h.y,op,leaves,work,depth+1);
  if (leaves->count==leaves->capacity) {
    size_t n=leaves->capacity ? leaves->capacity*2 : 16;
    theory_require(n>leaves->capacity && n<=SIZE_MAX/sizeof(Symbol),"association leaves capacity");
    leaves->items=realloc(leaves->items,n*sizeof(Symbol));
    theory_require(leaves->items!=NULL,"association leaves allocation");leaves->capacity=n;
  }
  leaves->items[leaves->count++]=s;return true;
}
static void association_descend(Symbol s,Symbol op,Theorem parent,Theorem *leaves,size_t *at) {
  ThmBody h;
  if (!association_binary(s,op,&h)) { leaves[(*at)++]=parent;return; }
  ProofRecipe left={.name="Boolean association descent left.v1",.arity=3,.parameter=op,.derive_for=association_left};
  ProofRecipe right={.name="Boolean association descent right.v1",.arity=3,.parameter=op,.derive_for=association_right};
  Symbol args[]={get_thm(parent)->out,h.x,h.y};
  Theorem definition=theory_node(s).definition,facts[]={parent,definition};
  /* Bare And/Or are applications to X,Y, without a definition of that call. */
  size_t count=s==op ? 1 : 2;
  Theorem a=proof_recipe_apply_facts(&left,args,count,facts);
  Theorem b=proof_recipe_apply_facts(&right,args,count,facts);
  association_descend(h.x,op,a,leaves,at);association_descend(h.y,op,b,leaves,at);
}
static Theorem association_build(Symbol s,Symbol op,const Theorem *leaves,size_t *at) {
  ThmBody h;
  if (!association_binary(s,op,&h)) return leaves[(*at)++];
  Theorem a=association_build(h.x,op,leaves,at),b=association_build(h.y,op,leaves,at);
  Symbol args[]={get_thm(a)->out,h.x,h.y};Theorem facts[]={a,b};
  ProofRecipe recipe={.name="Boolean association combine.v1",.arity=3,.parameter=op,.derive_for=association_conjoin};
  Theorem result=proof_recipe_apply_facts(&recipe,args,2,facts);
  if (get_thm(result)->y!=s)
    result=proof_rewrite_arguments(result,proof_refl(args[0]),proof_equation_symm(theory_node(s).definition));
  return result;
}
/* A change of leaves does not require two semilattice derivations when the
 * surrounding association already agrees. Check the shape without emitting
 * proof, then lift the checked leaf equalities by ordinary congruence. */
static bool association_same_shape(Symbol a,Symbol b,Symbol op,size_t *work,unsigned depth) {
  if(a==b)return true;
  if(!*work || depth>boolean_depth_limit)return false;
  --*work;
  ThmBody x,y;bool left=association_binary(a,op,&x),right=association_binary(b,op,&y);
  if(left!=right)return false;
  return !left || (association_same_shape(x.x,y.x,op,work,depth+1) &&
                   association_same_shape(x.y,y.y,op,work,depth+1));
}
static Theorem association_congruence(Symbol a,Symbol b,Symbol op,const Theorem *equalities,size_t *at) {
  ThmBody x,y;
  if(!association_binary(a,op,&x))return equalities[(*at)++];
  theory_require(association_binary(b,op,&y),"matching association shape");
  Theorem first=association_congruence(x.x,y.x,op,equalities,at);
  Theorem second=association_congruence(x.y,y.y,op,equalities,at);
  Theorem result=proof_congruence(op,first,second);
  if(get_thm(result)->out!=a)result=proof_trans(proof_equation(theory_node(a).definition),result);
  if(get_thm(result)->f!=b)result=proof_trans(result,proof_equation_symm(theory_node(b).definition));
  return result;
}
static Theorem association_direction(Symbol a,Symbol b,Symbol op,size_t count,const Theorem *equalities,bool reverse) {
  Theorem *leaves=calloc(count,sizeof(*leaves));theory_require(leaves!=NULL,"association proof leaves");
  Theorem initial=proof_symm(op==boolean.And?bool_and_idempotent(a):bool_or_idempotent(a));
  initial=proof_as_application(initial,op,a,a);
  size_t at=0;association_descend(a,op,initial,leaves,&at);
  theory_require(at==count,"association source leaves");
  for (size_t i=0;i<count;++i) {
    Theorem same=reverse?proof_symm(equalities[i]):equalities[i];
    leaves[i]=proof_rewrite_arguments(leaves[i],proof_refl(a),same);
  }
  at=0;Theorem result=association_build(b,op,leaves,&at);free(leaves);
  theory_require(at==count,"association target leaves");return result;
}
/* Small rotations need only associativity, not two complete semilattice
 * descents. Limit this path to four leaves: large trees retain the linear
 * descent algorithm rather than repeated spine reconstruction. */
static Theorem association_small_spine(Symbol s,Symbol op) {
  ThmBody h;
  if(!association_binary(s,op,&h))return proof_refl(s);
  Theorem a=association_small_spine(h.x,op),b=association_small_spine(h.y,op);
  Theorem t=proof_congruence(op,a,b);
  if(get_thm(t)->out!=s)t=proof_trans(proof_equation(theory_node(s).definition),t);
  ThmBody left;
  if(association_binary(get_thm(a)->f,op,&left)) {
    Theorem rotation=op==boolean.And?
      proof_equation(proof_instantiate3(boolean.associative,left.x,left.y,get_thm(b)->f)):
      bool_or_associative(left.x,left.y,get_thm(b)->f);
    t=proof_trans(t,rotation);
    Theorem tail=association_small_spine(term(op,left.y,get_thm(b)->f),op);
    t=proof_trans(t,proof_congruence(op,proof_refl(left.x),tail));
  }
  return t;
}
static Theorem association_match(Symbol a,Symbol b,size_t *work,unsigned depth,BooleanMap *memo,
                                 BooleanCompare compare,void *data) {
  if (a==b) return proof_refl(a);
  if (!*work || depth>boolean_depth_limit) return 0;
  --*work;
  BooleanEntry *entry=boolean_entry(memo,a,b,false);if(entry)return entry->proof;
  ThmBody x,y;
  ScratchMark mark=theory_scratch_mark();Theorem result=0;
  if (!boolean_connective(a,&x) || !boolean_connective(b,&y) || x.f!=y.f) {
    if(compare)result=compare(a,b,data);
    if(result) {
      ThmBody expected={a,b,X,Y};
      theory_require(!memcmp(get_thm(result),&expected,sizeof(expected)),"association leaf equality");
    }
  } else if ((x.f==boolean.And || x.f==boolean.Or) && x.x!=y.x && x.y!=y.y) {
    AssociationLeaves left={0},right={0};Theorem *equalities=NULL;
    bool ok=association_leaves(a,x.f,&left,work,depth) && association_leaves(b,x.f,&right,work,depth);
    if (ok && left.count==right.count) {
      equalities=calloc(left.count,sizeof(*equalities));theory_require(equalities!=NULL,"association equalities");
      for (size_t i=0;i<left.count && ok;++i) {
        equalities[i]=association_match(left.items[i],right.items[i],work,depth+1,memo,compare,data);
        ok=equalities[i]!=0;
      }
      if (ok && association_same_shape(a,b,x.f,work,depth)) {
        size_t at=0;
        result=association_congruence(a,b,x.f,equalities,&at);
        theory_require(at==left.count,"association congruence leaves");
      } else if (ok) {
        if(left.count<=4) {
          Theorem first=association_small_spine(a,x.f),second=association_small_spine(b,x.f);
          size_t at=0;
          Theorem middle=association_congruence(get_thm(first)->f,get_thm(second)->f,x.f,equalities,&at);
          theory_require(at==left.count,"small association leaves");
          result=proof_trans(first,proof_trans(middle,proof_symm(second)));
        } else {
          Theorem forward=association_direction(a,b,x.f,left.count,equalities,false);
          Theorem reverse=association_direction(b,a,x.f,left.count,equalities,true);
          Theorem commute=x.f==boolean.And ? proof_equation(proof_instantiate(boolean.commutative,a,b)) : bool_or_commutative(a,b);
          result=proof_trans(proof_equation(forward),proof_trans(commute,proof_equation_symm(reverse)));
        }
      }
    }
    free(equalities);free(left.items);free(right.items);
  } else {
    Theorem first=association_match(x.x,y.x,work,depth+1,memo,compare,data);
    Theorem second=first ? (x.x==x.y && y.x==y.y ? first : association_match(x.y,y.y,work,depth+1,memo,compare,data)) : 0;
    if (second) {
      result=proof_congruence(x.f,first,second);
      if(get_thm(result)->out!=a)result=proof_trans(proof_equation(theory_node(a).definition),result);
      if(get_thm(result)->f!=b)result=proof_trans(result,proof_equation_symm(theory_node(b).definition));
    }
  }
  if(!result){theory_scratch_reset(mark);return 0;}
  boolean_entry(memo,a,b,true)->proof=boolean_own(result);
  return theory_scratch_return(mark,result);
}
Theorem boolean_associative_equal_with(Symbol a,Symbol b,size_t budget,BooleanCompare compare,void *data) {
  ScratchMark mark=theory_scratch_mark();BooleanMap memo={0};
  Theorem result=association_match(a,b,&budget,0,&memo,compare,data);
  /* Return an owned scratch copy before releasing memoized theorem handles. */
  if(result) {
    ThmBody h=*get_thm(result);Theorem copy=theory_scratch_reserve(1);
    theory_require(rule_substitute1(result,proof_refl(h.x),proof_refl(h.y),proof_refl(h.out),copy),"association result lifetime");
    result=copy;
  }
  boolean_map_end(&memo);
  if(!result){theory_scratch_reset(mark);return 0;}
  return theory_scratch_return(mark,result);
}
Theorem boolean_associative_equal(Symbol a,Symbol b,size_t budget) {
  return boolean_associative_equal_with(a,b,budget,NULL,NULL);
}

static size_t default_budget = BOOLEAN_DEFAULT_BUDGET;
void boolean_set_default_budget(size_t budget) {
  theory_require(budget != 0, "positive Boolean budget required");
  default_budget = budget;
}
Theorem boolean_tautology(Symbol formula,size_t count,const Symbol *atoms) {
  Theorem result=0;BooleanStatus status=boolean_prove(formula,count,atoms,default_budget,&result);
  theory_require(status!=BOOLEAN_BUDGET_EXCEEDED,"Boolean proof budget exceeded");
  theory_require(status!=BOOLEAN_UNSUPPORTED,"unsupported Boolean expression or missing atom");
  theory_require(status==BOOLEAN_PROVED,"abstract Boolean schema is not a tautology");return result;
}
BooleanStatus boolean_equation_acquire(Symbol a,Symbol b,size_t count,const Symbol *atoms,size_t budget,BooleanLemma **out) {
  theory_require(out!=NULL,"Boolean equation handle");ScratchMark mark=theory_scratch_mark();
  Symbol both=BA(term(boolean.Impl,a,b),term(boolean.Impl,b,a));
  BooleanStatus status=boolean_lemma_acquire(both,count,atoms,budget,out);
  if (status==BOOLEAN_PROVED) {
    BooleanLemma *lemma=*out;Symbol f=get_thm(lemma->proof)->f;ThmBody pair;
    theory_require(boolean_connective(f,&pair) && pair.f==boolean.And,"Boolean equivalence schema");
    ThmBody forward;theory_require(boolean_connective(pair.x,&forward) && forward.f==boolean.Impl,"Boolean implication schema");
    ProofCacheKey cache={PROOF_CACHE_BOOLEAN_SCHEMA,f,lemma->arity,1};uint64_t started=proof_cache_stats().requests;
    ThmBody expected={forward.x,forward.y,X,Y};char key[128];
    snprintf(key,sizeof(key),"lemma.boolean.equation.v1/%zu/%" PRIu64,lemma->arity,f);
    Theorem eq=proof_cache_get(cache);if (!eq) eq=lemma_find(key,&expected);
    if (eq) ++boolean_stats.cache_hits;
    else {
      Theorem l=bool_apply_implication(bool_and_projection(pair.x,pair.y,false),lemma->proof);
      Theorem r=bool_apply_implication(bool_and_projection(pair.x,pair.y,true),lemma->proof);
      l=proof_as_application(l,boolean.Impl,forward.x,forward.y);r=proof_as_application(r,boolean.Impl,forward.y,forward.x);
      eq=bool_implies_antisymm(l,r);proof_cache_put(cache,eq,started);
    }
    lemma_store_publish(key,eq);eq=boolean_own(eq);theory_release(lemma->proof);lemma->proof=eq;
  }
  theory_scratch_reset(mark);return status;
}
BooleanStatus boolean_equal(Symbol a,Symbol b,size_t count,const Symbol *atoms,size_t budget,Theorem *out) {
  theory_require(out!=NULL,"Boolean equality output");*out=0;ScratchMark mark=theory_scratch_mark();
  BooleanLemma *lemma=NULL;BooleanStatus status=boolean_equation_acquire(a,b,count,atoms,budget,&lemma);
  if (status!=BOOLEAN_PROVED) { theory_scratch_reset(mark);return status; }
  Theorem proof=boolean_lemma_apply(lemma,count,atoms);ThmBody h=*get_thm(proof);
  proof=proof_trans(boolean_align(a,h.out),proof);
  proof=proof_trans(proof,proof_symm(boolean_align(b,h.f)));
  boolean_lemma_release(lemma);*out=theory_scratch_return(mark,proof);return status;
}
Theorem boolean_equation(Symbol a,Symbol b,size_t count,const Symbol *atoms) {
  Theorem out;BooleanStatus status=boolean_equal(a,b,count,atoms,default_budget,&out);
  if(status!=BOOLEAN_PROVED)theory_diagnose_terms("Boolean equality operands",a,b);
  theory_require(status!=BOOLEAN_BUDGET_EXCEEDED,"Boolean equality budget exceeded");
  theory_require(status!=BOOLEAN_UNSUPPORTED,"unsupported Boolean equality or missing atom");
  theory_require(status==BOOLEAN_PROVED,"abstract Boolean expressions are not equal");return out;
}
