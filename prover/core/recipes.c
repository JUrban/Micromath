#include <stdlib.h>
#include <inttypes.h>
#include <string.h>
#include "prover/core/lemma-store.h"
#include "prover/core/load-axioms.h"
#include "prover/core/library.h"
#include "prover/core/recipes.h"
#include "prover/core/cache.h"
#include "prover/logic/bool.h"
#include "prover/core/profile.h"

typedef struct { ProofRecipe recipe; bool ready, borrowed; Theorem theorem; } Entry;
static Entry *entries;
static size_t count, capacity;
static unsigned char *atoms;
static size_t atom_count,atom_capacity;
static ScratchMark scope;
static ProofRecipeStats stats;
static bool mathematical=true;
static ProofRecipeBuildObserver build_observer;
static uint64_t vocabulary_generation;
static ProofConstructorScope *constructor_scope;
static Symbol *temporary_constructors;
static size_t temporary_count,temporary_capacity;
void proof_constructors_begin(ProofConstructorScope *s) {
  theory_require(s!=NULL,"constructor scope");
  s->first=temporary_count;s->previous=constructor_scope;constructor_scope=s;
}
void proof_constructors_end(ProofConstructorScope *s) {
  theory_require(s&&constructor_scope==s,"constructor scopes close in LIFO order");
  if(temporary_count!=s->first)++vocabulary_generation;
  while(temporary_count>s->first){Symbol f=temporary_constructors[--temporary_count];atoms[f]=0;--atom_count;}
  constructor_scope=s->previous;
  if(!constructor_scope){free(temporary_constructors);temporary_constructors=NULL;temporary_capacity=0;}
}
void proof_recipes_observe_builds(ProofRecipeBuildObserver observer) { build_observer=observer; }
static void observe_build(const ProofRecipe *recipe,bool entering) {
  if (build_observer) build_observer(recipe,entering);
}

void proof_recipes_begin(size_t size, const Symbol *constructors, size_t constructor_count) {
  ++vocabulary_generation;
  theory_require(!entries && !constructor_scope && size && size<=SIZE_MAX/sizeof(*entries) && constructors &&
                 constructor_count && constructor_count<=SIZE_MAX/sizeof(*atoms),"recipe scope");
  entries=calloc(size,sizeof(*entries));
  atom_capacity=theory_symbol_count();
  atoms=calloc(atom_capacity,sizeof(*atoms));
  theory_require(entries!=NULL && atoms!=NULL,"recipe allocation");
  atom_count=constructor_count;
  for (size_t i=0;i<atom_count;++i) {
    theory_require(constructors[i]<theory_symbol_count(),"recipe constructor symbol");
    atoms[constructors[i]]=1;
  }
  count=0; capacity=size; stats=(ProofRecipeStats){0};
  mathematical=true;
  scope=theory_scratch_mark();
}
void proof_recipes_enable_mathematical(bool enabled) { mathematical = enabled; }
void proof_recipes_begin_boolean(size_t size) {
  Symbol constructors[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,
    boolean.Pair,boolean.P0,boolean.P1};
  proof_recipes_begin(size,constructors,sizeof(constructors)/sizeof(*constructors));
}
void proof_recipes_end(void) {
  ++vocabulary_generation;
  theory_require(entries!=NULL&&!constructor_scope,"recipe scope end outside constructor scope");
  for (size_t i=0;i<count;++i) if (!entries[i].borrowed) theory_cache_release(entries[i].theorem);
  free(entries); free(atoms); entries=NULL; atoms=NULL; count=capacity=atom_count=atom_capacity=0;
  theory_scratch_reset(scope);
}
void proof_recipes_retain_boolean(void) {
  ++vocabulary_generation;
  theory_require(entries!=NULL,"recipe scope restriction");
  size_t symbols=theory_symbol_count();
  unsigned char *allowed=calloc(symbols,1);
  theory_require(allowed!=NULL,"recipe vocabulary allocation");
  Symbol vocabulary[]={X,Y,boolean.True,boolean.False,boolean.Not,boolean.And,boolean.Or,
    boolean.Impl,boolean.Pair,boolean.P0,boolean.P1};
  for (size_t i=0;i<sizeof(vocabulary)/sizeof(*vocabulary);++i) allowed[vocabulary[i]]=1;
  for (Symbol s=2;s<symbols;++s) if (prover_library_matches(s,LIB_XOR) || prover_library_matches(s,LIB_IFF)) allowed[s]=1;
  for (Symbol s=2;s<symbols;++s) if (!allowed[s]) {
    Theorem t=theory_node(s).definition;
    if (t) {
      ThmBody h=*get_thm(t);
      allowed[s]=allowed[h.f] && allowed[h.x] && allowed[h.y];
    }
  }
  size_t kept=0;
  for (size_t i=0;i<count;++i) {
    Entry e=entries[i]; ThmBody h=*get_thm(e.theorem);
    if (allowed[h.out] && allowed[h.f] && allowed[h.x] && allowed[h.y] &&
        (!e.recipe.derive_for || allowed[e.recipe.parameter])) entries[kept++]=e;
    else if (!e.borrowed) theory_cache_release(e.theorem);
  }
  count=kept; free(allowed);
}
ProofRecipeStats proof_recipes_stats(void) { return stats; }
void proof_recipes_add_constructor(Symbol symbol) {
  theory_require(symbol<theory_symbol_count(),"recipe constructor extension");
  /* Library preparation also runs with --no-recipes. There is no shared
   * instantiation vocabulary to extend when its scope is disabled. */
  if(!entries)return;
  if(symbol<atom_capacity && atoms[symbol])return;
  if(symbol>=atom_capacity) {
    size_t next=atom_capacity;
    while(next<=symbol){theory_require(next<=SIZE_MAX/2,"recipe constructor capacity");next*=2;}
    unsigned char *more=realloc(atoms,next);
    theory_require(more!=NULL,"recipe constructor extension allocation");
    atoms=more;memset(atoms+atom_capacity,0,next-atom_capacity);atom_capacity=next;
  }
  atoms[symbol]=1;++atom_count;++vocabulary_generation;
  if(constructor_scope){
    if(temporary_count==temporary_capacity){
      size_t n=temporary_capacity?temporary_capacity*2:64;
      theory_require(n>temporary_capacity&&n<=SIZE_MAX/sizeof(*temporary_constructors),"temporary constructor capacity");
      Symbol *more=realloc(temporary_constructors,n*sizeof(*more));
      theory_require(more!=NULL,"temporary constructor allocation");temporary_constructors=more;temporary_capacity=n;
    }
    temporary_constructors[temporary_count++]=symbol;
  }
}

typedef struct { Symbol symbol; Theorem proof; } Memo;
typedef struct { Symbol f,x,y; Theorem proof; } AppMemo;
typedef struct FixedNode {
  Symbol symbol,head;unsigned dependencies;
  struct FixedNode *a,*b,*next;
  Theorem law;bool attempted,sensitive;
  uint64_t stamp;
  /* X is a balanced parameter tuple. Factor a region using only one half
   * into reduced(P0(X),Y) or reduced(P1(X),Y). Instances are indexed by
   * that half, independent of changes to the other parameters. */
  unsigned parts; Symbol reduced;
  Theorem factor; bool factor_attempted;
  Memo *values; size_t value_count,value_capacity;
  /* The half-instance is shared across changes to the other half. Its
   * transport back to the full tuple is shared across related templates. */
  Memo *transports; size_t transport_count,transport_capacity;
} FixedNode;
typedef struct { Symbol f,x,y;Theorem proof; } Projection;
struct ProofFixedY {
  FixedNode **table,*nodes;
  size_t capacity,count;
  uint64_t vocabulary,metadata,stamp;
  Projection *projections;
  size_t projection_capacity,projection_count;
};
typedef struct {
  const Theorem *facts;
  size_t fact_count;
  size_t conclusion_count;
  AppMemo apps[128],*app_table,known_local[16],*known;
  size_t app_count,app_capacity,known_count,known_capacity;
  Symbol x,y,operator;
  bool fixed_operator, imported_vocabulary;
  Memo local[64], *memo;
  size_t count,capacity;
  ProofFixedY *fixed;
  bool fixed_projections;
  Symbol heads_local[16],*heads;
  size_t heads_capacity;
  bool any_head;
} Instance;
static Theorem fixed_projection(Instance *,Symbol,Symbol,Symbol);

static size_t application_slot(Symbol f,Symbol x,Symbol y,AppMemo *table,size_t capacity) {
  uint64_t h=(f+UINT64_C(0x9e3779b97f4a7c15))^x*UINT64_C(0xbf58476d1ce4e5b9);
  h=(h^(h>>30)^y)*UINT64_C(0x94d049bb133111eb);
  size_t i=(h^(h>>31))&(capacity-1);
  while(table[i].proof && (table[i].f!=f || table[i].x!=x || table[i].y!=y))i=(i+1)&(capacity-1);
  return i;
}
static void application_save(AppMemo **table,size_t *capacity,size_t *count,AppMemo *local,AppMemo value) {
  if(*count>=*capacity/2) {
    size_t next=2 * *capacity;
    theory_require(next>*capacity && next<=SIZE_MAX/sizeof(AppMemo),"instance application capacity");
    AppMemo *more=calloc(next,sizeof(*more));theory_require(more!=NULL,"instance application table");
    for(size_t i=0;i<*capacity;++i)if((*table)[i].proof) {
      AppMemo v=(*table)[i];more[application_slot(v.f,v.x,v.y,more,next)]=v;
    }
    if(*table!=local)free(*table);
    *table=more;*capacity=next;
  }
  AppMemo *v=*table+application_slot(value.f,value.x,value.y,*table,*capacity);
  if(!v->proof){*v=value;++*count;}
}
static void instance_fact(Instance *in,Theorem t) {
  ThmBody h=*get_thm(t);
  application_save(&in->known,&in->known_capacity,&in->known_count,in->known_local,
                   (AppMemo){h.f,h.x,h.y,t});
}
static void instance_known(Instance *in) {
  if(in->known)return;
  in->known=in->known_local;in->known_capacity=sizeof(in->known_local)/sizeof(*in->known_local);
  for(size_t i=0;i<in->fact_count;++i)instance_fact(in,in->facts[i]);
}
static void instance_end(Instance *in) {
  if(in->memo!=in->local)free(in->memo);
  if(in->app_table!=in->apps)free(in->app_table);
  if(in->known!=in->known_local)free(in->known);
  if(in->heads!=in->heads_local)free(in->heads);
}

/* Recursive applications share projections and diagonal calls as well as
 * template subexpressions. All borrowed results live until this instance ends. */
static Theorem application(void *data, Symbol f, Symbol x, Symbol y) {
  Instance *in=data;
  /* These are established kernel applications, not trusted rewrite hints.
   * Returning one lets SUB2 normalize a template subterm while instantiating. */
  instance_known(in);
  AppMemo *m=in->known+application_slot(f,x,y,in->known,in->known_capacity);
  if(m->proof)return m->proof;
  if(!in->app_table){in->app_table=in->apps;in->app_capacity=sizeof(in->apps)/sizeof(*in->apps);}
  m=in->app_table+application_slot(f,x,y,in->app_table,in->app_capacity);
  if(m->proof)return m->proof;
  Theorem result=in->fixed_projections && (f<=Y || f==boolean.P0 || f==boolean.P1)?
    fixed_projection(in,f,x,y):proof_app_with(f,x,y,application,in);
  application_save(&in->app_table,&in->app_capacity,&in->app_count,in->apps,(AppMemo){f,x,y,result});
  return result;
}

/* Anonymous axiom subterms remain templates; only declared operators are
 * constructors when using the imported vocabulary outside a recipe scope. */
static bool template_constructor(Symbol s, bool imported_vocabulary) {
  if (s<2 || prover_library_constructor(s) || (s<atom_capacity && atoms[s]))
    return true;
  if (s==boolean.Not || s==boolean.And || s==boolean.Or || s==boolean.Impl ||
      s==boolean.Pair || s==boolean.P0 || s==boolean.P1)
    return true;
  /* A directly initialized foundation has no imported syntax metadata.
   * Its named operators are still constructors, including bare All(X,X),
   * which aliases All itself. Preserve them just as the standard scope does. */
  if (imported_vocabulary && (s==conditional.Ite || s==conditional.RoundBool ||
      s==equality_axioms.Eq || s==context.Comp || s==context.Let || s==context.Lift ||
      s==quantifiers.All || s==quantifiers.Exists || s==quantifiers.Choice ||
      s==quantifiers.AllImpl || s==quantifiers.ExistsAnd)) return true;
  SymbolSyntax syntax;
  return imported_vocabulary && prover_foundation_symbol(s) &&
         prover_library_syntax(s,&syntax);
}
bool proof_template_constructor(Symbol s) {
  return template_constructor(s,!atom_count);
}

static size_t fixed_slot(Symbol s,FixedNode **table,size_t capacity) {
  size_t i=(s*UINT64_C(11400714819323198485))&(capacity-1);
  while(table[i] && table[i]->symbol!=s)i=(i+1)&(capacity-1);
  return i;
}
static FixedNode *fixed_node(ProofFixedY *p,Symbol s) {
  if(p->capacity) {
    FixedNode *n=p->table[fixed_slot(s,p->table,p->capacity)];if(n)return n;
  }
  if(p->count>=p->capacity/2) {
    size_t capacity=p->capacity?2*p->capacity:64;
    theory_require(capacity>p->capacity && capacity<=SIZE_MAX/sizeof(*p->table),"fixed-model plan capacity");
    FixedNode **table=calloc(capacity,sizeof(*table));theory_require(table!=NULL,"fixed-model plan table");
    for(FixedNode *n=p->nodes;n;n=n->next)table[fixed_slot(n->symbol,table,capacity)]=n;
    free(p->table);p->table=table;p->capacity=capacity;
  }
  FixedNode *n=calloc(1,sizeof(*n));theory_require(n!=NULL,"fixed-model plan node");
  n->symbol=s;n->next=p->nodes;p->nodes=n;++p->count;
  p->table[fixed_slot(s,p->table,p->capacity)]=n;
  TheoryNode node=theory_node(s);
  if(template_constructor(s,!atom_count) || node.constant || !node.definition) {
    n->head=s;n->dependencies=s==Y?2:s==X?1:node.constant?0:node.unary?1:3;
  } else {
    ThmBody h=*get_thm(node.definition);n->head=h.f;
    n->a=fixed_node(p,h.x);n->b=h.x==h.y?n->a:fixed_node(p,h.y);
    n->dependencies=n->a->dependencies|n->b->dependencies;
  }
  if(!n->a) {
    n->parts=!(n->dependencies&1)?0:s==boolean.P0?1:s==boolean.P1?2:3;
    n->reduced=n->parts==1 || n->parts==2?X:s;
  } else {
    n->parts=n->a->parts|n->b->parts;
    if(n->parts!=3)
      n->reduced=n->parts?term(n->head,n->a->reduced,n->b->reduced):s;
  }
  return n;
}
static size_t projection_slot(Symbol f,Symbol x,Symbol y,Projection *table,size_t capacity) {
  uint64_t h=(f+UINT64_C(0x9e3779b97f4a7c15))^x*UINT64_C(0xbf58476d1ce4e5b9);
  h=(h^(h>>30)^y)*UINT64_C(0x94d049bb133111eb);
  size_t i=(h^(h>>31))&(capacity-1);
  while(table[i].proof && (table[i].f!=f || table[i].x!=x || table[i].y!=y))i=(i+1)&(capacity-1);
  return i;
}
static Theorem fixed_projection(Instance *in,Symbol f,Symbol x,Symbol y) {
  ProofFixedY *p=in->fixed;
  /* These applications borrow a caller-owned identity or metadata law.
   * They are already cheap; retaining and later releasing such a scratch
   * identity would shorten the surrounding cache's lifetime. */
  if((x==X && y==Y) || (x==X && y==X && theory_node(f).unary))
    return proof_app_with(f,x,y,application,in);
  if(p->projection_capacity) {
    Projection *v=p->projections+projection_slot(f,x,y,p->projections,p->projection_capacity);
    if(v->proof)return v->proof;
  }
  Theorem result=proof_app_with(f,x,y,application,in);
  /* Recursive projection normalization can grow this table. Insert only
   * after the derivation, and never retain a pointer across its calls. */
  if(p->projection_count>=p->projection_capacity/2) {
    size_t capacity=p->projection_capacity?2*p->projection_capacity:64;
    theory_require(capacity>p->projection_capacity && capacity<=SIZE_MAX/sizeof(Projection),"tuple projection table capacity");
    Projection *table=calloc(capacity,sizeof(*table));theory_require(table!=NULL,"tuple projection table");
    for(size_t i=0;i<p->projection_capacity;++i) {
      Projection v=p->projections[i];
      if(v.proof)table[projection_slot(v.f,v.x,v.y,table,capacity)]=v;
    }
    free(p->projections);p->projections=table;p->projection_capacity=capacity;
  }
  Projection *v=p->projections+projection_slot(f,x,y,p->projections,p->projection_capacity);
  if(!v->proof){*v=(Projection){f,x,y,theory_retain(result)};++p->projection_count;}
  return result;
}
static bool fixed_sensitive(FixedNode *n,Instance *in) {
  if(!n || !in->fact_count)return false;
  if(n->stamp==in->fixed->stamp)return n->sensitive;
  n->stamp=in->fixed->stamp;n->sensitive=false;
  if(in->any_head)n->sensitive=true;
  else if(n->head>Y) {
    size_t slot=(n->head*UINT64_C(11400714819323198485))&(in->heads_capacity-1);
    while(in->heads[slot] && in->heads[slot]!=n->head)slot=(slot+1)&(in->heads_capacity-1);
    n->sensitive=in->heads[slot]!=0;
  }
  n->sensitive|=fixed_sensitive(n->a,in) || fixed_sensitive(n->b,in);
  return n->sensitive;
}
void proof_fixed_y_end(ProofFixedY *p) {
  if(!p)return;
  while(p->nodes) {
    FixedNode *n=p->nodes;p->nodes=n->next;
    if(n->law)theory_release(n->law);
    if(n->factor)theory_release(n->factor);
    for(size_t i=0;i<n->value_capacity;++i)if(n->values[i].proof)theory_release(n->values[i].proof);
    free(n->values);
    for(size_t i=0;i<n->transport_capacity;++i)if(n->transports[i].proof)theory_release(n->transports[i].proof);
    free(n->transports);
    free(n);
  }
  for(size_t i=0;i<p->projection_capacity;++i)if(p->projections[i].proof)theory_release(p->projections[i].proof);
  free(p->projections);
  free(p->table);free(p);
}
static Theorem substitute(Instance *in,Symbol s);
static size_t substitution_slot(Symbol s,Memo *table,size_t capacity);
static void fixed_transport_save(FixedNode *n,Symbol x,Theorem result) {
  /* Only freshly derived applications of a checked invariance/factorization
   * law enter this table. It never owns borrowed identities or metadata. */
  if(n->transport_count>=n->transport_capacity/2) {
    size_t capacity=n->transport_capacity?2*n->transport_capacity:8;
    theory_require(capacity>n->transport_capacity && capacity<=SIZE_MAX/sizeof(Memo),"tuple transport capacity");
    Memo *table=calloc(capacity,sizeof(*table));theory_require(table!=NULL,"tuple transport table");
    for(size_t i=0;i<n->transport_capacity;++i)if(n->transports[i].proof)
      table[substitution_slot(n->transports[i].symbol,table,capacity)]=n->transports[i];
    free(n->transports);n->transports=table;n->transport_capacity=capacity;
  }
  Memo *entry=n->transports+substitution_slot(x,n->transports,n->transport_capacity);
  if(!entry->proof){*entry=(Memo){x,theory_retain(result)};++n->transport_count;}
}
static Theorem fixed_substitute(Instance *in,Symbol s) {
  if(s<=Y || !in->fixed)return 0;
  TheoryNode node=theory_node(s);
  if(template_constructor(s,in->imported_vocabulary) || node.constant || !node.definition)return 0;
  FixedNode *n=fixed_node(in->fixed,s);
  if(fixed_sensitive(n,in))return 0;
  if(n->transport_capacity) {
    Theorem saved=n->transports[substitution_slot(in->x,n->transports,n->transport_capacity)].proof;
    if(saved)return saved;
  }
  if(n->dependencies&1) {
    if((n->parts!=1 && n->parts!=2) || n->reduced==s)return 0;
    Symbol projection=unary(n->parts==1?boolean.P0:boolean.P1,X);
    /* The compiled dependency mask only proposes a factorization. Retain
     * it only after the kernel proves the exact original spelling. */
    if(!n->factor_attempted) {
      n->factor_attempted=true;
      Theorem factor=proof_template_substitute(n->reduced,projection,Y);
      ThmBody h=*get_thm(factor);
      if(h.out==s && h.f==n->reduced && h.x==projection && h.y==Y)
        n->factor=theory_retain(factor);
    }
    if(!n->factor)return 0;
    Theorem arg=substitute(in,projection); Symbol value=get_thm(arg)->out;
    if(n->value_count>=n->value_capacity/2) {
      size_t capacity=n->value_capacity?2*n->value_capacity:8;
      theory_require(capacity>n->value_capacity && capacity<=SIZE_MAX/sizeof(Memo),"tuple-half value capacity");
      Memo *table=calloc(capacity,sizeof(*table));theory_require(table!=NULL,"tuple-half values");
      for(size_t i=0;i<n->value_capacity;++i)if(n->values[i].proof)
        table[substitution_slot(n->values[i].symbol,table,capacity)]=n->values[i];
      free(n->values);n->values=table;n->value_capacity=capacity;
    }
    Memo *entry=n->values+substitution_slot(value,n->values,n->value_capacity);
    Theorem evaluated=entry->proof;
    if(!evaluated) {
      /* Reuse model invariance and nested tuple regions while proving
       * a new half-instance. No supplied fact affects this region. */
      Instance part={.x=value,.y=Y,.imported_vocabulary=in->imported_vocabulary,
                     .fixed=in->fixed,.fixed_projections=true};
      part.memo=part.local;part.capacity=sizeof(part.local)/sizeof(*part.local);
      evaluated=substitute(&part,n->reduced);
      instance_end(&part);
      /* An identity instance may borrow a caller-owned reflexivity or
       * unary law. It must not acquire this plan's shorter lifetime. */
      if(value!=X) {
        entry=n->values+substitution_slot(value,n->values,n->value_capacity);
        *entry=(Memo){value,theory_retain(evaluated)};++n->value_count;
      }
    }
    Theorem model=application(in,Y,in->x,Y),result=theory_scratch_reserve(1);
    theory_require(rule_substitute2(n->factor,arg,model,evaluated,result),"tuple-half template instance");
    fixed_transport_save(n,in->x,result);
    return result;
  }
  if(!n->attempted) {
    n->attempted=true;
    Theorem law=proof_template_substitute(s,Y,Y);
    /* Normalization may choose another spelling for an imported alias.
     * Such expressions keep the ordinary checked substitution path. */
    ThmBody h=*get_thm(law);
    if(h.out==s && h.f==s && h.x==Y && h.y==Y)n->law=theory_retain(law);
  }
  if(!n->law)return 0;
  Theorem projection=application(in,Y,in->x,Y),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(n->law,projection,projection,n->law,result),"fixed-model invariant instance");
  fixed_transport_save(n,in->x,result);
  return result;
}

/* Share every template subexpression within this instance. Its temporary
 * proofs stay live until the complete instance has been assembled. */
static size_t substitution_slot(Symbol s,Memo *table,size_t capacity) {
  size_t i=(s*UINT64_C(11400714819323198485))&(capacity-1);
  while(table[i].proof && table[i].symbol!=s)i=(i+1)&(capacity-1);
  return i;
}
static Theorem substitute(Instance *in, Symbol s) {
  Memo *saved=in->memo+substitution_slot(s,in->memo,in->capacity);
  if(saved->proof)return saved->proof;
  TheoryNode node=theory_node(s);
  bool constructor=template_constructor(s,in->imported_vocabulary) ||
                   (in->fixed_operator && s==in->operator);
  Theorem result=fixed_substitute(in,s);
  if(result) { /* The prepared invariance lemma supplies this subtree. */ }
  else if (constructor || node.constant || !node.definition || (in->x==X && in->y==Y && !in->fact_count))
    result=application(in,s,in->x,in->y);
  else {
    ThmBody h=*get_thm(node.definition);
    Theorem u=substitute(in,h.x), v=substitute(in,h.y);
    Theorem applied=application(in,h.f,get_thm(u)->out,get_thm(v)->out);
    result=theory_scratch_reserve(1);
    theory_require(rule_substitute2(node.definition,u,v,applied,result),"recipe term instance");
  }
  if (in->count>=in->capacity/2) {
    size_t next=in->capacity*2;
    theory_require(next>in->capacity && next<=SIZE_MAX/sizeof(Memo),"recipe instance capacity");
    Memo *more=calloc(next,sizeof(*more));
    theory_require(more!=NULL,"recipe instance allocation");
    for(size_t i=0;i<in->capacity;++i)if(in->memo[i].proof)
      more[substitution_slot(in->memo[i].symbol,more,next)]=in->memo[i];
    if (in->memo!=in->local) free(in->memo);
    in->memo=more; in->capacity=next;
  }
  in->memo[substitution_slot(s,in->memo,in->capacity)]=(Memo){s,result};++in->count;
  return result;
}

static Theorem derive(const ProofRecipe *r, const Symbol *a) {
  if (r->derive_many) return r->derive_many(a);
  Symbol b=r->arity>=2 ? a[1] : Y, c=r->arity>=3 ? a[2] : Y;
  return r->derive ? r->derive(a[0],b,c) : r->derive_for(r->parameter,a[0],b,c);
}
static bool same(const ProofRecipe *a, const ProofRecipe *b) {
  return a->derive==b->derive && a->derive_for==b->derive_for && a->parameter==b->parameter &&
         a->derive_many==b->derive_many && a->arity==b->arity && a->equation==b->equation;
}
bool proof_recipe_shared(const ProofRecipe *recipe) {
  if(recipe->library && lemma_store_active())return true;
  if (!entries || (recipe->derive_many && !mathematical)) return false;
  for (size_t i=0;i<count;++i) if (same(&entries[i].recipe,recipe)) return true;
  return count<capacity;
}

static void parameters(Symbol *out, size_t n, Symbol root) {
  if (n==1) { *out=root; return; }
  size_t split=n/2+n%2;
  parameters(out,split,unary(boolean.P0,root));
  parameters(out+split,n-split,unary(boolean.P1,root));
}
static Symbol pack(const Symbol *a, size_t n) {
  if (n==1) return *a;
  size_t split=n/2+n%2;
  Symbol first=pack(a,split), second=pack(a+split,n-split);
  return term(boolean.Pair,first,second);
}

/* Recipe names are persistent keys. Include the formal packing contract and
 * the fixed parameter (which is a symbol or a numeric recipe parameter).
 * Symbol IDs are stable within a resumed kernel snapshot. */
static char *recipe_key(const ProofRecipe *r) {
  if (!lemma_store_active()) return NULL;
  theory_require(r->name && strlen(r->name)<=SIZE_MAX-128,"recipe identifier length");
  size_t n=strlen(r->name)+128;
  char *key=malloc(n); theory_require(key!=NULL,"recipe identifier");
  snprintf(key,n,"lemma.recipe.v1/%s/%u/%u/%c/%" PRIu64,r->name,r->arity,r->equation,
           r->derive_for ? 'p' : r->derive_many ? 'm' : 'd',r->derive_for ? r->parameter : 0);
  return key;
}

Theorem proof_recipe_find(const ProofRecipe *recipe) {
  if(entries) for(size_t i=0;i<count;++i)
    if(same(&entries[i].recipe,recipe)) return entries[i].ready ? entries[i].theorem : 0;
  char *key=recipe_key(recipe);
  Theorem result=key ? lemma_find(key,NULL) : 0;
  free(key);return result;
}

static Theorem derive_formal(const ProofRecipe *recipe) {
  Symbol local[8], *formal=local;
  if (recipe->arity>8) {
    size_t bytes=(size_t)recipe->arity*sizeof(*formal);
    theory_require(bytes/sizeof(*formal)==recipe->arity,"recipe parameter capacity");
    formal=malloc(bytes); theory_require(formal!=NULL,"recipe parameter allocation");
  }
  size_t left=recipe->arity/2+recipe->arity%2;
  parameters(formal,left,X);
  if (recipe->arity>1) parameters(formal+left,recipe->arity-left,Y);
  Theorem proof=derive(recipe,formal);
  if (formal!=local) free(formal);
  ThmBody h=*get_thm(proof);
  theory_require(!recipe->equation || (h.x==X && h.y==Y),"recipe equality shape");
  return proof;
}
/* Instantiate an existing template without deriving or retaining another copy. */
static Theorem instantiate_shared_template(Theorem lemma,Instance *in,bool equation) {
  ThmBody h=*get_thm(lemma);
  bool reusable=proof_share_active() && !in->fact_count && !in->conclusion_count;
  ProofInstanceKey key;
  if(reusable) {
    key=(ProofInstanceKey){.source=h,.x=in->x,.y=in->y,
    .parameter=in->fixed_operator?in->operator:0,.vocabulary=vocabulary_generation,
    .flags=PROOF_INSTANCE_TEMPLATE |
      (equation?PROOF_INSTANCE_EQUATION:0) |
      (in->fixed_operator?PROOF_INSTANCE_FIXED_OPERATOR:0) |
      (in->imported_vocabulary?PROOF_INSTANCE_IMPORTED_VOCABULARY:0)};
    Theorem cached=proof_share_instance_get(key);
    if(cached)return cached;
  }
  Theorem u=substitute(in,h.x), v=substitute(in,h.y), out=substitute(in,h.out);
  Theorem rhs=equation?substitute(in,h.f):0;
  ThmBody expected={get_thm(out)->out,equation?get_thm(rhs)->out:h.f,
                    equation?X:get_thm(u)->out,equation?Y:get_thm(v)->out};
  Theorem result=proof_share_get(expected);
  if(result) {
    if(reusable)proof_share_instance_save(key,result);
    return result;
  }
  result=theory_scratch_reserve(1);
  theory_require(rule_substitute1(lemma,u,v,out,result),"instantiate shared recipe");
  if (equation) {
    Theorem dest=theory_scratch_reserve(3);
    unique_out(result,rhs,dest,dest+1);
    result=dest;
  }
  if(reusable)proof_share_instance_save(key,result);
  else proof_share_save(result);
  return result;
}
static Theorem instantiate_template(Theorem lemma,Instance *in,bool equation) {
  in->memo=in->local;in->capacity=sizeof(in->local)/sizeof(*in->local);
  Theorem result=instantiate_shared_template(lemma,in,equation);
  instance_end(in);
  return result;
}
void proof_applications_instantiate_facts(size_t n,const Theorem *lemmas,Symbol x,Symbol y,
                                         size_t fact_count,const Theorem *facts,Theorem *results){
  theory_require((!n||(lemmas&&results))&&(!fact_count||facts),"shared application templates");
  ScratchMark frame=theory_scratch_mark();
  Instance in={.x=x,.y=y,.facts=facts,.fact_count=fact_count,
               .imported_vocabulary=!atom_count};
  in.memo=in.local;in.capacity=sizeof(in.local)/sizeof(*in.local);
  for(size_t i=0;i<n;++i){
    results[i]=instantiate_shared_template(lemmas[i],&in,false);
    /* A following template can consume this checked conclusion directly,
     * rather than reconstructing its application as an intermediate term. */
    ++in.conclusion_count;
    instance_known(&in);instance_fact(&in,results[i]);
  }
  instance_end(&in);
  theory_scratch_return_many(frame,n,results);
}
Theorem proof_template_instantiate_facts(Theorem lemma,Symbol x,Symbol y,
                                       size_t fact_count,const Theorem *facts) {
  ThmBody h=*get_thm(lemma);
  theory_require(h.x==X && h.y==Y,"exact template equality");
  theory_require(!fact_count || facts,"template facts");
  if (x==X && y==Y && !fact_count) return lemma;
  ScratchMark frame=theory_scratch_mark();
  Instance in={.x=x,.y=y,.facts=facts,.fact_count=fact_count,.imported_vocabulary=!atom_count};
  return theory_scratch_return(frame,instantiate_template(lemma,&in,true));
}
Theorem proof_template_instantiate(Theorem lemma,Symbol x,Symbol y) {
  return proof_template_instantiate_facts(lemma,x,y,0,NULL);
}
Theorem proof_application_instantiate_facts(Theorem lemma,Symbol x,Symbol y,
                                           size_t fact_count,const Theorem *facts) {
  theory_require(!fact_count || facts,"application template facts");
  ScratchMark frame=theory_scratch_mark();
  Instance in={.x=x,.y=y,.facts=facts,.fact_count=fact_count,.imported_vocabulary=!atom_count};
  return theory_scratch_return(frame,instantiate_template(lemma,&in,false));
}
Theorem proof_application_fixed_y(ProofFixedY **scope,Theorem lemma,Symbol x,
                                 size_t fact_count,const Theorem *facts) {
  theory_require(scope && (!fact_count || facts),"fixed-model specialization scope");
  ProofFixedY *p=*scope;
  /* Plans describe symbol subexpressions, not the theorem using them.
   * Prefix specialization changes the theorem while leaving most of those
   * subexpressions and tuple projections intact. Keep them until the caller
   * ends this family, or until their interpretation vocabulary changes. */
  if(p && (p->vocabulary!=vocabulary_generation ||
           p->metadata!=theory_metadata_epoch())) {proof_fixed_y_end(p);p=*scope=NULL;}
  if(!p) {
    p=*scope=calloc(1,sizeof(*p));theory_require(p!=NULL,"fixed-model specialization");
    p->vocabulary=vocabulary_generation;p->metadata=theory_metadata_epoch();
  }
  theory_require(++p->stamp!=0,"fixed-model invocation count");
  ScratchMark frame=theory_scratch_mark();
  Instance in={.x=x,.y=Y,.facts=facts,.fact_count=fact_count,.imported_vocabulary=!atom_count,.fixed=p};
  in.heads_capacity=sizeof(in.heads_local)/sizeof(*in.heads_local);
  while(fact_count>=in.heads_capacity/2) {
    theory_require(in.heads_capacity<=SIZE_MAX/2/sizeof(Symbol),"instance fact-head capacity");
    in.heads_capacity*=2;
  }
  in.heads=in.heads_capacity==sizeof(in.heads_local)/sizeof(*in.heads_local)?
    in.heads_local:calloc(in.heads_capacity,sizeof(Symbol));
  theory_require(in.heads!=NULL,"instance fact-head table");
  in.fixed_projections=true;
  for(size_t i=0;i<fact_count;++i) {
    Symbol f=get_thm(facts[i])->f;
    if(f<=Y || f==boolean.P0 || f==boolean.P1)in.fixed_projections=false;
    if(f<=Y)in.any_head=true;
    else {
      size_t slot=(f*UINT64_C(11400714819323198485))&(in.heads_capacity-1);
      while(in.heads[slot] && in.heads[slot]!=f)slot=(slot+1)&(in.heads_capacity-1);
      in.heads[slot]=f;
    }
  }
  return theory_scratch_return(frame,instantiate_template(lemma,&in,false));
}
Theorem proof_template_substitute(Symbol symbol,Symbol x,Symbol y) {
  ScratchMark frame=theory_scratch_mark();
  Instance in={.x=x,.y=y,.imported_vocabulary=!atom_count};
  in.memo=in.local;in.capacity=sizeof(in.local)/sizeof(*in.local);
  Theorem result=substitute(&in,symbol);
  instance_end(&in);
  return theory_scratch_return(frame,result);
}

typedef struct LibraryBuild LibraryBuild;
struct LibraryBuild { const char *key; LibraryBuild *previous; };
static LibraryBuild *library_building;
static Theorem library_template_existing(void *data) { return *(Theorem *)data; }

static Theorem apply_recipe(const ProofRecipe *recipe,const Symbol *arguments,
                            size_t fact_count,const Theorem *facts,bool formal) {
  theory_require((recipe->derive!=NULL)+(recipe->derive_for!=NULL)+(recipe->derive_many!=NULL)==1,
                 "recipe callback");
  theory_require((arguments || formal) && recipe->arity>=1 && (recipe->derive_many || recipe->arity<=3),"recipe arity");
  theory_require(!fact_count || facts,"recipe facts");
  bool library=recipe->library && lemma_store_active();
  bool sharing=!library && entries && (!recipe->derive_many || mathematical);
  ScratchMark frame=theory_scratch_mark();
  proof_profile_enter(recipe->name);
  if ((sharing || library) && !formal) ++stats.applications;
  size_t i=0;
  if (sharing) for (;i<count;++i) if (same(&entries[i].recipe,recipe)) break;
  char *key=(!sharing || i==count) ? recipe_key(recipe) : NULL;
  Theorem loaded=key ? lemma_find(key,NULL) : 0;
  if (loaded) {
    ThmBody h=*get_thm(loaded);
    theory_require(h.out<theory_symbol_count() && h.f<theory_symbol_count() &&
                   h.x<theory_symbol_count() && h.y<theory_symbol_count(),"loaded recipe symbol range");
    theory_require(!recipe->equation || (h.x==X && h.y==Y),"loaded recipe equality shape");
  }
  Theorem lemma;
  if (library) {
    if(!loaded) {
      for(LibraryBuild *p=library_building;p;p=p->previous)
        theory_require(strcmp(p->key,key)!=0,"recursive library recipe");
      LibraryBuild current={key,library_building};library_building=&current;
      proof_profile_enter("library recipe build");observe_build(recipe,true);
      proof_profile_lemma_prepare(key);
      Theorem built=derive_formal(recipe);
      proof_profile_lemma_end();
      loaded=lemma_require(key,*get_thm(built),library_template_existing,&built);
      ++stats.builds;observe_build(recipe,false);proof_profile_leave();
      library_building=current.previous;
    }
    lemma=loaded;
  } else if (!sharing || (i==count && count==capacity)) {
    if (loaded) lemma=loaded;
    else if (!fact_count && !formal) {
      free(key);
      Theorem result=derive(recipe,arguments); proof_profile_leave();
      return theory_scratch_return(frame,result);
    } else {
      observe_build(recipe,true);
      lemma=derive_formal(recipe);
      observe_build(recipe,false);
    }
  } else {
    if (i==count) {
      if (loaded) {
        entries[count++]=(Entry){.recipe=*recipe,.theorem=loaded,.ready=true,.borrowed=true};
      } else {
        entries[count++]=(Entry){.recipe=*recipe,.theorem=theory_cache_reserve()};
        proof_profile_enter("recipe build");
        ScratchMark building=theory_scratch_mark();
        observe_build(recipe,true);
        Theorem proof=derive_formal(recipe);
        ThmBody h=*get_thm(proof);
        Theorem u=proof_refl(h.x), v=proof_refl(h.y), out=proof_refl(h.out);
        theory_require(rule_substitute1(proof,u,v,out,entries[i].theorem),"store derived recipe theorem");
        entries[i].ready=true; ++stats.builds;
        /* Temporary cached schemas are not promoted into saved theory state. */
        theory_scratch_reset(building);
        observe_build(recipe,false);
        proof_profile_leave();
      }
    }
    theory_require(entries[i].ready,"recursive proof recipe");
    lemma=entries[i].theorem;
  }
  free(key);
  if (formal) {
    proof_profile_leave();
    return theory_scratch_return(frame,lemma);
  }
  proof_profile_enter("recipe instantiate");
  size_t left=recipe->arity/2+recipe->arity%2;
  Instance in={.x=pack(arguments,left),
               .y=recipe->arity==1 ? Y : pack(arguments+left,recipe->arity-left),
               .fixed_operator=recipe->derive_for!=NULL,.operator=recipe->parameter,
               .facts=facts,.fact_count=fact_count,.imported_vocabulary=loaded && !atom_count};
  Theorem result=instantiate_template(lemma,&in,recipe->equation);
  proof_profile_leave(); proof_profile_leave();
  return theory_scratch_return(frame,result);
}
Theorem proof_recipe_apply_many(const ProofRecipe *recipe,const Symbol *arguments) {
  return apply_recipe(recipe,arguments,0,NULL,false);
}
Theorem proof_recipe_apply_facts(const ProofRecipe *recipe,const Symbol *arguments,
                                size_t fact_count,const Theorem *facts) {
  return apply_recipe(recipe,arguments,fact_count,facts,false);
}
Theorem proof_recipe_template(const ProofRecipe *recipe) {
  return apply_recipe(recipe,NULL,0,NULL,true);
}

Theorem proof_recipe_library_template(const ProofRecipe *recipe) {
  char *key=recipe_key(recipe);
  if(!key) return proof_recipe_template(recipe);
  Theorem result=lemma_find(key,NULL);
  if(!result) {
    proof_profile_lemma_prepare(key);
    Theorem built=proof_recipe_template(recipe);
    proof_profile_lemma_end();
    result=lemma_require(key,*get_thm(built),library_template_existing,&built);
  }
  free(key);return result;
}

Theorem proof_recipe_apply(const ProofRecipe *recipe, Symbol a, Symbol b, Symbol c) {
  theory_require(recipe->arity<=3,"three-argument recipe interface");
  Symbol arguments[]={a,b,c};
  return proof_recipe_apply_many(recipe,arguments);
}
