#include <stdlib.h>
#include "proof-recipes.h"
#include "proving-bool.h"
#include "proof-profile.h"

typedef struct { ProofRecipe recipe; bool ready; Theorem theorem; } Entry;
static Entry *entries;
static size_t count, capacity;
static Symbol *atoms;
static size_t atom_count;
static ScratchMark scope;
static ProofRecipeStats stats;
static bool mathematical=true;
static ProofRecipeBuildObserver build_observer;
void proof_recipes_observe_builds(ProofRecipeBuildObserver observer) { build_observer=observer; }
static void observe_build(const ProofRecipe *recipe,bool entering) {
  if (build_observer) build_observer(recipe,entering);
}

void proof_recipes_begin(size_t size, const Symbol *constructors, size_t constructor_count) {
  theory_require(!entries && size && size<=SIZE_MAX/sizeof(*entries) && constructors &&
                 constructor_count && constructor_count<=SIZE_MAX/sizeof(*atoms),"recipe scope");
  entries=calloc(size,sizeof(*entries));
  atoms=malloc(constructor_count*sizeof(*atoms));
  theory_require(entries!=NULL && atoms!=NULL,"recipe allocation");
  atom_count=constructor_count;
  for (size_t i=0;i<atom_count;++i) {
    theory_require(constructors[i]<theory_symbol_count(),"recipe constructor symbol");
    atoms[i]=constructors[i];
  }
  count=0; capacity=size; stats=(ProofRecipeStats){0};
  mathematical=true;
  scope=theory_scratch_mark();
}
void proof_recipes_enable_mathematical(bool enabled) { mathematical = enabled; }
void proof_recipes_begin_boolean(size_t size) {
  Symbol constructors[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,boolean.Iff,
    boolean.Xor,boolean.Pair,boolean.P0,boolean.P1};
  proof_recipes_begin(size,constructors,sizeof(constructors)/sizeof(*constructors));
}
void proof_recipes_end(void) {
  theory_require(entries!=NULL,"recipe scope end");
  for (size_t i=0;i<count;++i) theory_cache_release(entries[i].theorem);
  free(entries); free(atoms); entries=NULL; atoms=NULL; count=capacity=atom_count=0;
  theory_scratch_reset(scope);
}
void proof_recipes_retain_boolean(void) {
  theory_require(entries!=NULL,"recipe scope restriction");
  size_t symbols=theory_symbol_count();
  unsigned char *allowed=calloc(symbols,1);
  theory_require(allowed!=NULL,"recipe vocabulary allocation");
  Symbol vocabulary[]={X,Y,boolean.True,boolean.False,boolean.Not,boolean.And,boolean.Or,
    boolean.Impl,boolean.Iff,boolean.Xor,boolean.Pair,boolean.P0,boolean.P1};
  for (size_t i=0;i<sizeof(vocabulary)/sizeof(*vocabulary);++i) allowed[vocabulary[i]]=1;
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
    else theory_cache_release(e.theorem);
  }
  count=kept; free(allowed);
}
ProofRecipeStats proof_recipes_stats(void) { return stats; }

typedef struct { Symbol symbol; Theorem proof; } Memo;
typedef struct { Symbol f,x,y; Theorem proof; } AppMemo;
typedef struct {
  const Theorem *facts;
  size_t fact_count;
  AppMemo apps[128];
  size_t app_count;
  Symbol x,y,operator;
  bool fixed_operator;
  Memo local[64], *memo;
  size_t count,capacity;
} Instance;

/* Recursive applications share projections and diagonal calls as well as
 * template subexpressions. All borrowed results live until this instance ends. */
static Theorem application(void *data, Symbol f, Symbol x, Symbol y) {
  Instance *in=data;
  /* These are established kernel applications, not trusted rewrite hints.
   * Returning one lets SUB2 normalize a template subterm while instantiating. */
  for (size_t i=0;i<in->fact_count;++i) {
    ThmBody h=*get_thm(in->facts[i]);
    if (h.f==f && h.x==x && h.y==y) return in->facts[i];
  }
  for (size_t i=0;i<in->app_count;++i) {
    AppMemo *m=&in->apps[i];
    if (m->f==f && m->x==x && m->y==y) return m->proof;
  }
  Theorem result=proof_app_with(f,x,y,application,in);
  if (in->app_count<sizeof(in->apps)/sizeof(*in->apps))
    in->apps[in->app_count++]=(AppMemo){f,x,y,result};
  return result;
}

/* Share every template subexpression within this instance. Its temporary
 * proofs stay live until the complete instance has been assembled. */
static Theorem substitute(Instance *in, Symbol s) {
  for (size_t i=0;i<in->count;++i) if (in->memo[i].symbol==s) return in->memo[i].proof;
  TheoryNode node=theory_node(s);
  bool constructor=s<2 || (in->fixed_operator && s==in->operator);
  for (size_t i=0;i<atom_count;++i) constructor|=s==atoms[i];
  Theorem result;
  if (constructor || node.constant || !node.definition || (in->x==X && in->y==Y && !in->fact_count))
    result=application(in,s,in->x,in->y);
  else {
    ThmBody h=*get_thm(node.definition);
    Theorem u=substitute(in,h.x), v=substitute(in,h.y);
    Theorem applied=application(in,h.f,get_thm(u)->out,get_thm(v)->out);
    result=theory_scratch_reserve(1);
    theory_require(rule_substitute2(node.definition,u,v,applied,result),"recipe term instance");
  }
  if (in->count==in->capacity) {
    size_t next=in->capacity*2;
    theory_require(next>in->capacity && next<=SIZE_MAX/sizeof(Memo),"recipe instance capacity");
    Memo *more=malloc(next*sizeof(*more));
    theory_require(more!=NULL,"recipe instance allocation");
    for (size_t i=0;i<in->count;++i) more[i]=in->memo[i];
    if (in->memo!=in->local) free(in->memo);
    in->memo=more; in->capacity=next;
  }
  in->memo[in->count++]=(Memo){s,result};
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
static Theorem apply_recipe(const ProofRecipe *recipe,const Symbol *arguments,
                            size_t fact_count,const Theorem *facts,bool formal) {
  theory_require((recipe->derive!=NULL)+(recipe->derive_for!=NULL)+(recipe->derive_many!=NULL)==1,
                 "recipe callback");
  theory_require((arguments || formal) && recipe->arity>=1 && (recipe->derive_many || recipe->arity<=3),"recipe arity");
  theory_require(!fact_count || facts,"recipe facts");
  bool sharing=entries && (!recipe->derive_many || mathematical);
  if (!sharing && !fact_count && !formal) return derive(recipe,arguments);
  ScratchMark frame=theory_scratch_mark();
  proof_profile_enter(recipe->name);
  if (sharing && !formal) ++stats.applications;
  size_t i=0;
  if (sharing) for (;i<count;++i) if (same(&entries[i].recipe,recipe)) break;
  Theorem lemma;
  if (!sharing || (i==count && count==capacity)) {
    if (!fact_count && !formal) {
      Theorem result=derive(recipe,arguments); proof_profile_leave();
      return theory_scratch_return(frame,result);
    }
    observe_build(recipe,true);
    lemma=derive_formal(recipe);
    observe_build(recipe,false);
  } else {
    if (i==count) {
      entries[count++]=(Entry){.recipe=*recipe,.theorem=theory_cache_reserve()};
      proof_profile_enter("recipe build");
      ScratchMark building=theory_scratch_mark();
      observe_build(recipe,true);
      Theorem proof=derive_formal(recipe);
      ThmBody h=*get_thm(proof);
      Theorem u=proof_refl(h.x), v=proof_refl(h.y), out=proof_refl(h.out);
      theory_require(rule_substitute1(proof,u,v,out,entries[i].theorem),"store derived recipe theorem");
      entries[i].ready=true; ++stats.builds;
      theory_scratch_reset(building);
      observe_build(recipe,false);
      proof_profile_leave();
    }
    theory_require(entries[i].ready,"recursive proof recipe");
    lemma=entries[i].theorem;
  }
  if (formal) {
    proof_profile_leave();
    return theory_scratch_return(frame,lemma);
  }
  proof_profile_enter("recipe instantiate");
  size_t left=recipe->arity/2+recipe->arity%2;
  Instance in={.x=pack(arguments,left),
               .y=recipe->arity==1 ? Y : pack(arguments+left,recipe->arity-left),
               .fixed_operator=recipe->derive_for!=NULL,.operator=recipe->parameter,
               .facts=facts,.fact_count=fact_count};
  in.memo=in.local; in.capacity=sizeof(in.local)/sizeof(*in.local);
  ThmBody h=*get_thm(lemma);
  Theorem u=substitute(&in,h.x), v=substitute(&in,h.y), out=substitute(&in,h.out);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute1(lemma,u,v,out,result),"instantiate shared recipe");
  if (recipe->equation) {
    Theorem rhs=substitute(&in,h.f), dest=theory_scratch_reserve(3);
    unique_out(result,rhs,dest,dest+1);
    result=dest;
  }
  if (in.memo!=in.local) free(in.memo);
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

Theorem proof_recipe_apply(const ProofRecipe *recipe, Symbol a, Symbol b, Symbol c) {
  theory_require(recipe->arity<=3,"three-argument recipe interface");
  Symbol arguments[]={a,b,c};
  return proof_recipe_apply_many(recipe,arguments);
}
