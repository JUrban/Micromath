#include <stdlib.h>
#include <inttypes.h>
#include <string.h>
#include "prover/core/lemma-store.h"
#include "prover/core/load-axioms.h"
#include "prover/core/library.h"
#include "prover/core/recipes.h"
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
void proof_recipes_observe_builds(ProofRecipeBuildObserver observer) { build_observer=observer; }
static void observe_build(const ProofRecipe *recipe,bool entering) {
  if (build_observer) build_observer(recipe,entering);
}

void proof_recipes_begin(size_t size, const Symbol *constructors, size_t constructor_count) {
  theory_require(!entries && size && size<=SIZE_MAX/sizeof(*entries) && constructors &&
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
  theory_require(entries!=NULL,"recipe scope end");
  for (size_t i=0;i<count;++i) if (!entries[i].borrowed) theory_cache_release(entries[i].theorem);
  free(entries); free(atoms); entries=NULL; atoms=NULL; count=capacity=atom_count=atom_capacity=0;
  theory_scratch_reset(scope);
}
void proof_recipes_retain_boolean(void) {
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
  theory_require(entries && symbol<theory_symbol_count(),"recipe constructor extension");
  if(symbol<atom_capacity && atoms[symbol])return;
  if(symbol>=atom_capacity) {
    size_t next=atom_capacity;
    while(next<=symbol){theory_require(next<=SIZE_MAX/2,"recipe constructor capacity");next*=2;}
    unsigned char *more=realloc(atoms,next);
    theory_require(more!=NULL,"recipe constructor extension allocation");
    atoms=more;memset(atoms+atom_capacity,0,next-atom_capacity);atom_capacity=next;
  }
  atoms[symbol]=1;++atom_count;
}

typedef struct { Symbol symbol; Theorem proof; } Memo;
typedef struct { Symbol f,x,y; Theorem proof; } AppMemo;
typedef struct {
  const Theorem *facts;
  size_t fact_count;
  const Theorem *conclusions;
  size_t conclusion_count;
  AppMemo apps[128];
  size_t app_count;
  Symbol x,y,operator;
  bool fixed_operator, imported_vocabulary;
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
  for (size_t i=0;i<in->conclusion_count;++i) {
    ThmBody h=*get_thm(in->conclusions[i]);
    if (h.f==f && h.x==x && h.y==y) return in->conclusions[i];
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

/* Anonymous axiom subterms remain templates; only declared operators are
 * constructors when using the imported vocabulary outside a recipe scope. */
static bool template_constructor(Symbol s, bool imported_vocabulary) {
  if (s<2 || prover_library_constructor(s) || (s<atom_capacity && atoms[s]))
    return true;
  if (s==boolean.Not || s==boolean.And || s==boolean.Or || s==boolean.Impl ||
      s==boolean.Pair || s==boolean.P0 || s==boolean.P1)
    return true;
  SymbolSyntax syntax;
  return imported_vocabulary && prover_foundation_symbol(s) &&
         prover_library_syntax(s,&syntax);
}
bool proof_template_constructor(Symbol s) {
  return template_constructor(s,!atom_count);
}

/* Share every template subexpression within this instance. Its temporary
 * proofs stay live until the complete instance has been assembled. */
static Theorem substitute(Instance *in, Symbol s) {
  for (size_t i=0;i<in->count;++i) if (in->memo[i].symbol==s) return in->memo[i].proof;
  TheoryNode node=theory_node(s);
  bool constructor=template_constructor(s,in->imported_vocabulary) ||
                   (in->fixed_operator && s==in->operator);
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
bool proof_recipe_shared(const ProofRecipe *recipe) {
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
  Theorem u=substitute(in,h.x), v=substitute(in,h.y), out=substitute(in,h.out);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute1(lemma,u,v,out,result),"instantiate shared recipe");
  if (equation) {
    Theorem rhs=substitute(in,h.f), dest=theory_scratch_reserve(3);
    unique_out(result,rhs,dest,dest+1);
    result=dest;
  }
  return result;
}
static Theorem instantiate_template(Theorem lemma,Instance *in,bool equation) {
  in->memo=in->local;in->capacity=sizeof(in->local)/sizeof(*in->local);
  Theorem result=instantiate_shared_template(lemma,in,equation);
  if(in->memo!=in->local)free(in->memo);
  return result;
}
void proof_applications_instantiate_facts(size_t n,const Theorem *lemmas,Symbol x,Symbol y,
                                         size_t fact_count,const Theorem *facts,Theorem *results){
  theory_require((!n||(lemmas&&results))&&(!fact_count||facts),"shared application templates");
  ScratchMark frame=theory_scratch_mark();
  Instance in={.x=x,.y=y,.facts=facts,.fact_count=fact_count,.conclusions=results,
               .imported_vocabulary=!atom_count};
  in.memo=in.local;in.capacity=sizeof(in.local)/sizeof(*in.local);
  for(size_t i=0;i<n;++i){
    results[i]=instantiate_shared_template(lemmas[i],&in,false);
    /* A following template can consume this checked conclusion directly,
     * rather than reconstructing its application as an intermediate term. */
    ++in.conclusion_count;
  }
  if(in.memo!=in.local)free(in.memo);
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
Theorem proof_template_substitute(Symbol symbol,Symbol x,Symbol y) {
  ScratchMark frame=theory_scratch_mark();
  Instance in={.x=x,.y=y,.imported_vocabulary=!atom_count};
  in.memo=in.local;in.capacity=sizeof(in.local)/sizeof(*in.local);
  Theorem result=substitute(&in,symbol);
  if(in.memo!=in.local)free(in.memo);
  return theory_scratch_return(frame,result);
}

static Theorem apply_recipe(const ProofRecipe *recipe,const Symbol *arguments,
                            size_t fact_count,const Theorem *facts,bool formal) {
  theory_require((recipe->derive!=NULL)+(recipe->derive_for!=NULL)+(recipe->derive_many!=NULL)==1,
                 "recipe callback");
  theory_require((arguments || formal) && recipe->arity>=1 && (recipe->derive_many || recipe->arity<=3),"recipe arity");
  theory_require(!fact_count || facts,"recipe facts");
  bool sharing=entries && (!recipe->derive_many || mathematical);
  ScratchMark frame=theory_scratch_mark();
  proof_profile_enter(recipe->name);
  if (sharing && !formal) ++stats.applications;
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
  if (!sharing || (i==count && count==capacity)) {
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
        if (key) lemma_store_publish(key,entries[i].theorem);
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

static Theorem library_template_existing(void *data) { return *(Theorem *)data; }
Theorem proof_recipe_library_template(const ProofRecipe *recipe) {
  char *key=recipe_key(recipe);
  if(!key) return proof_recipe_template(recipe);
  Theorem result=lemma_find(key,NULL);
  if(!result) {
    Theorem built=proof_recipe_template(recipe);
    result=lemma_require(key,*get_thm(built),library_template_existing,&built);
  }
  free(key);return result;
}

Theorem proof_recipe_apply(const ProofRecipe *recipe, Symbol a, Symbol b, Symbol c) {
  theory_require(recipe->arity<=3,"three-argument recipe interface");
  Symbol arguments[]={a,b,c};
  return proof_recipe_apply_many(recipe,arguments);
}
