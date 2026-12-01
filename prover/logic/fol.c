#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/load-axioms.h"
#include <string.h>
#include <stdlib.h>
#include <stdio.h>
#include <errno.h>
#include "prover/core/profile.h"
#include "prover/logic/fol.h"
#include "prover/logic/proof-view.h"
#include "prover/sets/context.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"

/* Opt-in budgets for each public comparison/evaluation. Parent scopes retain
 * all nested work, including lazy transport-law preparation. */
static bool fol_budget(TheoryBudget *scope,const char *name,Symbol a,Symbol b) {
  static bool initialized;
  static uint64_t limits[2];
  if(!initialized) {
    const char *names[]={"MICROMATH_FOL_STEP_LIMIT","MICROMATH_FOL_UNFOLD_LIMIT"};
    for(unsigned i=0;i<2;++i) {
      const char *value=getenv(names[i]);if(!value)continue;
      theory_require(*value && strspn(value,"0123456789")==strlen(value),names[i]);
      errno=0;char *end;unsigned long long n=strtoull(value,&end,10);
      theory_require(!errno && !*end && n<=UINT64_MAX,names[i]);limits[i]=n;
    }
    initialized=true;
  }
  if(!limits[0] && !limits[1])return false;
  theory_budget_begin(scope,name,a,b,limits[0],limits[1]);return true;
}
#define BUDGETED_FOL(name, args, call, first, second) \
  static Theorem name##_budget_body args; \
  PROFILE_PROOF(name,args,call) { \
    TheoryBudget scope; bool active=fol_budget(&scope,#name,first,second); \
    Theorem result=name##_budget_body call; \
    if(active)theory_budget_end(&scope); \
    return result; \
  } \
  static Theorem name##_budget_body args

static Theorem unary_arguments(Symbol s) {
  TheoryNode node=theory_node(s);
  if(node.unary)return node.unary;
  if(node.constant)return node.constant;
  if(s==Y || (s!=X && !node.definition))return 0;
  Theorem t=theory_scratch_reserve(1);
  if(s==X){theory_require(rule_proj1(X,X,t),"unary argument projection");return t;}
  ThmBody h=*get_thm(node.definition);
  Theorem a=unary_arguments(h.x),b=h.x==h.y?a:unary_arguments(h.y);
  if(!a || !b)return 0;
  theory_require(rule_substitute2(node.definition,a,b,node.definition,t),"unary definition arguments");
  return t;
}
Theorem fol_prove_unary(Symbol operation) {
  Theorem unary_law=theory_node(operation).unary;
  if(unary_law) return unary_law;
  ScratchMark mark=theory_scratch_mark();
  Theorem direct=unary_arguments(operation);
  if(direct){direct=theory_keep(direct);theory_unary(operation,direct);theory_scratch_reset(mark);return direct;}
  Theorem first=proof_expand(operation,X,Y),second=proof_expand(operation,X,X);
  Theorem middle=fol_equal(get_thm(first)->f,get_thm(second)->f);
  Theorem result=proof_trans(proof_trans(first,middle),proof_symm(second));
  result=proof_as_application(result,operation,X,X);
  result=theory_keep(result);theory_unary(operation,result);
  theory_scratch_reset(mark);return result;
}

Theorem fol_prove_constant(Symbol operation) {
  if(theory_node(operation).constant)return theory_node(operation).constant;
  ScratchMark mark=theory_scratch_mark();
  Theorem x=proof_substitute(operation,X,X),y=proof_substitute(operation,Y,Y);
  theory_require(get_thm(x)->out==operation && get_thm(y)->out==operation,
                 "definition is substitution-independent");
  Theorem laws=theory_reserve(2);
  axioms_copy_theorem(x,laws);axioms_copy_theorem(y,laws+1);
  theory_constant(operation,laws);theory_scratch_reset(mark);return laws;
}

static FolFold *folds;
/* Index both operator heads and active scope addresses. Keep the stack for
 * lifetime checks and restore shadowed registrations on pop. Looking up an
 * operator must not scan every source statement on each recursive match. */
typedef struct { uint64_t key; FolFold *scope; unsigned kind; } FoldEntry;
static FoldEntry *fold_index;
static size_t fold_capacity,fold_used,fold_tombs;
static size_t fold_hash(uint64_t key,unsigned kind) {
  key^=(uint64_t)kind*UINT64_C(0x9e3779b97f4a7c15);
  key=(key^(key>>30))*UINT64_C(0xbf58476d1ce4e5b9);
  key=(key^(key>>27))*UINT64_C(0x94d049bb133111eb);
  return (size_t)(key^(key>>31));
}
static void fold_rehash(size_t capacity) {
  FoldEntry *next=calloc(capacity,sizeof(*next));
  theory_require(next!=NULL,"folding index allocation");
  for(size_t i=0;i<fold_capacity;++i)if(fold_index[i].scope) {
    FoldEntry e=fold_index[i];size_t j=fold_hash(e.key,e.kind)&(capacity-1);
    while(next[j].kind)j=(j+1)&(capacity-1);
    next[j]=e;
  }
  free(fold_index);fold_index=next;fold_capacity=capacity;fold_tombs=0;
}
static FoldEntry *fold_entry(uint64_t key,unsigned kind,bool create) {
  if(create && (!fold_capacity || (fold_used+fold_tombs+1)*2>=fold_capacity))
    fold_rehash(fold_used*4>=fold_capacity? (fold_capacity?fold_capacity*2:64):fold_capacity);
  if(!fold_capacity)return NULL;
  size_t i=fold_hash(key,kind)&(fold_capacity-1),empty=SIZE_MAX;
  while(fold_index[i].kind) {
    if(fold_index[i].kind==kind && fold_index[i].key==key)return fold_index+i;
    if(!fold_index[i].scope && empty==SIZE_MAX)empty=i;
    i=(i+1)&(fold_capacity-1);
  }
  if(!create)return NULL;
  if(empty!=SIZE_MAX){i=empty;--fold_tombs;}
  fold_index[i]=(FoldEntry){.key=key,.kind=kind};++fold_used;
  return fold_index+i;
}
static FolFold *fold_lookup(uint64_t key,unsigned kind) {
  FoldEntry *e=fold_entry(key,kind,false);return e?e->scope:NULL;
}
static void fold_remove(uint64_t key,unsigned kind) {
  FoldEntry *e=fold_entry(key,kind,false);
  theory_require(e && e->scope,"registered folding scope");
  *e=(FoldEntry){.kind=3};--fold_used;++fold_tombs;
}
/* Definitions depend only on older symbols. While proving one transport
 * law, retain the folds for its dependencies, but never invoke itself. */
static Symbol deriving_fold;
void fol_fold_begin(FolFold *scope, Symbol operation) {
  fol_fold_binder_begin(scope,operation,0);
}
static void fold_begin(FolFold *scope, Symbol operation,unsigned binders) {
  theory_require(scope && operation>Y && theory_node(operation).definition,"defined folding operator");
  theory_require(!fold_lookup((uintptr_t)scope,2),"distinct folding scope");
  /* Evaluation chooses a normal form using these folds. Exact comparisons
   * and kernel substitution results retain their meaning across scopes. */
  if (proof_cache_active()) proof_cache_invalidate(PROOF_CACHE_EVALUATE);
  FolFold *previous_operation=fold_lookup(operation,1);
  *scope=(FolFold){.operation=operation,.definition=theory_retain(theory_node(operation).definition),
    .previous=folds,.previous_operation=previous_operation,.binders=binders};folds=scope;
  fold_entry(operation,1,true)->scope=scope;
  fold_entry((uintptr_t)scope,2,true)->scope=scope;
}
void fol_fold_binder_begin(FolFold *scope, Symbol operation,unsigned binders) {
  theory_require(binders<4,"folding binder mask");
  fold_begin(scope,operation,binders);
}
void fol_unfold_begin(FolFold *scope, Symbol operation) {
  FolFold *previous=fold_lookup(operation,1);
  fold_begin(scope,operation,previous?previous->binders:0);
  scope->unfold=true;
}
void fol_fold_function_data_begin(FolFold *scope,Symbol operation) {
  fold_begin(scope,operation,2);
  scope->function_data=true;
}
void fol_fold_model_begin(FolFold *scope, Symbol operation,bool second) {
  fold_begin(scope,operation,second?8:4);
}
static Symbol model_rebase(Symbol value,Symbol env) {
  return term(boolean.Pair,ctx_comp(unary(boolean.P0,value),env),
              ctx_comp(unary(boolean.P1,value),ctx_keep(env)));
}
static Symbol rebase_argument(Symbol value,Symbol env,unsigned mask,bool second) {
  unsigned bit=second?2:1;
  if(mask&(bit<<2)) return model_rebase(value,env);
  return mask&bit?quant_rebase(value,env):ctx_comp(value,env);
}
void fol_fold_end(FolFold *scope) {
  theory_require(scope && folds==scope,"nested folding scopes");
  /* Evaluation chooses a normal form using these folds. Exact comparisons
   * and kernel substitution results retain their meaning across scopes. */
  if (proof_cache_active()) proof_cache_invalidate(PROOF_CACHE_EVALUATE);
  folds=scope->previous; theory_release(scope->definition);
  if(scope->previous_operation)fold_entry(scope->operation,1,false)->scope=scope->previous_operation;
  else fold_remove(scope->operation,1);
  fold_remove((uintptr_t)scope,2);
  if(!folds){free(fold_index);fold_index=NULL;fold_capacity=fold_used=fold_tombs=0;}
}
void fol_operators_begin(FolFold *storage,size_t count,const FolOperator *ops) {
  theory_require(!count || (storage && ops),"operator group storage");
  /* Validate the entire descriptor before touching the fold stack. */
  for(size_t i=0;i<count;++i) {
    theory_require(ops[i].operation>Y && theory_node(ops[i].operation).definition,
                   "defined operator interface");
    theory_require(ops[i].binders<4 && ops[i].arity>=-1 && ops[i].arity<=2,
                   "operator interface signature");
  }
  for(size_t i=0;i<count;++i) {
    if(ops[i].arity==0)fol_prove_constant(ops[i].operation);
    else if(ops[i].arity==1)fol_prove_unary(ops[i].operation);
  }
  for(size_t i=0;i<count;++i) {
    if(proof_recipes_active())proof_recipes_add_constructor(ops[i].operation);
    fol_fold_binder_begin(storage+i,ops[i].operation,ops[i].binders);
  }
  if(count && !proof_recipes_active()) {
    proof_constructors_begin(&storage[0].constructors);storage[0].owns_constructors=true;
    for(size_t i=0;i<count;++i)proof_recipes_add_constructor(ops[i].operation);
  }
}
void fol_operators_end(FolFold *storage,size_t count) {
  /* Callers may append several operator groups to one storage array and
   * close the combined range. Retire every owned vocabulary in stack order. */
  while(count){
    FolFold *scope=storage+--count;bool constructors=scope->owns_constructors;
    fol_fold_end(scope);
    if(constructors)proof_constructors_end(&scope->constructors);
  }
}
/* While deriving a context law, process each named definition dependency
 * through its own law. Context maps have their own substitution rules. */
static bool context_dependency(Symbol operation,SymbolSyntax *syntax) {
  return deriving_fold && operation>Y && operation<deriving_fold &&
    !prover_foundation_symbol(operation) && !prover_library_matches(operation,LIB_KEEP) &&
    theory_node(operation).definition && prover_library_syntax(operation,syntax);
}
static bool folded(Symbol operation) {
  FolFold *scope=fold_lookup(operation,1);
  if(scope && scope->unfold)return false;
  if ((!deriving_fold || operation<deriving_fold) && scope)return true;
  SymbolSyntax syntax;return context_dependency(operation,&syntax);
}
static unsigned folded_binders(Symbol operation) {
  FolFold *f=fold_lookup(operation,1);if(f)return f->binders;
  SymbolSyntax syntax;return context_dependency(operation,&syntax)?syntax.bind_mask:0;
}
static Theorem expand_folded(Symbol op,Symbol a,Symbol b) {
  Theorem definition=theory_node(op).definition;ThmBody h=*get_thm(definition);
  Theorem first=proof_template_substitute(h.x,a,b),second=h.x==h.y?first:proof_template_substitute(h.y,a,b);
  Theorem out=proof_app(h.f,get_thm(first)->out,get_thm(second)->out),t=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,first,second,out,t),"folded operator expansion");
  return proof_equation_symm(t);
}
static Theorem folded_context_derive(Symbol op, Symbol a, Symbol b, Symbol env) {
  const char *name=theory_node(op).name;
  proof_profile_enter("context theorem derivation");
  proof_profile_enter(name ? name : "anonymous context operator");
  unsigned binders=folded_binders(op);
  Symbol previous=deriving_fold; deriving_fold=op;
  Symbol first=rebase_argument(a,env,binders,false);
  Symbol second=rebase_argument(b,env,binders,true);
  Theorem left=proof_congruence(context.Comp,expand_folded(op,a,b),proof_refl(env));
  Theorem right=expand_folded(op,first,second);
  Theorem middle=fol_equal(get_thm(left)->f,get_thm(right)->f);
  Theorem result=proof_trans(proof_trans(left,middle),proof_symm(right));
  deriving_fold=previous;
  theory_require(result!=0,"proved context law for folded definition");
  proof_profile_leave();proof_profile_leave();
  return result;
}
static ProofRecipe context_recipe(Symbol op,unsigned binders) {
  static const char *names[]={"folded definition context.v1","folded definition binder1 context.v1","folded definition binder2 context.v1","folded definition binders context.v1",
    "folded definition model1 context.v1",NULL,NULL,NULL,"folded definition model2 context.v1"};
  theory_require(binders<9 && names[binders],"supported context argument shape");
  return (ProofRecipe){.name=names[binders],.arity=3,.equation=true,
    .parameter=op,.derive_for=folded_context_derive};
}
static Theorem definition_context(Symbol op,Symbol a,Symbol b,Symbol env,unsigned binders) {
  /* Automatically discovered dependencies need the same proved arity laws
   * for constants as explicit fol_operators_begin entries. Otherwise a closed definition
   * retains spurious X/Y applications after transport and cannot match its
   * bare occurrence inside a binder. Metadata requests a proof, not a rule. */
  SymbolSyntax syntax;
  if(prover_library_syntax(op,&syntax)) {
    if(syntax.arity==0 && !theory_node(op).constant)fol_prove_constant(op);
    /* Unary views are established by explicit interfaces. Changing them
     * during transport can invalidate terms already constructed by callers. */
  }
  ProofRecipe recipe=context_recipe(op,binders);
  proof_recipe_library_template(&recipe);
  return proof_recipe_apply(&recipe,a,b,env);
}
Theorem fol_fold_context(Symbol op,Symbol a,Symbol b,Symbol env) {
  theory_require(folded(op),"registered context operator");
  return definition_context(op,a,b,env,folded_binders(op));
}
static Theorem folded_context(Symbol op,Symbol a,Symbol b,Symbol env) {
  return definition_context(op,a,b,env,folded_binders(op));
}
/* Data is consumed under a function argument, so keep(Tail) followed by
 * rebasing at a witness cancels there. Do not identify keep(Id) with Id:
 * that would require an unjustified eta rule for arbitrary pair values. */
static Theorem model_weakening_derive(Symbol data,Symbol witness,Symbol unused) {
  (void)unused;
  Symbol shifted=quant_rebase(ctx_comp(data,ctx_keep(context.Tail)),ctx_extend(witness));
  return fol_equal(shifted,quant_rebase(data,context.Id));
}
static Theorem model_weakening(Symbol data,Symbol witness) {
  ProofRecipe recipe={.name="binder function-data weakening.v1",.arity=2,.equation=true,
    .derive=model_weakening_derive};
  proof_recipe_library_template(&recipe);
  return proof_recipe_apply(&recipe,data,witness,Y);
}
static Theorem folded_model_cancel_derive(Symbol op,Symbol a,Symbol data,Symbol witness) {
  /* The context theorem at Id already proves that this operator ignores
   * the extra explicit pair wrapper. Reuse it instead of unfolding the
   * operator again to establish the same binder property. */
  Theorem law=folded_context(op,a,data,context.Id);
  Theorem first=proof_symm(ctx_right_identity(a));
  Theorem second=model_weakening(data,witness);
  return proof_trans(proof_trans(proof_congruence(op,first,second),proof_symm(law)),
                     ctx_right_identity(term(op,a,data)));
}
static Theorem folded_model_cancel(Symbol op,Symbol a,Symbol data,Symbol witness) {
  ProofRecipe recipe={.name="folded binder model cancellation.v2",.arity=3,.equation=true,
    .parameter=op,.derive_for=folded_model_cancel_derive};
  return proof_recipe_apply(&recipe,a,data,witness);
}
bool fol_fold_signature(Symbol op, unsigned *mask) {
  if (!folded(op))
    return false;
  *mask = folded_binders(op);
  return true;
}
/* A folding scope controls normal forms and which missing laws may be built.
 * An already proved transport law remains usable after that scope ends.
 * Ordinary matching may still unfold the operator when needed. */
static bool available_context(Symbol op,unsigned *binders) {
  if(deriving_fold && op>=deriving_fold) return false;
  if(folded(op)) { *binders=folded_binders(op);return true; }
  /* Ordinary expression nodes have neither a name nor library syntax.
   * Explicit scopes above also support anonymous operators. */
  SymbolSyntax syntax;
  if(op<=Y || (!theory_node(op).name && !prover_library_syntax(op,&syntax))) return false;
  for(unsigned mask=0;mask<9;++mask) {
    if(mask>4 && mask<8) continue;
    ProofRecipe recipe=context_recipe(op,mask);
    if(proof_recipe_find(&recipe)) { *binders=mask;return true; }
  }
  return false;
}

static ThmBody app(Symbol value, Symbol operation) {
  if (value == operation)
    return (ThmBody){value, operation, X, theory_node(operation).unary ? X : Y};
  Theorem d = theory_node(value).definition;
  theory_require(d != 0, "expected a quantified application");
  ThmBody h = *get_thm(d);
  theory_require(h.f == operation, "unexpected quantified operation");
  return h;
}

static Theorem quant_definition(Symbol formula, bool existential) {
  ScratchMark mark = theory_scratch_mark();
  Symbol unary_op = existential ? quantifiers.Exists : quantifiers.All;
  Symbol binary_op = existential ? quantifiers.ExistsAnd : quantifiers.AllImpl;
  if (formula == unary_op)
    return theory_scratch_return(mark, proof_refl(formula));
  if (formula == binary_op) {
    Theorem result = existential ? quant_exists_and_definition(X, Y) : quant_all_implies_definition(X, Y);
    return theory_scratch_return(mark, result);
  }
  Theorem d = theory_node(formula).definition;
  theory_require(d != 0, "expected a quantifier");
  ThmBody h = *get_thm(d);
  if (h.f == unary_op)
    return theory_scratch_return(mark, proof_refl(formula));
  theory_require(h.f == binary_op, "expected the requested quantifier");
  return theory_scratch_return(mark, existential ? quant_exists_and_definition(h.x, h.y)
                                                 : quant_all_implies_definition(h.x, h.y));
}

Symbol fol_body(Symbol quantified, bool existential) {
  Symbol unary_op=existential ? quantifiers.Exists : quantifiers.All;
  Symbol binary_op=existential ? quantifiers.ExistsAnd : quantifiers.AllImpl;
  Symbol connective=existential ? boolean.And : boolean.Impl;
  if (quantified==unary_op) return X;
  if (quantified==binary_op) return connective;
  Theorem definition=theory_node(quantified).definition;
  theory_require(definition!=0,"expected a quantifier");
  ThmBody h=*get_thm(definition);
  theory_require(h.f==unary_op || h.f==binary_op,"expected the requested quantifier");
  return h.f==unary_op ? h.x : term(connective,h.x,h.y);
}

Symbol fol_witness(Symbol quantified, bool existential) {
  Symbol body = fol_body(quantified, existential);
  return quant_choice(existential ? body : unary(boolean.Not, body));
}

static bool connective(Symbol op) {
  return op == boolean.Not || op == boolean.And || op == boolean.Or || op == boolean.Impl ||
         prover_library_matches(op, LIB_IFF) || prover_library_matches(op, LIB_XOR);
}

/* Exact substitution results owned by one evaluation or matching attempt.
 * Adopt scratch results in place; never take ownership of library facts. */
typedef struct { Symbol source; Theorem proof; } EnvironmentReduction;
typedef struct {
  EnvironmentReduction *environments;
  size_t environment_capacity,environment_count;
} EnvironmentMemo;
static size_t environment_slot(Symbol source,const EnvironmentReduction *table,size_t capacity) {
  size_t at=fold_hash(source,0)&(capacity-1);
  while(table[at].proof && table[at].source!=source)at=(at+1)&(capacity-1);
  return at;
}
static Theorem environment_find(EnvironmentMemo *m,Symbol source) {
  return m->environment_count?m->environments[environment_slot(source,m->environments,m->environment_capacity)].proof:0;
}
static void environment_save(EnvironmentMemo *m,Symbol source,Theorem result) {
  if(!result || theory_is_reserved(result))return;
  if(get_thm(result)->out!=source) {
    theory_diagnose_terms("environment reduction source",source,get_thm(result)->out);
    theory_require(false,"environment reduction source");
  }
  if(m->environment_count>=m->environment_capacity/2) {
    size_t next=m->environment_capacity?m->environment_capacity*2:64;
    theory_require(next>m->environment_capacity && next<=SIZE_MAX/sizeof(EnvironmentReduction),"environment reduction capacity");
    EnvironmentReduction *table=calloc(next,sizeof(*table));
    theory_require(table!=NULL,"environment reduction allocation");
    for(size_t i=0;i<m->environment_capacity;++i)if(m->environments[i].proof) {
      EnvironmentReduction e=m->environments[i];table[environment_slot(e.source,table,next)]=e;
    }
    free(m->environments);m->environments=table;m->environment_capacity=next;
  }
  theory_require(theory_cache_adopt(result),"environment reduction ownership");
  m->environments[environment_slot(source,m->environments,m->environment_capacity)]=(EnvironmentReduction){source,result};
  ++m->environment_count;
}
static Theorem environment_export(EnvironmentMemo *m,Theorem result) {
  if(result && environment_find(m,get_thm(result)->out)==result) {
    /* Export just the final borrowed reduction into caller scratch before
     * releasing the intermediate environment facts. */
    ThmBody h=*get_thm(result);
    Theorem dest=theory_scratch_reserve(1);
    theory_require(rule_substitute1(result,proof_refl(h.x),proof_refl(h.y),proof_refl(h.out),dest),"environment result copy");
    result=dest;
  }
  return result;
}
static Theorem environment_end(EnvironmentMemo *m,Theorem result) {
  result=environment_export(m,result);
  for(size_t i=0;i<m->environment_capacity;++i)if(m->environments[i].proof)theory_cache_release(m->environments[i].proof);
  free(m->environments);m->environments=NULL;m->environment_count=m->environment_capacity=0;
  return result;
}
/* Evaluate DAG nodes once per environment, separately for object and
 * rounded values. A public call owns its scope; nested calls made while
 * deriving a transport lemma save/restore the caller's scope, so different
 * folding policies cannot reuse each other's chosen normal forms. */
typedef struct { EnvironmentMemo plain,rounded; } EvaluationMemo;
static EvaluationMemo *evaluation_memo;
static Theorem evaluate_in_uncached(Symbol,Symbol);
static Theorem evaluate_rounded_in_uncached(Symbol,Symbol);
static Theorem evaluate_memoized(Symbol formula,Symbol env,bool rounded) {
  EnvironmentMemo *memo=rounded?&evaluation_memo->rounded:&evaluation_memo->plain;
  Symbol source=ctx_comp(formula,env);
  if(rounded)source=ite_round(source);
  Theorem result=environment_find(memo,source);
  if(result)return result;
  result=rounded?evaluate_rounded_in_uncached(formula,env):evaluate_in_uncached(formula,env);
  /* Imported applications can predate registration of a unary law. The
   * primitive evaluator may return the canonical diagonal alias instead. */
  if(get_thm(result)->out!=source) {
    Theorem definition=theory_node(formula).definition;
    theory_require(definition!=0,"evaluation alias definition");
    Theorem alias=proof_congruence(context.Comp,proof_equation(definition),proof_refl(env));
    if(rounded)alias=ite_rewrite(alias,proof_refl(boolean.True),proof_refl(boolean.False));
    result=proof_trans(alias,result);
  }
  environment_save(memo,source,result);
  return result;
}
static Theorem evaluate_in(Symbol formula,Symbol env) {return evaluate_memoized(formula,env,false);}
static Theorem evaluate_rounded_in(Symbol formula,Symbol env) {return evaluate_memoized(formula,env,true);}
static Theorem evaluation_end(EvaluationMemo *memo,EvaluationMemo *previous,Theorem result) {
  result=environment_end(&memo->plain,result);
  result=environment_end(&memo->rounded,result);
  evaluation_memo=previous;
  return result;
}

static Theorem evaluate_pair(Symbol a, Symbol b, Symbol env) {
  Theorem result=set_upair_context(a,b,env);
  Theorem first=evaluate_in(a,env), second=a==b ? first : evaluate_in(b,env);
  return proof_trans(result,proof_congruence(sets.Upair,first,second));
}
static Theorem evaluate_subset(Symbol a, Symbol b, Symbol env) {
  Theorem result=set_subset_context(a,b,env);
  Theorem first=evaluate_in(a,env), second=a==b ? first : evaluate_in(b,env);
  return proof_trans(result,proof_congruence(sets.Subset,first,second));
}
static Theorem evaluate_bigunion(Symbol a, Symbol env) {
  Theorem result=set_bigunion_context(a,env);
  Theorem first=evaluate_in(a,env);
  return proof_trans(result,proof_congruence(sets.Bigunion,first,first));
}

static Theorem evaluate_in_uncached(Symbol formula, Symbol env) {
  ScratchMark mark = theory_scratch_mark();
  if (env == context.Id)
    return theory_scratch_return(mark,ctx_right_identity(formula));
  if (formula == boolean.True || formula == boolean.False)
    return theory_scratch_return(mark, ctx_normalize(formula, env));
  ThmBody h;
  if (formula == quantifiers.All || formula == quantifiers.Exists || formula == quantifiers.Choice || formula == quantifiers.AllImpl ||
      formula == quantifiers.ExistsAnd || (sets.Powerset && formula==sets.Powerset) || (sets.Subset && formula==sets.Subset) || (sets.Bigunion && formula==sets.Bigunion) ||
      (sets.IsTransitiveSet && formula==sets.IsTransitiveSet) || (sets.Upair && formula==sets.Upair) || (sets.Singleton && formula==sets.Singleton) || (sets.Iunion && formula==sets.Iunion) ||
      (sets.Union2 && formula==sets.Union2) || formula == conditional.RoundBool || connective(formula) || folded(formula))
    h = (ThmBody){formula, formula, X, theory_node(formula).unary ? X : Y};
  else {
    Theorem d = theory_node(formula).definition;
    if (!d)
      return theory_scratch_return(mark, ctx_normalize(formula, env));
    h = *get_thm(d);
  }
  if (folded(h.f)) {
    Theorem result=folded_context(h.f,h.x,h.y,env);
    unsigned binders=folded_binders(h.f);
    Theorem a=binders&5?proof_refl(rebase_argument(h.x,env,binders,false)):evaluate_in(h.x,env);
    Theorem b=binders&10?proof_refl(rebase_argument(h.y,env,binders,true)):evaluate_in(h.y,env);
    result=proof_trans(result,proof_congruence(h.f,a,b));
    FolFold *scope=fold_lookup(h.f,1);
    if(scope && scope->function_data && theory_node(h.y).definition && theory_node(env).definition) {
      ThmBody model=*get_thm(theory_node(h.y).definition),stack=*get_thm(theory_node(env).definition);
      if(model.f==context.Comp && model.y==ctx_keep(context.Tail) && stack.f==boolean.Pair && stack.y==context.Id)
        result=proof_trans(result,folded_model_cancel(h.f,get_thm(a)->f,model.x,stack.x));
    }
    return theory_scratch_return(mark,result);
  }
  if (h.f == quantifiers.AllImpl || h.f == quantifiers.ExistsAnd) {
    Theorem expanded = quant_definition(formula, h.f == quantifiers.ExistsAnd);
    Symbol next = get_thm(expanded)->f;
    Theorem result = proof_congruence(context.Comp, expanded, proof_refl(env));
    return theory_scratch_return(mark, proof_trans(result, evaluate_in(next, env)));
  }
  if (h.f == quantifiers.All || h.f == quantifiers.Exists) {
    return theory_scratch_return(mark, h.f == quantifiers.All ? quant_all_context(h.x, env)
                                                              : quant_exists_context(h.x, env));
  }
  if (h.f==quantifiers.Choice)
    return theory_scratch_return(mark,quant_choice_context(h.x,env));
  if (h.f == context.Comp) {
    Theorem result=ctx_associative(h.x,h.y,env);
    Theorem map=evaluate_in(h.y,env);
    result=proof_trans(result,proof_congruence(context.Comp,proof_refl(h.x),map));
    return theory_scratch_return(mark,proof_trans(result,evaluate_in(h.x,get_thm(map)->f)));
  }
  if (h.f == context.Let) {
    Theorem expanded=proof_expand(context.Let,h.x,h.y);
    Theorem result=proof_congruence(context.Comp,expanded,proof_refl(env));
    result=proof_trans(result,ctx_associative(h.y,ctx_extend(h.x),env));
    Theorem map=ctx_congruence(boolean.Pair,h.x,context.Id,env);
    map=proof_trans(map,proof_congruence(boolean.Pair,evaluate_in(h.x,env),ctx_left_identity(env)));
    result=proof_trans(result,proof_congruence(context.Comp,proof_refl(h.y),map));
    return theory_scratch_return(mark,proof_trans(result,evaluate_in(h.y,get_thm(map)->f)));
  }
  if (h.f == context.Lift) {
    Theorem d=theory_node(env).definition;
    ThmBody stack=env==boolean.Pair ? (ThmBody){env,env,X,Y} : d ? *get_thm(d) : (ThmBody){0};
    if (stack.f==boolean.Pair) {
      return theory_scratch_return(mark,ctx_stack_lift_evaluated(h.x,stack.x,stack.y,
        evaluate_in(h.x,stack.y)));
    }
    /* Remove one binding before evaluating the lifted expression. Pushing
     * it through ctx_normalize would expand an image to opaque iunion and
     * lose the set-context normalization needed under nested quantifiers. */
    Theorem expanded=proof_expand(context.Lift,h.x,h.y);
    Theorem result=proof_congruence(context.Comp,expanded,proof_refl(env));
    result=proof_trans(result,ctx_associative(h.x,context.Tail,env));
    Theorem tail=ctx_normalize(context.Tail,env);
    result=proof_trans(result,proof_congruence(context.Comp,proof_refl(h.x),tail));
    return theory_scratch_return(mark,proof_trans(result,evaluate_in(h.x,get_thm(tail)->f)));
  }
  if (h.f == conditional.RoundBool) {
    Symbol values=term(boolean.Pair,boolean.True,boolean.False);
    Theorem result=proof_congruence(context.Comp,ite_round_definition(h.x),proof_refl(env));
    result=proof_trans(result,ctx_congruence(conditional.Ite,h.x,values,env));
    result=proof_trans(result,proof_congruence(conditional.Ite,
      proof_refl(ctx_comp(h.x,env)),ctx_normalize(values,env)));
    return theory_scratch_return(mark,proof_trans(result,evaluate_rounded_in(h.x,env)));
  }
  if (sets.IsTransitiveSet && h.f==sets.IsTransitiveSet) {
    Theorem expanded=set_definition(h.f,h.x,h.y);
    Theorem result=proof_congruence(context.Comp,expanded,proof_refl(env));
    return theory_scratch_return(mark,proof_trans(result,evaluate_subset(set_bigunion(h.x),h.x,env)));
  }
  if (sets.Upair && h.f==sets.Upair) return theory_scratch_return(mark,evaluate_pair(h.x,h.y,env));
  if (sets.Subset && h.f==sets.Subset) return theory_scratch_return(mark,evaluate_subset(h.x,h.y,env));
  if (sets.Powerset && h.f==sets.Powerset) {
    Theorem result=set_powerset_context(h.x,env),first=evaluate_in(h.x,env);
    return theory_scratch_return(mark,proof_trans(result,proof_congruence(sets.Powerset,first,first)));
  }
  if (sets.Bigunion && h.f==sets.Bigunion) return theory_scratch_return(mark,evaluate_bigunion(h.x,env));
  if ((sets.Singleton && h.f==sets.Singleton) || (sets.Union2 && h.f==sets.Union2)) {
    Theorem expanded=set_definition(h.f,h.x,h.y);
    Theorem result=proof_congruence(context.Comp,expanded,proof_refl(env));
    Theorem next=(sets.Singleton && h.f==sets.Singleton) ? evaluate_pair(h.x,h.x,env) :
      evaluate_bigunion(set_upair(h.x,h.y),env);
    result=proof_trans(result,next);
    Symbol a=get_thm(evaluate_in(h.x,env))->f, b=h.x==h.y ? a : get_thm(evaluate_in(h.y,env))->f;
    return theory_scratch_return(mark,proof_trans(result,proof_symm(set_definition(h.f,a,b))));
  }
  if ((sets.Image && h.f==sets.Image) || (sets.Iunion && h.f==sets.Iunion)) {
    /* Images bind their second argument. Their unrestricted transport law
     * is derived from indexed union; no inverse of env is required. */
    Theorem result = h.f==sets.Iunion ? set_iunion_context(h.x,h.y,env) : set_image_context(h.x,h.y,env);
    Symbol shifted = term(boolean.Pair,context.Bvar0,ctx_lift(env));
    Theorem first = evaluate_in(h.x,env), second = evaluate_in(h.y,shifted);
    return theory_scratch_return(mark,proof_trans(result,proof_congruence(h.f,first,second)));
  }
  if (prover_library_matches(h.f,LIB_SELECT)) {
    Theorem result=set_select_context(h.x,h.y,env);
    Theorem first=evaluate_in(h.x,env);
    return theory_scratch_return(mark,proof_trans(result,
      proof_congruence(h.f,first,proof_refl(quant_rebase(h.y,env)))));
  }
  if (connective(h.f) || h.f == equality_axioms.Eq || (sets.In && h.f==sets.In) || h.f==conditional.Ite || h.f==boolean.Pair || h.f==boolean.P0 || h.f==boolean.P1) {
    Theorem result = ctx_congruence(h.f, h.x, h.y, env);
    Theorem first = evaluate_in(h.x, env), second = h.x == h.y ? first : evaluate_in(h.y, env);
    return theory_scratch_return(mark, proof_trans(result, proof_congruence(h.f, first, second)));
  }
  return theory_scratch_return(mark, ctx_normalize(formula, env));
}

static Theorem rounded_context_derive(Symbol f, Symbol a, Symbol b, Symbol env) {
  ScratchMark mark=theory_scratch_mark();
  if (f==equality_axioms.Eq || (sets.In && f==sets.In))
    return theory_scratch_return(mark,logic_round_result(ctx_congruence(f,a,b,env)));
  Theorem result=ite_rewrite(ctx_congruence(f,a,b,env),
    proof_refl(boolean.True),proof_refl(boolean.False));
  return theory_scratch_return(mark,proof_trans(result,
    ite_round_boolean(f,ctx_comp(a,env),ctx_comp(b,env))));
}
/* round(f(a,b) ** env) = f(round(a ** env),round(b ** env)) for
 * connectives; Eq/In have rounded outputs and leave their operands unrounded. */
static Theorem rounded_context(Symbol f, Symbol a, Symbol b, Symbol env) {
  ProofRecipe recipe={.name="schema rounded context",.arity=3,.equation=true,
    .derive_for=rounded_context_derive,.parameter=f};
  return proof_recipe_apply(&recipe,a,b,env);
}

/* Evaluate Boolean connectives already under roundBool. The children prove
 * their rounded evaluations, so the expanded result needs no second traversal
 * to establish that it is a proposition. Equality/membership operands use
 * ordinary evaluation: they are objects and need not be rounded. */
static Theorem evaluate_rounded_in_uncached(Symbol formula, Symbol env) {
  ScratchMark mark=theory_scratch_mark();
  if (formula==boolean.True || formula==boolean.False)
    return theory_scratch_return(mark,logic_round_result(evaluate_in(formula,env)));
  ThmBody h={0};
  if (connective(formula) || formula==equality_axioms.Eq || (sets.In && formula==sets.In))
    h=(ThmBody){formula,formula,X,theory_node(formula).unary ? X : Y};
  else if (theory_node(formula).definition)
    h=*get_thm(theory_node(formula).definition);
  if (connective(h.f) || h.f==equality_axioms.Eq || (sets.In && h.f==sets.In)) {
    Theorem result=rounded_context(h.f,h.x,h.y,env);
    Theorem (*evaluate)(Symbol,Symbol)=connective(h.f) ? evaluate_rounded_in : evaluate_in;
    Theorem a=evaluate(h.x,env), b=h.x==h.y ? a : evaluate(h.y,env);
    result=proof_trans(result,proof_congruence(h.f,a,b));
    return theory_scratch_return(mark,result);
  }
  Theorem evaluated=evaluate_in(formula,env);
  Theorem result=logic_proposition_available(get_thm(evaluated)->f) ? logic_round_result(evaluated) :
    ite_rewrite(evaluated,proof_refl(boolean.True),proof_refl(boolean.False));
  return theory_scratch_return(mark,result);
}

static Theorem evaluate_uncached(Symbol witness, Symbol body) {
  ScratchMark mark = theory_scratch_mark();
  Symbol original = body, env = ctx_extend(witness);
  Theorem result;
  Theorem d = theory_node(body).definition;
  bool rebased = false;
  if (d) {
    ThmBody h = *get_thm(d);
    if (h.f == context.Comp) {
      Theorem shifted = theory_node(h.y).definition;
      if (shifted) {
        ThmBody p = *get_thm(shifted);
        Theorem lifted = theory_node(p.y).definition;
        if (p.f == boolean.Pair && p.x == context.Bvar0 && lifted) {
          ThmBody l = *get_thm(lifted);
          if (l.f == context.Lift) {
            original = h.x;
            result = quant_rebase_at(witness, original, l.x);
            env = term(boolean.Pair, witness, l.x);
            rebased = true;
          }
        }
      }
    }
  }
  if (!rebased)
    result = proof_expand(context.Let, witness, body);
  result=ite_rewrite(result,proof_refl(boolean.True),proof_refl(boolean.False));
  return theory_scratch_return(mark,proof_trans(result,evaluate_rounded_in(original,env)));
}

BUDGETED_FOL(fol_compose, (Symbol formula, Symbol environment), (formula,environment),formula,environment) {
  ScratchMark mark=theory_scratch_mark();
  EvaluationMemo memo={0},*previous=evaluation_memo;evaluation_memo=&memo;
  Theorem result=evaluation_end(&memo,previous,evaluate_in(formula,environment));
  return theory_scratch_return(mark,result);
}

static Theorem evaluate_cached(Symbol witness,Symbol body) {
  ProofCacheKey key={PROOF_CACHE_EVALUATE,witness,body,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  result=evaluate_uncached(witness,body);
  proof_cache_put(key,result,started);
  return result;
}

BUDGETED_FOL(fol_evaluate, (Symbol witness, Symbol body), (witness, body),witness,body) {
  EvaluationMemo memo={0},*previous=evaluation_memo;evaluation_memo=&memo;
  return evaluation_end(&memo,previous,evaluate_cached(witness,body));
}
BUDGETED_FOL(fol_evaluate_using,(Symbol witness,Symbol body,size_t count,const Theorem *values),(witness,body,count,values),witness,body) {
  theory_require(!count || values,"evaluation value proofs");
  EvaluationMemo memo={0},*previous=evaluation_memo;evaluation_memo=&memo;
  for(size_t i=0;i<count;++i) {
    ThmBody h=*get_thm(values[i]);
    theory_require(h.x==X && h.y==Y,"exact evaluation value equation");
    if(environment_find(&memo.plain,h.out))continue;
    /* Borrow no caller storage: the local memo owns this checked copy and
     * releases it after evaluation, just like its other intermediate facts. */
    Theorem copy=theory_scratch_reserve(1);
    theory_require(rule_substitute1(values[i],proof_refl(X),proof_refl(Y),proof_refl(h.out),copy),
                   "evaluation value copy");
    environment_save(&memo.plain,h.out,copy);
  }
  return evaluation_end(&memo,previous,evaluate_uncached(witness,body));
}
/* Two bodies at the same counterexample can share evaluated subterms even
 * when their final normal forms differ. Only these evaluations share a scope. */
static void evaluate_both(Symbol witness,Symbol first,Symbol second,Theorem *left,Theorem *right) {
  EvaluationMemo memo={0},*previous=evaluation_memo;evaluation_memo=&memo;
  *left=evaluate_cached(witness,first);
  *right=evaluate_cached(witness,second);
  *left=environment_export(&memo.plain,*left);
  *left=environment_export(&memo.rounded,*left);
  *right=evaluation_end(&memo,previous,*right);
}

BUDGETED_FOL(fol_value, (Symbol witness, Symbol body), (witness,body),witness,body) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=proof_expand(context.Let,witness,body);
  EvaluationMemo memo={0},*previous=evaluation_memo;evaluation_memo=&memo;
  result=proof_trans(result,evaluate_in(body,ctx_extend(witness)));
  result=evaluation_end(&memo,previous,result);
  return theory_scratch_return(mark,result);
}

PROFILE_PROOF(fol_all_eliminate, (Theorem guarded, Symbol witness), (guarded, witness)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(guarded);
  Symbol body = fol_body(h.y, false);
  Theorem result = logic_rewrite(guarded, quant_definition(h.y, false));
  result = bool_implication_transitive(result, quant_all_eliminate(witness, body));
  return theory_scratch_return(mark, logic_rewrite(result, fol_evaluate(witness, body)));
}

PROFILE_PROOF(fol_all_intro, (Symbol quantified, Theorem at_counterexample), (quantified, at_counterexample)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = fol_body(quantified, false), witness = fol_witness(quantified, false);
  Theorem evaluated=fol_evaluate(witness,body);
  if (get_thm(at_counterexample)->y!=get_thm(evaluated)->f)
    at_counterexample=logic_rewrite(at_counterexample,fol_equal(get_thm(at_counterexample)->y,get_thm(evaluated)->f));
  Theorem result = logic_rewrite_reverse(at_counterexample,evaluated);
  result = logic_rewrite_reverse(result,quant_all_counterexample(body));
  return theory_scratch_return(mark, logic_rewrite_reverse(result,quant_definition(quantified, false)));
}

PROFILE_PROOF(fol_exists_eliminate, (Theorem guarded), (guarded)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(guarded);
  Symbol body = fol_body(h.y, true), witness = fol_witness(h.y, true);
  Theorem result = logic_rewrite(guarded, quant_definition(h.y, true));
  result = logic_rewrite(result, quant_exists_witness(body));
  return theory_scratch_return(mark, logic_rewrite(result, fol_evaluate(witness, body)));
}

PROFILE_PROOF(fol_exists_intro, (Symbol quantified, Symbol witness, Theorem at_witness), (quantified, witness, at_witness)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = fol_body(quantified, true);
  Theorem evaluated=fol_evaluate(witness,body);
  if (get_thm(at_witness)->y!=get_thm(evaluated)->f)
    at_witness=logic_rewrite(at_witness,fol_equal(get_thm(at_witness)->y,get_thm(evaluated)->f));
  Theorem result = logic_rewrite_reverse(at_witness,evaluated);
  result = bool_implication_transitive(result, quant_exists_intro(witness, body));
  return theory_scratch_return(mark, logic_rewrite_reverse(result,quant_definition(quantified, true)));
}

static unsigned quant_kind(Symbol formula) {
  Symbol op = formula;
  if (op != quantifiers.All && op != quantifiers.Exists && op != quantifiers.AllImpl &&
      op != quantifiers.ExistsAnd) {
    Theorem d = theory_node(formula).definition;
    if (!d)
      return 0;
    op = get_thm(d)->f;
  }
  return op == quantifiers.All || op == quantifiers.AllImpl        ? 1
         : op == quantifiers.Exists || op == quantifiers.ExistsAnd ? 2
                                                                   : 0;
}

/* Lazy exact comparison. Recognize standard operators before inspecting
 * their definitions; matching applications do not open their operator bodies.
 * Context reduction exposes one head at a time, leaving arguments untouched.
 * A bounded failed attempt returns no theorem, not an assumed equality. */
/* Different formula comparisons often evaluate the same subexpression in
 * the same bound-variable environment. Memoize that substitution's checked
 * head reduction within one comparison attempt, independently of the generic
 * proof cache. Arguments remain lazy: no whole-formula normalization here.
 * Storage grows with distinct visited substitutions, not emitted instructions;
 * entries own scratch results until match_end. */
typedef struct {
  unsigned fuel; const FolMatchOptions *options; bool binders, definition_work;
  /* One matching attempt owns these checked reductions. The head and
   * exposed-environment tables have different endpoints; neither contains
   * arbitrary formula equalities or survives a folding-policy scope. */
  EnvironmentMemo environments,heads,normal_heads;
  bool memo_heads;
} Match;
static Theorem match_end(Match *m,Theorem result) {
  result=environment_export(&m->normal_heads,result);
  result=environment_export(&m->heads,result);
  result=environment_end(&m->environments,result);
  result=environment_end(&m->heads,result);
  return environment_end(&m->normal_heads,result);
}
static bool match_guarded(Symbol s, const Match *m) {
  for (size_t i=0;i<m->options->boundary_count;++i)
    if (s==m->options->boundaries[i]) return true;
  return false;
}
static bool match_boundary(Symbol s, const Match *m) {
  const Symbol ops[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,boolean.Pair,
    boolean.P0,boolean.P1,boolean.True,boolean.False,context.Id,context.Comp,
    context.Let,context.Lift,context.Bvar0,context.Tail,conditional.Ite,
    conditional.RoundBool,equality_axioms.Eq,quantifiers.Choice,quantifiers.All,
    quantifiers.Exists,quantifiers.AllImpl,quantifiers.ExistsAnd,sets.In,
    sets.Upair,sets.Iunion,sets.Powerset,sets.Subset,sets.Singleton,sets.Bigunion,
    sets.Image,sets.Union2,sets.IsTransitiveSet};
  /* An explicit local unfold also overrides registration as a named library
   * constructor. Caller-supplied boundaries and kernel primitives still win. */
  FolFold *scope=fold_lookup(s,1);
  if (s<=Y || folded(s) || match_guarded(s,m) ||
      (prover_library_constructor(s) && !(scope && scope->unfold))) return true;
  for (size_t i=0;i<sizeof(ops)/sizeof(*ops);++i) if (s==ops[i]) return true;
  return false;
}
static bool match_application(Symbol s, ThmBody *h, const Match *m) {
  if (s<=Y || (theory_node(s).constant && match_boundary(s,m))) return false;
  if (match_boundary(s,m)) {
    *h=(ThmBody){s,s,X,theory_node(s).unary ? X : Y};
    return true;
  }
  Theorem d=theory_node(s).definition;
  if (!d) return false;
  *h=*get_thm(d);
  return true;
}
/* Proof construction may register a projection simplification while a
 * reduction is in flight. Reattach the stored application equation when
 * its now-canonical call is the source (or already the result) of the step. */
static Theorem match_retain_source(Symbol source,Theorem result) {
  if(!result || get_thm(result)->out==source)return result;
  Theorem def=theory_node(source).definition;
  if(def) {
    Theorem alias=proof_equation(def);
    if(get_thm(alias)->f==get_thm(result)->f)return alias;
    if(get_thm(alias)->f==get_thm(result)->out)return proof_trans(alias,result);
  }
  theory_diagnose_terms("head reduction source",source,get_thm(result)->out);
  theory_require(false,"head reduction source");return 0;
}
static Theorem match_head(Symbol s, Match *m);
/* Expose just the environment head needed by a blocked projection/lift.
 * Reducing one innermost projection at a time and lifting it through every
 * surrounding composition makes a length-n stack cost quadratically many
 * congruences. Finish its head reduction here and lift the combined equality
 * once. Stop at an actual pair; its fields remain opaque. */
static Theorem match_environment_head(Symbol s,Match *m) {
  Theorem old=environment_find(&m->normal_heads,s);
  if(old)return old;
  Symbol value=s;Theorem result=0;
  while(m->fuel) {
    ThmBody h;
    if(match_application(value,&h,m) && h.f==boolean.Pair)break;
    Theorem step=match_head(value,m);
    if(!step || get_thm(step)->f==value)break;
    result=result?proof_trans(result,step):step;
    value=get_thm(step)->f;
  }
  environment_save(&m->normal_heads,s,result);
  return result;
}
static Theorem match_context_step(Symbol body, Symbol env, Match *m) {
  if (env==context.Id) return ctx_right_identity(body);
  if (body==context.Id) return ctx_left_identity(env);
  if (body==boolean.True) return ctx_true(env);
  if (body==boolean.False) return ctx_false(env);
  ThmBody h, stack;
  bool pair=match_application(env,&stack,m) && stack.f==boolean.Pair;
  if (pair && (body==context.Bvar0 || body==context.Tail))
    return ctx_stack_projection(stack.x,stack.y,body==context.Tail);
  unsigned binders;
  if(available_context(body,&binders)) {
    m->definition_work=true;
    return definition_context(body,X,theory_node(body).unary?X:Y,env,binders);
  }
  if (!match_application(body,&h,m)) return 0;
  if(body!=h.f && (term(h.f,h.x,h.y)!=body ||
      (h.x==X && (h.y==Y || (h.y==X && theory_node(h.f).unary))))) {
    Theorem definition=theory_node(body).definition;
    if(definition) return proof_congruence(context.Comp,proof_equation(definition),proof_refl(env));
  }
  if (available_context(h.f,&binders)) {
    m->definition_work=true;
    return definition_context(h.f,h.x,h.y,env,binders);
  }
  if (h.f==context.Lift && pair && stack.x==context.Bvar0) {
    ThmBody tail;
    if (match_application(stack.y,&tail,m) && tail.f==context.Lift)
      return quant_rebase_lift(h.x,tail.x);
  }
  if (pair && h.f==context.Lift) return ctx_stack_lift(h.x,stack.x,stack.y);
  if (h.f==context.Comp) return ctx_associative(h.x,h.y,env);
  if (h.f==quantifiers.All || h.f==quantifiers.Exists)
    return h.f==quantifiers.All ? quant_all_context(h.x,env) : quant_exists_context(h.x,env);
  if (h.f==quantifiers.Choice) return quant_choice_context(h.x,env);
  if (sets.Iunion && h.f==sets.Iunion) return set_iunion_context(h.x,h.y,env);
  if (sets.Image && h.f==sets.Image) return set_image_context(h.x,h.y,env);
  if (prover_library_matches(h.f,LIB_SELECT)) return set_select_context(h.x,h.y,env);
  if (sets.Upair && h.f==sets.Upair) return set_upair_context(h.x,h.y,env);
  if (sets.Subset && h.f==sets.Subset) return set_subset_context(h.x,h.y,env);
  if (sets.Powerset && h.f==sets.Powerset) return set_powerset_context(h.x,env);
  if (sets.Bigunion && h.f==sets.Bigunion) return set_bigunion_context(h.x,env);
  if (!match_guarded(h.f,m) && ctx_is_pointwise(h.f)) return ctx_congruence(h.f,h.x,h.y,env);
  Theorem inner=match_head(body,m);
  if (inner) return proof_congruence(context.Comp,inner,proof_refl(env));
  return 0;
}
static Theorem match_context(Symbol body,Symbol env,Match *m) {
  Symbol source=ctx_comp(body,env);
  Theorem result=environment_find(&m->environments,source);
  if(result)return result;
  result=match_retain_source(source,match_context_step(body,env,m));
  environment_save(&m->environments,source,result);
  return result;
}
static Theorem match_head_uncached(Symbol s, Match *m);
static Theorem match_head(Symbol s,Match *m) {
  if(!m->memo_heads)return match_retain_source(s,match_head_uncached(s,m));
  Theorem result=environment_find(&m->heads,s);
  if(result)return result;
  result=match_retain_source(s,match_head_uncached(s,m));
  environment_save(&m->heads,s,result);
  return result;
}
static Theorem match_head_uncached(Symbol s, Match *m) {
  if (!m->fuel) return 0;
  --m->fuel;
  ThmBody h;
  if (!match_application(s,&h,m) || match_guarded(h.f,m)) return 0;
  /* Imported definitions can retain calls now simplified by the application
   * builder (unary aliases or projections of a newly defined pair). Bridge
   * to the canonical call before unfolding: the reduction must start at s. */
  if (s!=h.f) {
    Theorem d=theory_node(s).definition;
    if (d && term(h.f,h.x,h.y)!=s) return proof_equation(d);
  }
  /* A blocked object projection needs only the operand's pair head, just
   * like a blocked context projection. Never normalize the pair's fields. */
  if ((h.f==boolean.P0 || h.f==boolean.P1) && h.x==h.y) {
    Theorem operand=match_environment_head(h.x,m);
    if(operand) {
      Theorem step=proof_diagonal_congruence(h.f,operand);
      /* Preparing the operand equality can itself canonicalize this call. */
      if(get_thm(step)->out!=s) {
        Theorem def=theory_node(s).definition;
        theory_require(def!=0,"projection application definition");
        step=proof_trans(proof_equation(def),step);
      }
      return step;
    }
  }
  if (h.f==conditional.Ite && h.y==term(boolean.Pair,boolean.True,boolean.False)) {
    ThmBody inner;
    if (match_application(h.x,&inner,m) && inner.f==conditional.Ite && inner.y==h.y)
      return ite_round_idempotent(inner.x);
    /* Evaluation can retain round(P) while a theorem uses P directly.
     * Remove the rounding only through a proved Boolean-valuedness law;
     * an arbitrary opaque term must remain rounded. */
    if (!m->options->boundary_count && logic_proposition_available(h.x))
      return proof_symm(logic_proposition(h.x));
  }
  if (h.f==context.Comp) {
    Theorem result=match_context(h.x,h.y,m);
    /* A step that returns s itself is no progress. A unary operation applied to the formal X is the operation's own
     * node, so unfolding it can be the identity (ctxLift(X) is ctxComp(X,ctxTail)); the environment must then be
     * normalized instead (an unreduced let leaves it as an opaque node, not a pair). */
    if (result && get_thm(result)->f!=s) return result;
    /* Do not eagerly normalize environments of operations which already
     * have a transport law. Only blocked projections/lifts need this head. */
    result=m->memo_heads?match_environment_head(h.y,m):match_head(h.y,m);
    if (result) return proof_congruence(context.Comp,proof_refl(h.x),result);
    return 0;
  }
  if (h.f==quantifiers.AllImpl || h.f==quantifiers.ExistsAnd)
    return quant_definition(s,h.f==quantifiers.ExistsAnd);
  if (h.f==context.Let || h.f==context.Lift || prover_library_matches(h.f,LIB_KEEP) ||
      (sets.Subset && h.f==sets.Subset) || (sets.Bigunion && h.f==sets.Bigunion) || (sets.Singleton && h.f==sets.Singleton) ||
      (sets.Union2 && h.f==sets.Union2) || (sets.IsTransitiveSet && h.f==sets.IsTransitiveSet) ||
      (!match_boundary(h.f,m) && theory_node(h.f).definition)) {
    if (h.f!=context.Let && h.f!=context.Lift && !prover_library_matches(h.f,LIB_KEEP))
      m->definition_work=true;
    return proof_expand_once(h.f,h.x,h.y);
  }
  return 0;
}
static Theorem match_uncached(Symbol a,Symbol b,Match *m);
static Theorem match_lazy(Symbol a,Symbol b,Match *m) {
  if (a==b) return proof_refl(a);
  if (!m->fuel) return 0;
  /* Boundaries describe this search, so do not import cached unfoldings
   * across an explicitly requested boundary. */
  if (m->options->boundary_count) return match_uncached(a,b,m);
  ProofCacheKey key={PROOF_CACHE_EQUAL,a,b,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  result=match_uncached(a,b,m);
  theory_require(!result || (get_thm(result)->out==a && get_thm(result)->f==b),"exact match endpoints");
  if (result) proof_cache_put(key,result,started);
  return result;
}
static Theorem match_callback(Symbol a,Symbol b,void *data) {
  return match_lazy(a,b,data);
}
typedef struct { ThmBody first,second;Match *match; } SetBodyMatch;
static Theorem match_image_membership(Symbol z,void *data) {
  SetBodyMatch *p=data;
  bool indexed=p->first.f==sets.Iunion;
  Theorem left=indexed?set_iunion_membership(z,p->first.x,p->first.y):set_image_membership(z,p->first.x,p->first.y);
  Theorem right=indexed?set_iunion_membership(z,p->second.x,p->second.y):set_image_membership(z,p->second.x,p->second.y);
  Theorem same=match_lazy(get_thm(left)->f,get_thm(right)->f,p->match);
  return same?proof_trans(proof_trans(left,same),proof_symm(right)):0;
}
static Theorem match_select_membership(Symbol z,void *data) {
  SetBodyMatch *p=data;
  Theorem left=set_select_membership(z,p->first.x,p->first.y);
  Theorem right=set_select_membership(z,p->second.x,p->second.y);
  Theorem lv=fol_evaluate(z,p->first.y),rv=fol_evaluate(z,p->second.y);
  left=proof_trans(left,proof_congruence(boolean.And,proof_refl(set_in(z,p->first.x)),lv));
  right=proof_trans(right,proof_congruence(boolean.And,proof_refl(set_in(z,p->second.x)),rv));
  Theorem same=match_lazy(get_thm(left)->f,get_thm(right)->f,p->match);
  return same?proof_trans(proof_trans(left,same),proof_symm(right)):0;
}
static Theorem match_uncached(Symbol a, Symbol b, Match *m) {
  ScratchMark mark=theory_scratch_mark();
  if (a==b) return proof_refl(a);
  if (!m->fuel) return 0;
  --m->fuel;
  ThmBody x={0},y={0};
  bool ax=match_application(a,&x,m), by=match_application(b,&y,m);
  if (ax && by && x.f==y.f && (x.f!=context.Comp || x.x==y.x)) {
    /* With two changed operands, inspect the second first. In quantified
     * implication comparisons it is usually the body, and can reject a
     * mismatch before we derive an equality of the membership guards. */
    bool right_first=x.x!=x.y && y.x!=y.y && x.x!=y.x && x.y!=y.y;
    Theorem second=right_first ? match_lazy(x.y,y.y,m) : 0;
    Theorem first=right_first && !second ? 0 : match_lazy(x.x,y.x,m);
    if (first) {
      if (!right_first) second=x.x==x.y && y.x==y.y ? first : match_lazy(x.y,y.y,m);
      if (second) {
        Theorem result=proof_congruence(x.f,first,second);
        /* Imported aliases can have the same body but distinct IDs. */
        if (get_thm(result)->out!=a)
          result=proof_trans(proof_equation(theory_node(a).definition),result);
        if (get_thm(result)->f!=b)
          result=proof_trans(result,proof_equation_symm(theory_node(b).definition));
        return theory_scratch_return(mark,result);
      }
    }
    theory_scratch_reset(mark);
    /* Bodies can differ off genuine pair contexts. Compare their evaluated
     * values and apply proved binder extensionality; never assume pair eta. */
    if (m->binders && x.f==quantifiers.Choice && m->fuel) {
      Symbol body=eq_value(x.x,y.x),all=quant_all(body),w=fol_witness(all,false);
      Theorem left=fol_value(w,x.x),right=fol_value(w,y.x);
      Theorem same=match_lazy(get_thm(left)->f,get_thm(right)->f,m);
      if (same) {
        Theorem truth=proof_equation(eq_introduce(same));
        truth=proof_trans(truth,proof_symm(proof_congruence(equality_axioms.Eq,left,right)));
        truth=proof_trans(truth,proof_symm(quant_evaluate_object_equality(w,x.x,y.x)));
        truth=proof_trans(truth,proof_symm(quant_all_counterexample(body)));
        Theorem result=bool_apply_implication(quant_choice_equal_body(x.x,y.x),truth);
        return theory_scratch_return(mark,eq_eliminate(proof_as_application(result,equality_axioms.Eq,a,b)));
      }
      theory_scratch_reset(mark);
    }
  }
  /* Image bodies, like quantifier bodies, are observed only after a
   * binding. Compare their membership existentials instead of requiring
   * equality on environments which are not pairs. */
  if(ax && by && x.f==y.f && ((sets.Image && x.f==sets.Image) ||
      (sets.Iunion && x.f==sets.Iunion)) && m->binders && m->fuel) {
    SetBodyMatch image={x,y,m};
    Theorem result=set_equal_membership(a,b,match_image_membership,&image);
    if(result)return theory_scratch_return(mark,result);
    theory_scratch_reset(mark);
  }
  /* Selection predicates are compared at an element, where rebasing and
   * context lifts reduce. No equality on non-pair contexts is required. */
  if(ax && by && x.f==y.f && prover_library_matches(x.f,LIB_SELECT) && m->binders && m->fuel) {
    SetBodyMatch selection={x,y,m};
    Theorem result=set_equal_membership(a,b,match_select_membership,&selection);
    if(result)return theory_scratch_return(mark,result);
    theory_scratch_reset(mark);
  }
  /* A defined binder may use its body only on extended pair contexts.
   * Equality there need not be equality on arbitrary environments. Expose
   * the definition when plain argument congruence cannot establish it. */
  if(ax && by && x.f==y.f && folded(x.f) && folded_binders(x.f) && m->binders && m->fuel) {
    Theorem left=expand_folded(x.f,x.x,x.y),right=expand_folded(y.f,y.x,y.y);
    Theorem same=match_lazy(get_thm(left)->f,get_thm(right)->f,m);
    if(same) return theory_scratch_return(mark,proof_trans(proof_trans(left,same),proof_symm(right)));
    theory_scratch_reset(mark);
  }
  unsigned kind=quant_kind(a);
  if (m->binders && m->fuel && kind && kind==quant_kind(b)) {
    Theorem same=fol_equal_quantified(a,b,match_callback,m);
    if (same) return theory_scratch_return(mark,same);
    theory_scratch_reset(mark);
  }
  /* Reduce an explicit substitution before opening the matching named
   * operator on the other side. Do not search both unfolding orders. */
  bool right_first=by && y.f==context.Comp && (!ax || (x.f!=context.Comp && x.f!=context.Let));
  Theorem left=right_first ? 0 : match_head(a,m);
  if (left && get_thm(left)->f!=a) {
    Theorem rest=match_lazy(get_thm(left)->f,b,m);
    if (rest) return theory_scratch_return(mark,proof_trans(left,rest));
    theory_scratch_reset(mark);
    return 0;
  }
  theory_scratch_reset(mark);
  Theorem right=match_head(b,m);
  if (right && get_thm(right)->f!=b) {
    Theorem rest=match_lazy(a,get_thm(right)->f,m);
    if (rest) return theory_scratch_return(mark,proof_trans(rest,proof_symm(right)));
  }
  theory_scratch_reset(mark);
  return 0;
}
BUDGETED_FOL(fol_match, (Symbol first, Symbol second), (first,second),first,second) {
  static const FolMatchOptions options={.work_limit=2048};
  return fol_match_with(first,second,&options);
}

Theorem fol_match_with(Symbol first, Symbol second, const FolMatchOptions *options) {
  theory_require(options && (!options->boundary_count || options->boundaries),"lazy matching options");
  Match m={.fuel=options->work_limit,.options=options,.binders=options->binders,.memo_heads=true};
  return match_end(&m,match_lazy(first,second,&m));
}

static unsigned equal_budget = 32768;
static Theorem planned_equal(Symbol,Symbol,unsigned);
Theorem fol_equal_quantified(Symbol first,Symbol second,FolCompare compare,void *data) {
  ScratchMark mark=theory_scratch_mark();
  unsigned kind=quant_kind(first);
  theory_require(compare && kind && kind==quant_kind(second),"matching quantifier kinds");
  bool exists=kind==2;
  Symbol a=fol_body(first,exists),b=fol_body(second,exists);
  if (a==b) return theory_scratch_return(mark,
    proof_trans(quant_definition(first,exists),proof_symm(quant_definition(second,exists))));
  /* Use the caller's matching allowance here too. A separate small cutoff
   * discarded direct body congruence on large binder DAGs and restarted
   * extensional comparison at every nested quantifier. Head reductions are
   * shared within this plan, and the explicit budget still bounds its work. */
  Theorem bodies=planned_equal(a,b,equal_budget);
  if(bodies) {
    Theorem result=proof_diagonal_congruence(exists?quantifiers.Exists:quantifiers.All,bodies);
    return theory_scratch_return(mark,proof_trans(quant_definition(first,exists),
      proof_trans(result,proof_symm(quant_definition(second,exists)))));
  }
  Symbol p=ite_round(a),q=ite_round(b),body=eq_value(p,q),all=quant_all(body);
  Symbol w=fol_witness(all,false);
  Theorem l,r;evaluate_both(w,a,b,&l,&r);
  Theorem same=compare(get_thm(l)->f,get_thm(r)->f,data);
  if (!same) { theory_scratch_reset(mark); return 0; }
  Theorem truth=proof_equation(eq_introduce(same));
  /* Construct the counterexample fact from the two evaluations already
   * in hand. Re-evaluating Eq(round(a),round(b)) would traverse the bodies
   * again and then search for a rounding/distribution equality. */
  Theorem values=proof_congruence(equality_axioms.Eq,l,r);
  truth=proof_trans(truth,proof_symm(values));
  truth=proof_trans(truth,proof_symm(quant_evaluate_equality(w,a,b)));
  truth=proof_trans(truth,proof_symm(quant_all_counterexample(body)));
  Theorem law=exists?quant_exists_equal_body(p,q):quant_all_equal_body(p,q);
  Theorem result=bool_apply_implication(law,truth);
  result=eq_eliminate(proof_as_application(result,equality_axioms.Eq,
    exists?quant_exists(p):quant_all(p),exists?quant_exists(q):quant_all(q)));
  Theorem round_a=exists?quant_exists_round(a):quant_all_round(a);
  Theorem round_b=exists?quant_exists_round(b):quant_all_round(b);
  result=proof_trans(proof_symm(round_a),proof_trans(result,round_b));
  result=proof_trans(quant_definition(first,exists),proof_trans(result,proof_symm(quant_definition(second,exists))));
  return theory_scratch_return(mark,result);
}
static Theorem equal_callback(Symbol a,Symbol b,void *unused) {
  (void)unused;return fol_equal(a,b);
}

/* Plan context/congruence alignment before emitting its derivation. A failed
 * comparison must not expand a large body merely to discover that its binder
 * needs extensionality. Nodes here contain syntax, never assumed equations. */
typedef struct EqualPlan {
  Symbol a,b,head;unsigned kind;Theorem proof;
  struct EqualPlan *first,*second,*next;
} EqualPlan;
typedef struct { Symbol key,value,normal;bool used,normalized; } PlannedHead;
typedef struct {
  Match syntax;EqualPlan **table,*nodes;size_t capacity,count;
  PlannedHead *heads;size_t head_capacity,head_count;
  bool cutoff;
} EqualPlanner;
static Symbol planned_head(Symbol s,EqualPlanner *p);
static Symbol planned_environment_head(Symbol s,EqualPlanner *p);
static Symbol planned_context(Symbol body,Symbol env,EqualPlanner *p) {
  Match *m=&p->syntax;
  if(!m->fuel)return 0;
  --m->fuel;
  if(env==context.Id)return body;
  if(body==context.Id)return env;
  if(body==boolean.True || body==boolean.False)return body;
  ThmBody h,stack;
  bool pair=match_application(env,&stack,m) && stack.f==boolean.Pair;
  if(pair && (body==context.Bvar0 || body==context.Tail))return body==context.Bvar0?stack.x:stack.y;
  unsigned mask;
  if(available_context(body,&mask))return term(body,rebase_argument(X,env,mask,false),rebase_argument(theory_node(body).unary?X:Y,env,mask,true));
  if(!match_application(body,&h,m))return 0;
  if(body!=h.f && (term(h.f,h.x,h.y)!=body ||
      (h.x==X && (h.y==Y || (h.y==X && theory_node(h.f).unary)))))
    return ctx_comp(term(h.f,h.x,h.y),env);
  if(available_context(h.f,&mask))return term(h.f,rebase_argument(h.x,env,mask,false),rebase_argument(h.y,env,mask,true));
  if(h.f==context.Lift && pair && stack.x==context.Bvar0) {
    ThmBody tail;if(match_application(stack.y,&tail,m) && tail.f==context.Lift)return ctx_lift(ctx_comp(h.x,tail.x));
  }
  if(pair && h.f==context.Lift)return ctx_comp(h.x,stack.y);
  if(h.f==context.Comp)return ctx_comp(h.x,ctx_comp(h.y,env));
  if(h.f==quantifiers.All || h.f==quantifiers.Exists || h.f==quantifiers.Choice)return unary(h.f,quant_rebase(h.x,env));
  if((sets.Iunion && h.f==sets.Iunion) || (sets.Image && h.f==sets.Image) || prover_library_matches(h.f,LIB_SELECT))
    return term(h.f,ctx_comp(h.x,env),quant_rebase(h.y,env));
  if((sets.Upair && h.f==sets.Upair) || (sets.Subset && h.f==sets.Subset))
    return term(h.f,ctx_comp(h.x,env),ctx_comp(h.y,env));
  if((sets.Bigunion && h.f==sets.Bigunion) || (sets.Powerset && h.f==sets.Powerset))return unary(h.f,ctx_comp(h.x,env));
  if(ctx_is_pointwise(h.f))return term(h.f,ctx_comp(h.x,env),ctx_comp(h.y,env));
  Symbol next=planned_head(body,p);return next?ctx_comp(next,env):0;
}
static Symbol planned_head_uncached(Symbol s,EqualPlanner *p) {
  Match *m=&p->syntax;
  if(!m->fuel)return 0;
  --m->fuel;
  ThmBody h;if(!match_application(s,&h,m))return 0;
  if(s!=h.f && h.x==X && (h.y==Y || (h.y==X && theory_node(h.f).unary)))return term(h.f,h.x,h.y);
  if((h.f==boolean.P0 || h.f==boolean.P1) && h.x==h.y) {
    Symbol operand=planned_environment_head(h.x,p);
    if(operand)return term(h.f,operand,operand);
  }
  if(h.f==conditional.Ite && h.y==term(boolean.Pair,boolean.True,boolean.False)) {
    ThmBody inner;
    if(match_application(h.x,&inner,m) && inner.f==conditional.Ite && inner.y==h.y)return h.x;
    if(logic_proposition_available(h.x))return h.x;
  }
  if(h.f==context.Comp) {
    Symbol next=planned_context(h.x,h.y,p);if(next)return next;
    next=planned_environment_head(h.y,p);return next?ctx_comp(h.x,next):0;
  }
  if(h.f==quantifiers.AllImpl)return quant_all(term(boolean.Impl,h.x,h.y));
  if(h.f==quantifiers.ExistsAnd)return quant_exists(term(boolean.And,h.x,h.y));
  if(h.f==context.Let || h.f==context.Lift || prover_library_matches(h.f,LIB_KEEP) ||
      (sets.Subset && h.f==sets.Subset) || (sets.Bigunion && h.f==sets.Bigunion) ||
      (sets.Singleton && h.f==sets.Singleton) || (sets.Union2 && h.f==sets.Union2) ||
      (sets.IsTransitiveSet && h.f==sets.IsTransitiveSet) ||
      (!match_boundary(h.f,m) && theory_node(h.f).definition)) {
    ThmBody d=*get_thm(theory_node(h.f).definition);
    return term(d.f,term(d.x,h.x,h.y),term(d.y,h.x,h.y));
  }
  return 0;
}
static size_t planned_head_slot(Symbol s,PlannedHead *entries,size_t capacity) {
  size_t at=fold_hash(s,0)&(capacity-1);
  while(entries[at].used && entries[at].key!=s)at=(at+1)&(capacity-1);
  return at;
}
/* Many distinct equality pairs inspect the same environment suffix. Sharing
 * equality pairs alone does not share those reductions: nested quantifiers
 * could spend millions of visits reducing the same context heads again.
 * This memo contains syntax only, including failed reductions. Its lifetime
 * is one planning phase, during which no proofs change the folding policy. */
static Symbol planned_head(Symbol s,EqualPlanner *p) {
  if(p->head_capacity) {
    PlannedHead *old=p->heads+planned_head_slot(s,p->heads,p->head_capacity);
    if(old->used)return old->value;
  }
  Symbol result=planned_head_uncached(s,p);
  if(!p->head_capacity || p->head_count>=p->head_capacity/2) {
    size_t capacity=p->head_capacity?2*p->head_capacity:64;
    theory_require(capacity>p->head_capacity && capacity<=SIZE_MAX/sizeof(PlannedHead),
                   "planned head memo size");
    PlannedHead *entries=calloc(capacity,sizeof(*entries));
    theory_require(entries!=NULL,"planned head memo allocation");
    for(size_t i=0;i<p->head_capacity;++i)if(p->heads[i].used)
      entries[planned_head_slot(p->heads[i].key,entries,capacity)]=p->heads[i];
    free(p->heads);p->heads=entries;p->head_capacity=capacity;
  }
  /* Recursive reductions can grow the table; locate the slot afterwards. */
  PlannedHead *entry=p->heads+planned_head_slot(s,p->heads,p->head_capacity);
  if(!entry->used)++p->head_count;
  *entry=(PlannedHead){.key=s,.value=result,.used=true};return result;
}
/* Mirror the proof strategy without emitting congruence proofs. Cache the
 * exposed head separately from the single-step reduction; these normal
 * forms belong only to this plan, before proving new transport lemmas. */
static Symbol planned_environment_head(Symbol s,EqualPlanner *p) {
  Symbol value=s;ThmBody h;
  if(p->head_capacity) {
    PlannedHead *entry=p->heads+planned_head_slot(s,p->heads,p->head_capacity);
    if(entry->used && entry->normalized)return entry->normal;
  }
  while(p->syntax.fuel) {
    if(match_application(value,&h,&p->syntax) && h.f==boolean.Pair)break;
    Symbol next=planned_head(value,p);
    if(!next || next==value)break;
    value=next;
  }
  /* planned_head creates the entry unless the environment was a pair. */
  if(value!=s) {
    PlannedHead *entry=p->heads+planned_head_slot(s,p->heads,p->head_capacity);
    entry->normal=value;entry->normalized=true;
    return value;
  }
  return 0;
}
static size_t equal_plan_slot(Symbol a,Symbol b,EqualPlan **table,size_t capacity) {
  size_t i=(fold_hash(a,0)^fold_hash(b,1))&(capacity-1);
  while(table[i] && (table[i]->a!=a || table[i]->b!=b))i=(i+1)&(capacity-1);
  return i;
}
/* Explicit continuations keep long context reductions and shared binder DAGs
 * on the heap. The work budget bounds the search; C stack depth does not
 * choose a more expensive proof strategy. In-progress memo entries still
 * decline cycles, and only completed checked proofs populate node->proof. */
typedef struct {
  Symbol a,b;EqualPlan *node,*first,*second;
  ThmBody x,y;unsigned state;bool ax,by,reverse;
} EqualFrame;
static EqualPlan *equal_plan(Symbol a,Symbol b,EqualPlanner *p) {
  size_t count=1,capacity=64;
  EqualFrame *frames=calloc(capacity,sizeof(*frames));
  theory_require(frames!=NULL,"equality planning stack");
  frames[0]=(EqualFrame){.a=a,.b=b};EqualPlan *last=NULL;
  while(count) {
    EqualFrame *f=frames+count-1;EqualPlan *n=f->node;
    Symbol next_a=0,next_b=0;
    if(f->state==0) {
      if(p->capacity) {
        EqualPlan *old=p->table[equal_plan_slot(f->a,f->b,p->table,p->capacity)];
        if(old){last=old->kind?old:NULL;goto complete;}
      }
      if(!p->syntax.fuel){p->cutoff=true;last=NULL;goto complete;}
      --p->syntax.fuel;
      if(p->count>=p->capacity/2) {
        size_t size=p->capacity?p->capacity*2:64;
        theory_require(size>p->capacity && size<=SIZE_MAX/sizeof(EqualPlan *),"equality plan capacity");
        EqualPlan **table=calloc(size,sizeof(*table));theory_require(table!=NULL,"equality plan allocation");
        for(EqualPlan *old=p->nodes;old;old=old->next)table[equal_plan_slot(old->a,old->b,table,size)]=old;
        free(p->table);p->table=table;p->capacity=size;
      }
      n=f->node=calloc(1,sizeof(*n));theory_require(n!=NULL,"equality plan node");
      n->a=f->a;n->b=f->b;n->next=p->nodes;p->nodes=n;++p->count;
      p->table[equal_plan_slot(f->a,f->b,p->table,p->capacity)]=n;
      if(f->a==f->b){n->kind=1;last=n;goto complete;}
      f->ax=match_application(f->a,&f->x,&p->syntax);
      f->by=match_application(f->b,&f->y,&p->syntax);
      if(f->ax && f->by && f->x.f==f->y.f && (f->x.f!=context.Comp || f->x.x==f->y.x)) {
        f->reverse=f->x.x!=f->x.y && f->y.x!=f->y.y && f->x.x!=f->y.x && f->x.y!=f->y.y;
        if(f->reverse){f->state=1;next_a=f->x.y;next_b=f->y.y;}
        else {f->state=2;next_a=f->x.x;next_b=f->y.x;}
        goto push;
      }
    } else if(f->state==1) {
      if(!last)goto head;
      f->second=last;f->state=2;next_a=f->x.x;next_b=f->y.x;goto push;
    } else if(f->state==2) {
      f->first=last;if(!last)goto head;
      if(f->reverse)goto congruence;
      if(f->x.x==f->x.y && f->y.x==f->y.y){f->second=last;goto congruence;}
      f->state=3;next_a=f->x.y;next_b=f->y.y;goto push;
    } else if(f->state==3) {
      f->second=last;if(last)goto congruence;
    } else {
      n->first=last;if(last)n->kind=f->state==4?3:4;
      last=n->kind?n:NULL;goto complete;
    }
 head:;
    bool reverse=f->by && f->y.f==context.Comp && (!f->ax || (f->x.f!=context.Comp && f->x.f!=context.Let));
    Symbol left=reverse?0:planned_head(f->a,p);
    if(left && left!=f->a){f->state=4;next_a=left;next_b=f->b;goto push;}
    Symbol right=planned_head(f->b,p);
    if(right && right!=f->b){f->state=5;next_a=f->a;next_b=right;goto push;}
    last=NULL;goto complete;
 congruence:
    n->kind=2;n->head=f->x.f;n->first=f->first;n->second=f->second;last=n;goto complete;
 push:
    if(count==capacity) {
      theory_require(capacity<=SIZE_MAX/2/sizeof(*frames),"equality planning stack size");
      capacity*=2;frames=realloc(frames,capacity*sizeof(*frames));
      theory_require(frames!=NULL,"equality planning stack allocation");
    }
    frames[count++]=(EqualFrame){.a=next_a,.b=next_b};continue;
 complete:
    --count;
  }
  free(frames);return last;
}
typedef struct { EqualPlan *node;Theorem first,head;unsigned state; } EqualProofFrame;
static Theorem prove_equal_plan(EqualPlan *root) {
  /* Share reductions across equality branches, including recursive head
   * exposure. A fresh Match at every plan node repeated the same work. */
  FolMatchOptions options={.work_limit=UINT32_MAX};
  Match m={.fuel=options.work_limit,.options=&options,.memo_heads=true};
  size_t count=1,capacity=64;
  EqualProofFrame *frames=calloc(capacity,sizeof(*frames));
  theory_require(frames!=NULL,"equality proof stack");frames[0].node=root;
  Theorem last=0;
  while(count) {
    EqualProofFrame *f=frames+count-1;EqualPlan *n=f->node,*next=NULL;
    if(!f->state) {
      if(n->proof){last=n->proof;goto complete;}
      if(n->kind==1){last=proof_refl(n->a);goto save;}
      if(n->kind==2){f->state=1;next=n->first;goto push;}
      f->head=match_head(n->kind==3?n->a:n->b,&m);
      /* New transport lemmas can change folding policy after planning. */
      if(!f->head || get_thm(f->head)->f!=(n->kind==3?n->first->a:n->first->b)){last=0;goto complete;}
      f->state=3;next=n->first;goto push;
    }
    if(!last)goto complete;
    if(f->state==1){f->first=last;f->state=2;next=n->second;goto push;}
    if(f->state==2) {
      last=proof_congruence(n->head,f->first,last);
      if(get_thm(last)->out!=n->a)last=proof_trans(proof_equation(theory_node(n->a).definition),last);
      if(get_thm(last)->f!=n->b)last=proof_trans(last,proof_equation_symm(theory_node(n->b).definition));
    } else last=n->kind==3?proof_trans(f->head,last):proof_trans(last,proof_symm(f->head));
 save:
    theory_require(get_thm(last)->out==n->a && get_thm(last)->f==n->b,"planned equality endpoints");n->proof=last;
 complete:
    --count;continue;
 push:
    if(count==capacity) {
      theory_require(capacity<=SIZE_MAX/2/sizeof(*frames),"equality proof stack size");
      capacity*=2;frames=realloc(frames,capacity*sizeof(*frames));
      theory_require(frames!=NULL,"equality proof stack allocation");
    }
    frames[count++]=(EqualProofFrame){.node=next};
  }
  free(frames);return match_end(&m,last);
}
static Theorem planned_equal(Symbol a,Symbol b,unsigned budget) {
  ScratchMark mark=theory_scratch_mark();
  FolMatchOptions options={.work_limit=budget};EqualPlanner p={.syntax={.fuel=budget,.options=&options}};
  EqualPlan *n=equal_plan(a,b,&p);
  free(p.heads); /* Proof construction may change which operators are folded. */
  Theorem result=n?prove_equal_plan(n):0;
  bool changed=n && !result;
  while(p.nodes){EqualPlan *next=p.nodes->next;free(p.nodes);p.nodes=next;}
  free(p.table);
  if(result)return theory_scratch_return(mark,result);
  theory_scratch_reset(mark);
  return changed || p.cutoff || !p.syntax.fuel?fol_match_with(a,b,&options):0;
}

void fol_equal_set_budget(unsigned visits) {
  theory_require(visits != 0, "positive equality matching budget required");
  equal_budget = visits;
}
static Theorem equal_uncached(Symbol first, Symbol second) {
  ScratchMark mark = theory_scratch_mark();
  if (first == second)
    return theory_scratch_return(mark, proof_refl(first));
  Theorem matched=planned_equal(first,second,equal_budget);
  if (matched) return theory_scratch_return(mark,matched);
  unsigned kind = quant_kind(first);
  /* Compare at one shared witness before unfolding arbitrary environments.
   * Normalizing whole bodies here duplicated work at each nesting level. */
  if (kind && quant_kind(second)==kind)
    return theory_scratch_return(mark,fol_equal_quantified(first,second,equal_callback,NULL));
  Theorem left = theory_node(first).definition, right = theory_node(second).definition;
  if (left && right) {
    ThmBody a = *get_thm(left), b = *get_thm(right);
    if (a.f==b.f && connective(a.f)) {
      Theorem x=fol_equal(a.x,b.x),y=a.x==a.y && b.x==b.y ? x : fol_equal(a.y,b.y);
      return theory_scratch_return(mark,proof_congruence(a.f,x,y));
    }
  }
  const FolMatchOptions expected={.work_limit=equal_budget};
  Match m={.fuel=expected.work_limit,.options=&expected,.binders=true};
  matched=match_end(&m,match_lazy(first,second,&m));
  if (matched) return theory_scratch_return(mark,matched);
  theory_diagnose_terms("fol_equal (structural view; matching already failed)",first,second);
  fputs("  active folds (newest first, at most 16):",stderr);
  unsigned shown=0;
  for(FolFold *scope=folds;scope && shown<16;scope=scope->previous,++shown)
    fprintf(stderr," s%llu/binders=%u",(unsigned long long)scope->operation,scope->binders);
  fputc('\n',stderr);
  theory_require(false,!m.fuel ? "first-order matching budget exhausted" : "binder comparison has different atoms or connectives");
  return 0;
}

BUDGETED_FOL(fol_equal, (Symbol first, Symbol second), (first, second),first,second) {
  /* Recursive inclusive totals count a kernel step at every comparison
   * depth. This additional outer scope measures the actual union of work. */
  static unsigned depth;
  if (first==second) return proof_refl(first);
  ProofCacheKey key={PROOF_CACHE_EQUAL,first,second,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  if (!depth++) proof_profile_enter("fol_equal outer comparisons");
  result=equal_uncached(first,second);
  if (!--depth) proof_profile_leave();
  proof_cache_put(key,result,started);
  return result;
}

static Theorem align_guarded(Theorem guarded,Symbol target,bool guard) {
  proof_guarded_view(guarded);
  ThmBody h=*get_thm(guarded);
  Symbol source=guard?h.x:h.y;
  if(source==target)return guarded;
  ScratchMark mark=theory_scratch_mark();
  Theorem conversion=fol_equal(source,target);
  Theorem result=guard?logic_change_guard(guarded,conversion):logic_rewrite(guarded,conversion);
  return theory_scratch_return(mark,result);
}
Theorem fol_align_conclusion(Theorem guarded,Symbol conclusion) {
  return align_guarded(guarded,conclusion,false);
}
Theorem fol_align_guard(Theorem guarded,Symbol guard) {
  return align_guarded(guarded,guard,true);
}
Theorem fol_align_conclusion_bounded(Theorem guarded,Symbol target,const FolMatchOptions *options) {
  static const FolMatchOptions defaults={.work_limit=256,.binders=true};
  proof_guarded_view(guarded);
  Symbol source=get_thm(guarded)->y;
  if(source==target)return guarded;
  ScratchMark mark=theory_scratch_mark();
  if(!options)options=&defaults;
  Theorem conversion=fol_match_with(source,target,options);
  if(!conversion){
    theory_diagnose_terms("bounded conclusion alignment",source,target);
    fprintf(stderr,"  matching visit limit: %u; explicit boundaries: %zu; no fol_equal fallback\n",
      options->work_limit,options->boundary_count);
    theory_require(false,"bounded alignment needs an explicit conversion or matching premise");
  }
  return theory_scratch_return(mark,logic_rewrite(guarded,conversion));
}
Theorem fol_as_application_bounded(Theorem equation,Symbol f,Symbol x,Symbol y,
                                   const FolMatchOptions *options) {
  static const FolMatchOptions defaults={.work_limit=256,.binders=true};
  proof_equation_view(equation);
  ScratchMark mark=theory_scratch_mark();
  Symbol source=get_thm(equation)->f,target=term(f,x,y);
  if(source!=target) {
    Theorem conversion=fol_match_with(source,target,options?options:&defaults);
    if(!conversion) {
      theory_diagnose_terms("bounded application endpoint",source,target);
      theory_require(false,"application endpoint needs an explicit conversion");
    }
    equation=proof_trans(equation,conversion);
  }
  return theory_scratch_return(mark,proof_as_application(equation,f,x,y));
}
static void bounded_guards(Theorem law,Theorem premise) {
  proof_guarded_view(law);proof_guarded_view(premise);
  Symbol expected=get_thm(law)->x,actual=get_thm(premise)->x;
  if(expected!=actual)theory_diagnose_terms("bounded application guard",expected,actual);
  theory_require(expected==actual,"bounded application does not weaken or align guards");
}
Theorem fol_apply_bounded(Theorem law,Theorem premise,const FolMatchOptions *options) {
  bounded_guards(law,premise);
  ThmBody implication=app(get_thm(law)->y,boolean.Impl);
  ScratchMark mark=theory_scratch_mark();
  Theorem aligned=fol_align_conclusion_bounded(premise,implication.x,options);
  return theory_scratch_return(mark,logic_apply(law,aligned));
}
Theorem fol_eq_rewrite_bounded(Theorem premise,Theorem equality,const FolMatchOptions *options) {
  bounded_guards(equality,premise);
  ThmBody equation=app(get_thm(equality)->y,equality_axioms.Eq);
  ScratchMark mark=theory_scratch_mark();
  Theorem aligned=fol_align_conclusion_bounded(premise,equation.x,options);
  return theory_scratch_return(mark,logic_eq_rewrite(aligned,equality));
}
static Theorem aligned_rewrite(Theorem guarded,Theorem equation,bool reverse) {
  proof_equation_view(equation);
  ThmBody e=*get_thm(equation);
  ScratchMark mark=theory_scratch_mark();
  Theorem aligned=fol_align_conclusion(guarded,reverse?e.f:e.out);
  Theorem result=reverse?logic_rewrite_reverse(aligned,equation):logic_rewrite(aligned,equation);
  return theory_scratch_return(mark,result);
}
Theorem fol_rewrite(Theorem guarded,Theorem equation) {
  return aligned_rewrite(guarded,equation,false);
}
Theorem fol_rewrite_reverse(Theorem guarded,Theorem equation) {
  return aligned_rewrite(guarded,equation,true);
}

Theorem fol_all_conjunction(Symbol first, Symbol second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=fol_body(first,false), b=fol_body(second,false);
  Theorem result=quant_all_and(a,b);
  return theory_scratch_return(mark,proof_trans(result,proof_congruence(boolean.And,
    proof_symm(quant_definition(first,false)),proof_symm(quant_definition(second,false)))));
}

/* Combine before elimination so evaluation shares the bound environment. */
PROFILE_PROOF(fol_all_eliminate_both, (Theorem conjunction, Symbol value), (conjunction,value)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(conjunction);
  theory_require(h.out==boolean.True && h.f==boolean.Impl,"guarded universal conjunction");
  Theorem definition=theory_node(h.y).definition;
  theory_require(definition!=0,"universal conjunction definition");
  ThmBody parts=*get_thm(definition);
  theory_require(parts.f==boolean.And,"universal conjunction shape");
  Theorem split=fol_all_conjunction(parts.x,parts.y);
  return theory_scratch_return(mark,fol_all_eliminate(logic_rewrite_reverse(conjunction,split),value));
}

Theorem fol_predicate_congruence(Theorem equality, Symbol predicate) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody guarded=*get_thm(equality);
  theory_require(guarded.out==boolean.True && guarded.f==boolean.Impl,"guarded predicate equality");
  ThmBody eq=app(guarded.y,equality_axioms.Eq);
  Theorem result=bool_implication_transitive(equality,eq_let_substitution(eq.x,eq.y,predicate));
  result=logic_eq_congruence(conditional.RoundBool,result,result);
  Theorem first=proof_trans(ite_round_definition(ctx_let(eq.x,predicate)),fol_evaluate(eq.x,predicate));
  Theorem second=proof_trans(ite_round_definition(ctx_let(eq.y,predicate)),fol_evaluate(eq.y,predicate));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,first,second));
  return theory_scratch_return(mark,result);
}
Theorem fol_object_congruence(Theorem equality, Symbol body) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody guarded=*get_thm(equality);
  theory_require(guarded.out==boolean.True && guarded.f==boolean.Impl,"guarded object equality");
  ThmBody eq=app(guarded.y,equality_axioms.Eq);
  Theorem result=bool_implication_transitive(equality,eq_let_substitution(eq.x,eq.y,body));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,fol_value(eq.x,body),fol_value(eq.y,body)));
  return theory_scratch_return(mark,result);
}

static Theorem folded_ite_argument(Symbol op,Symbol c,Symbol branches,Symbol fixed,bool second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=unary(boolean.P0,branches),b=unary(boolean.P1,branches);
  if (ctx_is_pointwise(op)) {
    Theorem diagonal=proof_symm(ite_diagonal(c,fixed)),selected=proof_refl(ite(c,a,b));
    Theorem t=proof_congruence(op,second?diagonal:selected,second?selected:diagonal);
    t=proof_trans(t,ite_congruence(op,c,second?fixed:a,second?fixed:b,second?a:fixed,second?b:fixed));
    return theory_scratch_return(mark,t);
  }
  unsigned mask=0;fol_fold_signature(op,&mask);
  theory_require(!(mask&(second?10:5)),"ite propagation changes a value argument, not a binder");
  /* Preserve the other argument's binder. Lifting a predicate as an ordinary
   * value would discard its bound head when the enclosing let is evaluated. */
  FolFold scope;fold_begin(&scope,op,mask);
  scope.function_data=mask==2&&!second;
  Symbol free=scope.function_data?ctx_comp(fixed,ctx_keep(context.Tail)):
    mask?rebase_argument(fixed,context.Tail,mask,!second):ctx_lift(fixed);
  Symbol body=term(op,second?free:context.Bvar0,second?context.Bvar0:free);
  Theorem t=proof_symm(fol_value(ite(c,a,b),body));
  t=proof_trans(t,ctx_let_ite(c,a,b,body));
  t=proof_trans(t,ite_rewrite(proof_refl(c),fol_value(a,body),fol_value(b,body)));
  /* General binder/model views need not use function-data normal forms.
   * Close their rebasing at the public equation's original arguments. */
  Symbol lhs=term(op,second?fixed:ite(c,a,b),second?ite(c,a,b):fixed);
  Symbol rhs=ite(c,term(op,second?fixed:a,second?a:fixed),term(op,second?fixed:b,second?b:fixed));
  if(lhs!=get_thm(t)->out)t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  if(rhs!=get_thm(t)->f)t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
  fol_fold_end(&scope);return theory_scratch_return(mark,t);
}
static Theorem folded_ite_first(Symbol op,Symbol c,Symbol branches,Symbol fixed) { return folded_ite_argument(op,c,branches,fixed,false); }
static Theorem folded_ite_second(Symbol op,Symbol c,Symbol branches,Symbol fixed) { return folded_ite_argument(op,c,branches,fixed,true); }
Theorem fol_ite_argument(Symbol op,Symbol c,Symbol a,Symbol b,Symbol fixed,bool second) {
  ProofRecipe recipe={.name=second?"folded ite second argument.v1":"folded ite first argument.v1",.arity=3,.equation=true,.parameter=op,.derive_for=second?folded_ite_second:folded_ite_first};
  return proof_recipe_apply(&recipe,c,term(boolean.Pair,a,b),fixed);
}
