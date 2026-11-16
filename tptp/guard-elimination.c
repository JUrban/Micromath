#include "prover/logic/boolean-prover.h"
#include "guard-elimination.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/export.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/core/cache.h"
#include "prover/core/library.h"
#include "prover/logic/fol.h"
#include "prover/logic/binder.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/meet.h"
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

typedef struct { Symbol original,projected,typing; size_t arity; bool predicate; } Declaration;
typedef enum { VARIABLE, APPLICATION, CONNECTIVE, EQUALITY, TUPLE, UNIVERSAL, EXISTENTIAL, TRUTH } Kind;
typedef struct Node {
  Kind kind; Symbol op; struct Node *a,*b; size_t declaration,arity;
  unsigned index; char *path;
  struct Node *hash_next;uint64_t hash;
  Symbol source,target; Theorem equality,type,kernel; /* parameterized by free-variable stack X, model Y */
  Theorem arguments,types; /* Projected argument agreement and tuple typing. */
  bool equivalence_needed;
  unsigned char quantified; /* 0 unknown, 1 quantifier-free, 2 contains one. */
  struct Node **captures;size_t capture_count;bool captures_ready;
  Symbol closure[2];Theorem expansion[2],folded_equality;
  FolFold closure_folds[2];struct Node *previous_closure;
} Node;
typedef struct QuantSchema { size_t arity;bool exists;Symbol source,target;Theorem forward,guarded,kernel;struct QuantSchema *next; } QuantSchema;
typedef struct { Symbol value,tail,data; } ModelDepth;
/* Storage only: each table has one semantic purpose and owns its theorems.
 * The caller determines the key and proves each fact before inserting it. */
typedef struct { Symbol first,second;Theorem proof; } PreparedFact;
typedef struct { PreparedFact *entries;size_t count,capacity; } PreparedFacts;
typedef struct {
  TheoremMetadata *metadata; DefinitionState *definitions;
  Declaration *decl; size_t count;
  Symbol inU,toU,source_guard,conjecture,C,D0,D1,P,W;
  Theorem gate,not_goal,nonempty,witness,range,fixed;
  FolFold *folds; size_t fold_count;
  Theorem *round; size_t round_count;
  Node **nodes; size_t node_count;
  Node **formula_cache,**object_cache;size_t parse_limit;
  Node **shared;size_t shared_capacity,shared_count;
  QuantSchema *quant_schemas;
  Node *closures;
  unsigned char *closure_operators;size_t closure_capacity;
  ModelDepth *models;size_t model_count,model_capacity;
  unsigned char *universal_demand;size_t universal_capacity;
  PreparedFacts tuple_domains;     /* (selector, witness) -> guarded domain fact */
  PreparedFacts tuple_conversions; /* (variable tuple, environment) -> equation */
  const TptpPreprocessOptions *options;
  TptpPreprocessStats *stats;
} Elimination;
static Elimination *active;
/* Nullary source predicates can coincide with roundBool of a projection.
 * Keep these primitive templates transparent: treating one as an opaque
 * constructor makes generic equality recipes depend on the source signature. */
static bool primitive_source_alias(Symbol op) {
  Theorem d=theory_node(op).definition;
  if(d) {
    ThmBody h=*get_thm(d);
    if(h.f==conditional.RoundBool && h.x==h.y) {
      Symbol selector=h.x;
      for(;;) {
        if(selector<=Y || selector==boolean.P0 || selector==boolean.P1)return true;
        Theorem t=theory_node(selector).definition;if(!t)break;
        ThmBody p=*get_thm(t);
        if((p.f!=boolean.P0 && p.f!=boolean.P1) || p.x!=p.y)break;
        selector=p.x;
      }
    }
  }
  return false;
}
static void source_constructor(Symbol op) {
  if(!primitive_source_alias(op))proof_recipes_add_constructor(op);
}
static Symbol id(Elimination *e,const char *key) {
  Symbol s; theory_require(theorem_metadata_symbol_id(e->metadata,key,&s),key);return s;
}
static void keep_fact(Elimination *e,const char *key,Theorem t) {
  theory_keep(t);theory_require(theorem_metadata_add_theorem_id(e->metadata,key,t),key);
}
/* Instantiate op's definition at new outer arguments. Unlike looking up the
 * definition, this recursively substitutes through its argument expressions.
 * The returned scratch equation is op(a,b) = instantiated body. */
static Theorem instantiate_definition(Symbol op,Symbol a,Symbol b) {
  Theorem definition=theory_node(op).definition;ThmBody h=*get_thm(definition);
  Theorem x=proof_template_substitute(h.x,a,b),y=h.x==h.y?x:proof_template_substitute(h.y,a,b);
  Theorem out=proof_app(h.f,get_thm(x)->out,get_thm(y)->out),t=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,x,y,out,t),"folded definition instance");
  return proof_equation_symm(t);
}
static Theorem match(Symbol a,Symbol b) {
  return fol_equal(a,b);
}
static Theorem change(Theorem t,Symbol wanted) {
  return logic_rewrite(t,match(get_thm(t)->y,wanted));
}
static Theorem round_via(Theorem equality,Theorem proposition) {
  Theorem t=proof_trans(equality,proposition);
  return proof_trans(t,ite_rewrite(proof_symm(equality),proof_refl(boolean.True),proof_refl(boolean.False)));
}
static Theorem rounded(Symbol s) {
  Elimination *e=active;
  if(s<e->round_count && e->round[s]) return e->round[s];
  ScratchMark mark=theory_scratch_mark();Theorem t;
  if(logic_proposition_available(s)) t=logic_proposition(s);
  else {
    Theorem definition=theory_node(s).definition;
    theory_require(definition!=0,"TPTP formula roundedness");
    ThmBody h=*get_thm(definition);
    Symbol rhs=term(h.f,h.x,h.y);
    if(rhs!=s) t=round_via(proof_equation(definition),rounded(rhs));
    else if(h.f==context.Let) {
      Theorem evaluated=fol_value(h.x,h.y);
      t=round_via(evaluated,rounded(get_thm(evaluated)->f));
    } else if(h.f==conditional.RoundBool) {
      Theorem d=ite_round_definition(h.x);
      t=round_via(d,proof_symm(ite_round_idempotent(h.x)));
    } else if(h.f==boolean.Not || h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl ||
              prover_library_matches(h.f,LIB_IFF) || prover_library_matches(h.f,LIB_XOR)) {
      Theorem a=rounded(h.x),b=h.x==h.y?a:rounded(h.y);
      t=proof_trans(proof_congruence(h.f,a,b),proof_symm(ite_round_boolean(h.f,h.x,h.y)));
    } else {
      /* Instantiate f=I(f,T,F) keeping the named f application folded. */
      Theorem law=proof_as_application(rounded(h.f),conditional.Ite,h.f,term(boolean.Pair,boolean.True,boolean.False));
      Theorem app=proof_app(h.f,h.x,h.y),branches=proof_substitute(term(boolean.Pair,boolean.True,boolean.False),h.x,h.y);
      t=theory_scratch_reserve(1);
      theory_require(rule_substitute1(law,app,branches,app,t),"named predicate roundedness");
      t=proof_equation(t);
    }
  }
  if(s>=e->round_count) {
    size_t old=e->round_count,n=old?old:256;while(n<=s)n*=2;
    e->round=realloc(e->round,n*sizeof(*e->round));theory_require(e->round!=NULL,"rounding cache");
    memset(e->round+old,0,(n-old)*sizeof(*e->round));e->round_count=n;
  }
  t=theory_retain(t);e->round[s]=t;theory_scratch_reset(mark);return t;
}
static Theorem weaken(Theorem t,Symbol c) { return get_thm(t)->x==c?t:logic_weaken(c,t); }
/* C -> g entails C -> eq(I(g,a,b),a). The ite proof does not inspect a/b. */
static Theorem selected(Theorem condition,Symbol a,Symbol b) {
  ThmBody h=*get_thm(condition);Symbol g=h.y;
  Theorem t=proof_trans(ite_same_then(g,a,b,a),ite_diagonal(g,a));
  ConditionalEquation eq={.condition=h.x,.left=ite(g,a,b),.right=a,.proof=t,
    .selection=true,.gate=g,.support=condition};
  return conditional_predicate_with_round(eq,rounded(g));
}
static Theorem exact(Symbol c,Theorem t) {return logic_from_truth(c,proof_equation(eq_introduce(t)));}
static Theorem endpoints(Theorem eq,Theorem left,Theorem right) {
  return logic_rewrite(eq,proof_congruence(equality_axioms.Eq,left,right));
}
/* Source functions have the shape let(argument,body(data)), optionally
 * rounded. This first-argument congruence never asks the function body to
 * be pointwise, and is prepared only once per source symbol. */
static Theorem source_congruence_derive(Symbol op,Symbol a,Symbol b,Symbol data) {
  Theorem l=instantiate_definition(op,a,data),r=instantiate_definition(op,b,data);
  Symbol left=get_thm(l)->f,right=get_thm(r)->f;
  ThmBody h=*get_thm(theory_node(left).definition);
  bool round=h.f==conditional.RoundBool;
  Symbol application=round?h.x:left;
  ThmBody call=*get_thm(theory_node(application).definition);
  theory_require(call.f==context.Let && call.x==a,"source application is let");
  Theorem t=eq_let_substitution(a,b,call.y);
  if(round) t=logic_eq_congruence(conditional.RoundBool,t,t);
  Symbol expected=eq_value(left,right);
  t=change(t,expected);
  return endpoints(t,proof_symm(l),proof_symm(r));
}
static Theorem source_congruence(Symbol op,Theorem equality,Symbol data) {
  ThmBody h=*get_thm(equality),eq=*get_thm(theory_node(h.y).definition);
  theory_require(eq.f==equality_axioms.Eq,"source congruence premise");
  ProofRecipe recipe={.name="TPTP source argument congruence.v1",.arity=3,.parameter=op,.derive_for=source_congruence_derive};
  Theorem law=proof_recipe_apply(&recipe,eq.x,eq.y,data);
  return bool_implication_transitive(equality,law);
}
static Symbol member(Symbol a) {return term(active->inU,a,active->D1);}
static Symbol project(Symbol a) {return term(active->toU,a,Y);}
static Theorem projection_definition(Symbol a) {
  if(a==X) return proof_equation(theory_node(active->toU).definition);
  return instantiate_definition(active->toU,a,Y);
}
static Theorem projection_value(Symbol a) {
  Theorem t=fol_value(a,active->P);return proof_trans(t,match(get_thm(t)->f,member(a)));
}
static Theorem instance(Theorem law,Symbol value);
static Theorem fixed_point(Theorem typed) {
  Elimination *e=active;ThmBody h=*get_thm(typed),u=*get_thm(theory_node(h.y).definition);
  theory_require(u.f==e->inU && u.y==e->D1,"typed object in fixed model");
  Symbol a=u.x,ua=ctx_let(a,e->P),inner=ite(ua,a,e->W);
  if(e->fixed)return logic_apply(weaken(instance(e->fixed,a),h.x),typed);
  Theorem gate=weaken(e->gate,h.x),condition=logic_rewrite_reverse(typed,projection_value(a));
  Theorem first=selected(gate,inner,boolean.True),second=selected(condition,a,e->W);
  Theorem result=logic_eq_transitive(first,second);
  return endpoints(result,proof_symm(projection_definition(a)),proof_refl(a));
}
static Theorem projection_range(Symbol a) {
  Elimination *e=active;Symbol u=member(a),notu=unary(boolean.Not,u);
  Symbol c=e->C,yes=term(boolean.And,c,u),no=term(boolean.And,c,notu);
  Theorem fixed=fixed_point(logic_extract(yes,u));
  Theorem yes_eq=source_congruence(e->inU,fixed,e->D1);
  Theorem yes_result=logic_eq_rewrite(logic_extract(yes,u),logic_eq_symmetry(yes_eq));
  Symbol ua=ctx_let(a,e->P),inner=ite(ua,a,e->W);
  Theorem ng=logic_rewrite_reverse(logic_extract(no,notu),proof_diagonal_congruence(boolean.Not,projection_value(a)));
  Theorem branch=selected(ng,e->W,a);
  branch=endpoints(branch,ite_swap(ua,e->W,a),proof_refl(e->W));
  Theorem outer=selected(weaken(e->gate,no),inner,boolean.True);
  Theorem fallback=logic_eq_transitive(outer,branch);
  fallback=endpoints(fallback,proof_symm(projection_definition(a)),proof_refl(e->W));
  Theorem no_eq=source_congruence(e->inU,fallback,e->D1);
  Theorem no_result=logic_eq_rewrite(weaken(e->witness,no),logic_eq_symmetry(no_eq));
  Theorem split=logic_from_truth(c,proof_symm(bool_or_complement(u)));
  return logic_or_cases(split,yes_result,no_result);
}
static Theorem premise(Symbol source) {
  Elimination *e=active;char key[96];snprintf(key,sizeof(key),"tptp.proof.premise/%" PRIu64,source);
  Theorem fact;theory_require(theorem_metadata_theorem_id(e->metadata,key,&fact),key);
  Theorem c=proof_app(e->source_guard,e->D0,e->D1),p=proof_app(source,e->D0,e->D1),t=theory_scratch_reserve(1);
  theory_require(rule_substitute1(fact,c,p,c,t),"model premise instantiation");
  Theorem result=bool_implies_intro(get_thm(c)->out,get_thm(p)->out,proof_symm(proof_equation(t)));
  return e->options->extra_assumptions?logic_weaken(e->C,result):logic_change_guard(result,proof_equation(theory_node(e->C).definition));
}
static void model_facts(Elimination *e) {
  if(e->conjecture) {
    Theorem fact;theory_require(theorem_metadata_theorem_id(e->metadata,"tptp.proof.negated_conjecture",&fact),"negated conjecture");
    Symbol oldgate=get_thm(fact)->y;
    Theorem c=proof_app(e->source_guard,e->D0,e->D1),g=proof_app(oldgate,e->D0,e->D1),t=theory_scratch_reserve(1);
    theory_require(rule_substitute1(fact,c,g,c,t),"packed conjecture guard");
    t=bool_implies_intro(get_thm(c)->out,get_thm(g)->out,proof_symm(proof_equation(t)));
    t=logic_rewrite(t,proof_expand_once(oldgate,e->D0,e->D1));
    e->not_goal=theory_retain(e->options->extra_assumptions?logic_weaken(e->C,t):logic_change_guard(t,proof_equation(theory_node(e->C).definition)));
  }
  e->gate=theory_retain(e->options->replay_only?logic_from_truth(e->C,proof_refl(boolean.True)):logic_assume(e->C));
  Symbol domain=id(e,"tptp.domain_nonempty");
  e->nonempty=theory_retain(change(logic_rewrite(premise(domain),instantiate_definition(domain,e->D0,e->D1)),quant_exists(e->P)));
  Theorem t=logic_rewrite(e->nonempty,quant_exists_witness(e->P));
  t=logic_rewrite(t,fol_evaluate(e->W,e->P));
  e->witness=theory_keep(change(t,member(e->W)));
  keep_fact(e,"tptp.proof.domain_witness",e->witness);
  e->fixed=theory_keep(logic_curry(fixed_point(logic_extract(term(boolean.And,e->C,member(X)),member(X)))));
  keep_fact(e,"tptp.proof.toU_fixed",e->fixed);
  e->range=theory_keep(projection_range(X));keep_fact(e,"tptp.proof.toU_range",e->range);
}
static Node *node(Kind kind) {
  Elimination *e=active;Node *n=calloc(1,sizeof(*n));theory_require(n!=NULL,"formula node");n->kind=kind;
  e->nodes=realloc(e->nodes,(e->node_count+1)*sizeof(*e->nodes));theory_require(e->nodes!=NULL,"formula arena");
  e->nodes[e->node_count++]=n;return n;
}
/* Abstract bodies are independent of the source's spelling and context-data
 * plumbing. Share their parameterized proofs across all input statements. */
static Node *share(Node *n) {
  Elimination *e=active;
  if(!e->shared_capacity || e->shared_count>=e->shared_capacity/2) {
    size_t capacity=e->shared_capacity?2*e->shared_capacity:256;
    Node **table=calloc(capacity,sizeof(*table));theory_require(table!=NULL,"abstract formula sharing");
    for(size_t i=0;i<e->shared_capacity;++i)for(Node *p=e->shared[i],*next;p;p=next){
      next=p->hash_next;size_t j=p->hash&(capacity-1);p->hash_next=table[j];table[j]=p;
    }
    free(e->shared);e->shared=table;e->shared_capacity=capacity;
  }
  uint64_t h=UINT64_C(14695981039346656037);
  uint64_t words[]={n->kind,n->op,n->declaration,n->arity,n->index,(uintptr_t)n->a,(uintptr_t)n->b};
  for(size_t i=0;i<sizeof(words)/sizeof(*words);++i)h=(h^words[i])*UINT64_C(1099511628211);
  if(n->path)for(const char *p=n->path;*p;++p)h=(h^(unsigned char)*p)*UINT64_C(1099511628211);
  size_t slot=h&(e->shared_capacity-1);
  for(Node *p=e->shared[slot];p;p=p->hash_next)
    if(p->hash==h && p->kind==n->kind && p->op==n->op && p->declaration==n->declaration &&
       p->arity==n->arity && p->index==n->index && p->a==n->a && p->b==n->b &&
       ((!p->path && !n->path) || (p->path && n->path && !strcmp(p->path,n->path))))return p;
  n->hash=h;n->hash_next=e->shared[slot];e->shared[slot]=n;++e->shared_count;return n;
}
static bool variable(Symbol s,unsigned *index,char *path,size_t *length) {
  if(s==context.Bvar0)return true;
  Theorem d=theory_node(s).definition;if(!d)return false;ThmBody h=*get_thm(d);
  if(h.f==context.Lift){++*index;return variable(h.x,index,path,length);}
  if(h.f==boolean.P0 || h.f==boolean.P1) {
    if(!variable(h.x,index,path,length))return false;
    theory_require(*length<256,"bound tuple projection depth");path[(*length)++]=h.f==boolean.P0?'0':'1';return true;
  }
  return false;
}
static Node *parse(Symbol s,bool formula);
static Node *parse_tuple(Symbol s,size_t count) {
  if(count==1)return parse(s,false);
  ThmBody h=*get_thm(theory_node(s).definition);theory_require(h.f==boolean.Pair,"source argument tuple");
  Node *n=node(TUPLE);size_t left=(count+1)/2;n->a=parse_tuple(h.x,left);n->b=parse_tuple(h.y,count-left);return share(n);
}
static size_t domain_size(Symbol s) {
  ThmBody h=*get_thm(theory_node(s).definition);
  if(h.f==boolean.And)return domain_size(h.x)+domain_size(h.y);
  theory_require(h.f==active->inU,"quantifier domain guard");return 1;
}
static Node *parse_uncached(Symbol s,bool formula) {
  Elimination *e=active;
  if(formula && (s==boolean.True || s==boolean.False)){Node *n=node(TRUTH);n->op=s;return n;}
  ThmBody h={0};if(theory_node(s).definition)h=*get_thm(theory_node(s).definition);
  for(size_t i=0;i<e->count;++i) {
    Declaration d=e->decl[i];
    if(s!=d.original && h.f!=d.original)continue;
    theory_require(d.predicate==formula,"source term/formula namespace");
    Node *n=node(APPLICATION);n->declaration=i;n->arity=d.arity;
    if(d.arity)n->a=parse_tuple(s==d.original?X:h.x,d.arity);
    return n;
  }
  if(!formula) {
    char path[257];size_t length=0;unsigned index=0;
    if(variable(s,&index,path,&length)) {
      Node *n=node(VARIABLE);n->index=index;path[length]=0;n->path=strdup(path);
      theory_require(n->path!=NULL,"variable path");return n;
    }
  }
  if(h.f==X || h.f==Y)return parse(h.f==X?h.x:h.y,formula);
  theory_require(formula && h.f>Y,"recognized source expression");
  if(h.f==quantifiers.AllImpl || h.f==quantifiers.ExistsAnd || h.f==quantifiers.Exists) {
    Node *n=node(h.f==quantifiers.AllImpl?UNIVERSAL:EXISTENTIAL);n->arity=domain_size(h.x);
    n->a=h.f==quantifiers.Exists?node(TRUTH):parse(h.y,true);
    if(h.f==quantifiers.Exists){n->a->op=boolean.True;n->a=share(n->a);}
    return n;
  }
  if(h.f==equality_axioms.Eq) {
    Node *n=node(EQUALITY);n->op=h.f;n->a=parse(h.x,false);n->b=parse(h.y,false);return n;
  }
  theory_require(h.f==boolean.Not || h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl ||
    prover_library_matches(h.f,LIB_IFF) || prover_library_matches(h.f,LIB_XOR),"source Boolean connective");
  Node *n=node(CONNECTIVE);n->op=h.f;n->a=parse(h.x,true);n->b=h.x==h.y?n->a:parse(h.y,true);return n;
}
static Node *parse(Symbol s,bool formula) {
  Elimination *e=active;theory_require(s<e->parse_limit,"original formula symbol");
  Node **cache=formula?e->formula_cache:e->object_cache;
  if(!cache[s])cache[s]=share(parse_uncached(s,formula));
  return cache[s];
}
static Symbol lift(Symbol s,unsigned depth) {while(depth--)s=ctx_lift(s);return s;}
static Symbol model(unsigned depth) {
  if(!depth)return Y;
  Elimination *e=active;
  if(depth>=e->model_capacity) {
    size_t capacity=e->model_capacity?e->model_capacity:16;while(capacity<=depth)capacity*=2;
    e->models=realloc(e->models,capacity*sizeof(*e->models));theory_require(e->models!=NULL,"model depth table");
    e->model_capacity=capacity;
  }
  if(!e->model_count){e->models[0]=(ModelDepth){Y,context.Id,unary(boolean.P0,Y)};e->model_count=1;}
  while(e->model_count<=depth) {
    size_t i=e->model_count++;ModelDepth previous=e->models[i-1];
    Symbol tail=i==1?context.Tail:ctx_comp(context.Tail,previous.tail),data=ctx_lift(previous.data);
    e->models[i]=(ModelDepth){term(boolean.Pair,data,ctx_comp(e->D1,ctx_keep(tail))),tail,data};
  }
  return e->models[depth].value;
}
static Symbol variable_at(Node *n,unsigned local) {
  Symbol value;
  if(n->index<local)value=ctx_bvar(n->index);
  else {
    value=X;for(unsigned i=local;i<n->index;++i)value=unary(boolean.P1,value);
    value=unary(boolean.P0,value);value=lift(value,local);
  }
  for(const char *p=n->path;*p;++p)value=unary(*p=='0'?boolean.P0:boolean.P1,value);
  return value;
}
static Symbol quant_guard(Symbol value,size_t arity,Symbol data) {
  if(arity==1)return term(active->inU,value,unary(boolean.P1,data));
  size_t left=(arity+1)/2;
  Symbol a=quant_guard(unary(boolean.P0,value),left,data),b=quant_guard(unary(boolean.P1,value),arity-left,data);
  return term(boolean.And,a,b);
}
static Symbol compile(Node *n,bool target,unsigned local,bool argument) {
  Elimination *e=active;Symbol data=model(local);
  if(n->kind==VARIABLE) {
    Symbol raw=variable_at(n,local);
    if(target)return argument?raw:term(e->toU,raw,data);
    return n->index<local?raw:term(e->toU,raw,data);
  }
  if(n->kind==TRUTH)return n->op;
  if(n->kind==APPLICATION) {
    Declaration d=e->decl[n->declaration];
    if(!d.arity)return unary(target?d.projected:d.original,target?data:unary(boolean.P0,e->options->extra_assumptions?unary(boolean.P0,data):data));
    return term(target?d.projected:d.original,compile(n->a,target,local,true),target?data:unary(boolean.P1,data));
  }
  if(n->kind==UNIVERSAL || n->kind==EXISTENTIAL) {
    Symbol body=compile(n->a,target,local+1,false);
    if(target)return n->kind==UNIVERSAL?quant_all(body):quant_exists(body);
    Symbol domain=quant_guard(context.Bvar0,n->arity,model(local+1));
    if(n->kind==EXISTENTIAL && body==boolean.True)return quant_exists(domain);
    return n->kind==UNIVERSAL?quant_all_implies(domain,body):quant_exists_and(domain,body);
  }
  Symbol a=compile(n->a,target,local,n->kind==TUPLE?argument:false),b=n->a==n->b?a:compile(n->b,target,local,n->kind==TUPLE?argument:false);
  return term(n->kind==TUPLE?boolean.Pair:n->op,a,b);
}
static Theorem instance(Theorem law,Symbol value) {
  Theorem t=proof_template_instantiate(proof_equation(law),value,Y);
  ThmBody h=*get_thm(theory_node(get_thm(t)->f).definition);
  theory_require(h.f==boolean.Impl,"instantiated guarded lemma");
  return proof_as_application(t,h.f,h.x,h.y);
}
static bool contains_quantifier(Node *n);
/* A quantified subformula is a closure over its distinct free variables and
 * the interpretation bundle. Its source closure receives projected values;
 * its target closure receives the original values. This keeps transporting a
 * child proof proportional to its interface, rather than its entire body.
 * Tuple leaves are captured separately: projecting a whole bound tuple would
 * be incorrect. Captures use balanced packs and a stable (index,path) order. */
static int capture_order(const void *aa,const void *bb) {
  const Node *a=*(Node *const *)aa,*b=*(Node *const *)bb;
  if(a->index!=b->index)return a->index<b->index?-1:1;
  return strcmp(a->path,b->path);
}
static void captures(Node *n) {
  if(n->captures_ready)return;
  n->captures_ready=true;
  if(n->kind==VARIABLE) {
    n->captures=malloc(sizeof(*n->captures));theory_require(n->captures!=NULL,"variable captures");
    n->captures[0]=n;n->capture_count=1;return;
  }
  if(n->a)captures(n->a);
  if(n->b)captures(n->b);
  size_t capacity=(n->a?n->a->capture_count:0)+(n->b?n->b->capture_count:0);
  if(!capacity)return;
  n->captures=malloc(capacity*sizeof(*n->captures));theory_require(n->captures!=NULL,"formula captures");
  Node *children[]={n->a,n->b};
  for(unsigned i=0;i<2;++i)if(children[i])for(size_t j=0;j<children[i]->capture_count;++j) {
    Node *v=children[i]->captures[j];
    if(n->kind==UNIVERSAL || n->kind==EXISTENTIAL) {
      if(!v->index)continue;
      Node *shifted=node(VARIABLE);shifted->index=v->index-1;shifted->path=strdup(v->path);
      theory_require(shifted->path!=NULL,"shifted capture path");v=share(shifted);
    }
    n->captures[n->capture_count++]=v;
  }
  qsort(n->captures,n->capture_count,sizeof(*n->captures),capture_order);
  size_t used=0;
  for(size_t i=0;i<n->capture_count;++i)
    if(!used || capture_order(n->captures+i,n->captures+used-1))n->captures[used++]=n->captures[i];
  n->capture_count=used;
}
static Symbol capture_selector(size_t index,size_t count) {
  Symbol value=X;
  while(count>1) {
    size_t left=(count+1)/2;
    if(index<left){value=unary(boolean.P0,value);count=left;}
    else {value=unary(boolean.P1,value);index-=left;count-=left;}
  }
  return value;
}
static Symbol capture_value(Node *v,Node *owner,bool binding) {
  if(binding && !v->index) {
    Symbol value=context.Bvar0;
    for(const char *p=v->path;*p;++p)value=unary(*p=='0'?boolean.P0:boolean.P1,value);
    return value;
  }
  unsigned index=v->index-(binding?1:0);
  Node key={.index=index,.path=v->path},*needle=&key;
  size_t at=0,hi=owner->capture_count;
  while(at<hi) {
    size_t mid=at+(hi-at)/2;
    if(capture_order(owner->captures+mid,&needle)<0)at=mid+1;else hi=mid;
  }
  theory_require(at<owner->capture_count && !capture_order(owner->captures+at,&needle),"captured variable present");
  Symbol value=capture_selector(at,owner->capture_count);
  return binding?ctx_lift(value):value;
}
static Symbol capture_arguments(Node *n,size_t first,size_t count,bool target,Node *owner,bool binding) {
  if(!count)return boolean.True;
  if(count==1) {
    Node *v=n->captures[first];
    if(owner)return capture_value(v,owner,binding);
    Symbol value=variable_at(v,0);return target?value:project(value);
  }
  size_t left=(count+1)/2;
  return term(boolean.Pair,capture_arguments(n,first,left,target,owner,binding),
    capture_arguments(n,first+left,count-left,target,owner,binding));
}
static void prepare_closure(Node *n);
static Symbol closure_term(Node *n,bool target,bool argument,Node *owner,bool binding) {
  Elimination *e=active;Symbol data=binding?model(1):Y;
  if(contains_quantifier(n)) {
    prepare_closure(n);
    return term(n->closure[target],capture_arguments(n,0,n->capture_count,target,owner,binding),data);
  }
  if(n->kind==VARIABLE) {
    Symbol value=capture_value(n,owner,binding);
    return target && !argument?term(e->toU,value,data):value;
  }
  if(n->kind==TRUTH)return n->op;
  if(n->kind==APPLICATION) {
    Declaration d=e->decl[n->declaration];
    if(!d.arity)return unary(target?d.projected:d.original,target?data:unary(boolean.P0,e->options->extra_assumptions?unary(boolean.P0,data):data));
    return term(target?d.projected:d.original,closure_term(n->a,target,true,owner,binding),target?data:unary(boolean.P1,data));
  }
  Symbol a=closure_term(n->a,target,n->kind==TUPLE?argument:false,owner,binding);
  Symbol b=n->a==n->b?a:closure_term(n->b,target,n->kind==TUPLE?argument:false,owner,binding);
  return term(n->kind==TUPLE?boolean.Pair:n->op,a,b);
}
static void prepare_closure(Node *n) {
  if(n->closure[0])return;
  captures(n);Elimination *e=active;
  Symbol bodies[2];
  for(unsigned target=0;target<2;++target) {
    if(n->kind==UNIVERSAL || n->kind==EXISTENTIAL) {
      Symbol body=closure_term(n->a,target,false,n,true);
      Symbol domain=quant_guard(context.Bvar0,n->arity,model(1));
      bodies[target]=target?(n->kind==UNIVERSAL?quant_all(body):quant_exists(body)):
        n->kind==UNIVERSAL?quant_all_implies(domain,body):body==boolean.True?quant_exists(domain):quant_exists_and(domain,body);
    } else {
      Symbol a=closure_term(n->a,target,false,n,false);
      Symbol b=n->a==n->b?a:closure_term(n->b,target,false,n,false);
      bodies[target]=term(n->op,a,b);
    }
  }
  for(unsigned target=0;target<2;++target) {
    n->closure[target]=definition_fresh(e->definitions,X,bodies[target],bodies[target]);
    if(n->closure[target]>=e->closure_capacity) {
      size_t old=e->closure_capacity,next=old?old:256;while(next<=n->closure[target])next*=2;
      e->closure_operators=realloc(e->closure_operators,next);theory_require(e->closure_operators!=NULL,"closure operator index");
      memset(e->closure_operators+old,0,next-old);e->closure_capacity=next;
    }
    e->closure_operators[n->closure[target]]=1;
    proof_recipes_add_constructor(n->closure[target]);
    fol_fold_model_begin(n->closure_folds+target,n->closure[target],true);
  }
  n->previous_closure=e->closures;e->closures=n;
}
static void compiled_endpoints(Node *n) {
  if(n->source && n->target)return;
  if(!contains_quantifier(n) || (!n->closure[0] &&
      (n->kind==UNIVERSAL || n->kind==EXISTENTIAL) && !contains_quantifier(n->a))) {
    n->source=compile(n,false,0,false);n->target=compile(n,true,0,false);return;
  }
  prepare_closure(n);
  for(unsigned target=0;target<2;++target) {
    Symbol args=capture_arguments(n,0,n->capture_count,target,NULL,false);
    n->expansion[target]=theory_retain(instantiate_definition(n->closure[target],args,Y));
  }
  n->source=get_thm(n->expansion[0])->f;n->target=get_thm(n->expansion[1])->f;
}
static Theorem node_agreement(Node *n) {
  if(!n->closure[0])return n->equality;
  /* A shared leaf quantifier may have been proved on its own before a later
   * enclosing formula requests its closure. Bridge that existing proof once. */
  if(!n->expansion[0])for(unsigned target=0;target<2;++target) {
    Theorem t=instantiate_definition(n->closure[target],capture_arguments(n,0,n->capture_count,target,NULL,false),Y);
    n->expansion[target]=theory_retain(proof_trans(t,match(get_thm(t)->f,target?n->target:n->source)));
  }
  if(!n->folded_equality)n->folded_equality=theory_retain(endpoints(n->equality,
    proof_symm(n->expansion[0]),proof_symm(n->expansion[1])));
  return n->folded_equality;
}
/* Expand these private definitions only at the input/output boundary. Share
 * both the definition DAG and its model arguments during that conversion.
 * Normalize a model before substituting it into a closure, so every child
 * receives the canonical weakening for its depth instead of an accumulated
 * tower of model substitutions. Every normalization is an exact proof. */
typedef struct {Theorem *proofs,*models;size_t capacity,model_capacity;} ClosureExpansion;
static bool closure_operator(Symbol op) {
  return op<active->closure_capacity && active->closure_operators[op];
}
static Theorem closure_model(Symbol value,ClosureExpansion *memo) {
  if(value<memo->model_capacity && memo->models[value])return memo->models[value];
  Symbol canonical=value;
  Theorem definition=theory_node(value).definition;
  if(definition) {
    ThmBody h=*get_thm(definition);
    if(h.f==boolean.Pair) {
      Symbol first=h.x;unsigned depth=0;
      while(theory_node(first).definition) {
        ThmBody part=*get_thm(theory_node(first).definition);
        if(part.f!=context.Lift)break;
        first=part.x;++depth;
      }
      if(depth && first==unary(boolean.P0,Y))canonical=model(depth);
    }
  }
  Theorem result=match(value,canonical);
  if(value>=memo->model_capacity) {
    size_t old=memo->model_capacity,next=old?old:256;while(next<=value)next*=2;
    memo->models=realloc(memo->models,next*sizeof(*memo->models));theory_require(memo->models!=NULL,"closure model normalization");
    memset(memo->models+old,0,(next-old)*sizeof(*memo->models));memo->model_capacity=next;
  }
  memo->models[value]=result;return result;
}
static Theorem expand_closures(Symbol value,ClosureExpansion *memo) {
  if(value<memo->capacity && memo->proofs[value])return memo->proofs[value];
  Theorem result;
  if(closure_operator(value)) {
    result=instantiate_definition(value,X,Y);result=proof_trans(result,expand_closures(get_thm(result)->f,memo));
  } else if(value<=Y || proof_template_constructor(value) || !theory_node(value).definition)result=proof_refl(value);
  else {
    ThmBody h=*get_thm(theory_node(value).definition);
    if(closure_operator(h.f)) {
      Theorem data=closure_model(h.y,memo);
      result=proof_trans(proof_congruence(h.f,proof_refl(h.x),data),instantiate_definition(h.f,h.x,get_thm(data)->f));
      result=proof_trans(result,expand_closures(get_thm(result)->f,memo));
    } else {
      Theorem a=expand_closures(h.x,memo),b=h.x==h.y?a:expand_closures(h.y,memo);
      result=proof_congruence(h.f,a,b);
      if(get_thm(result)->out!=value)result=proof_trans(proof_equation(theory_node(value).definition),result);
    }
  }
  if(value>=memo->capacity) {
    size_t old=memo->capacity,next=old?old:256;while(next<=value)next*=2;
    memo->proofs=realloc(memo->proofs,next*sizeof(*memo->proofs));theory_require(memo->proofs!=NULL,"closure expansion DAG");
    memset(memo->proofs+old,0,(next-old)*sizeof(*memo->proofs));memo->capacity=next;
  }
  memo->proofs[value]=result;return result;
}
static Theorem closure_expansion(Symbol value) {
  ClosureExpansion memo={0};Theorem result=expand_closures(value,&memo);free(memo.proofs);free(memo.models);return result;
}
static Theorem range(Symbol value) {
  return change(instance(active->range,value),member(project(value)));
}
static void prove(Node *n);
static Theorem argument_equality(Node *n) {
  if(n->arguments)return n->arguments;
  Elimination *e=active;ScratchMark mark=theory_scratch_mark();Theorem result;
  /* Tuple arguments need agreement with their projected leaves, not a
   * second, unused equality with the unprojected tuple first. The abstract
   * argument DAG shares this agreement across source applications. */
  if(n->kind==TUPLE)
    result=logic_eq_congruence(boolean.Pair,argument_equality(n->a),argument_equality(n->b));
  else {
    prove(n);
    if(n->kind==VARIABLE)result=n->equality; /* f2 projects the raw argument. */
    else {
      Theorem target_type=logic_eq_rewrite(n->type,source_congruence(e->inU,n->equality,e->D1));
      result=logic_eq_transitive(n->equality,logic_eq_symmetry(fixed_point(target_type)));
    }
  }
  n->arguments=theory_retain(result);theory_scratch_reset(mark);return n->arguments;
}
static Symbol argument_projected(Node *n) {
  if(n->kind==TUPLE)return term(boolean.Pair,argument_projected(n->a),argument_projected(n->b));
  return project(compile(n,true,0,true));
}
static Theorem argument_types(Node *n) {
  if(n->types)return n->types;
  ScratchMark mark=theory_scratch_mark();Theorem result;
  if(n->kind==TUPLE)result=bool_implications_conjoin(argument_types(n->a),argument_types(n->b));
  else {prove(n);result=n->type;}
  n->types=theory_retain(result);theory_scratch_reset(mark);return n->types;
}
static void prove_application(Node *n) {
  Elimination *e=active;Declaration d=e->decl[n->declaration];
  if(!d.arity) {
    if(d.predicate) {
      Theorem def=instantiate_definition(d.projected,Y,Y);
      if(e->options->replay_only) {
        def=proof_trans(def,match(get_thm(def)->f,n->source));
        n->equality=exact(e->C,proof_symm(def));
      } else {
        Theorem t=selected(e->gate,n->source,boolean.True);
        t=endpoints(t,proof_symm(proof_trans(def,match(get_thm(def)->f,ite(e->C,n->source,boolean.True)))),proof_refl(n->source));
        n->equality=logic_eq_symmetry(t);
      }
    } else {
      n->type=change(logic_rewrite(premise(d.typing),instantiate_definition(d.typing,e->D0,e->D1)),member(n->source));
      Theorem t=fixed_point(n->type),def=instantiate_definition(d.projected,Y,Y);
      t=endpoints(t,proof_symm(proof_trans(def,match(get_thm(def)->f,project(n->source)))),proof_refl(n->source));
      n->equality=logic_eq_symmetry(t);
    }
    return;
  }
  if(!d.predicate) {
    Theorem closure=logic_rewrite(premise(d.typing),instantiate_definition(d.typing,e->D0,e->D1));
    Theorem inputs=argument_types(n->a);
    closure=fol_all_eliminate(closure,compile(n->a,false,0,false));
    closure=change(closure,term(boolean.Impl,get_thm(inputs)->y,member(n->source)));
    n->type=logic_apply(closure,inputs);
  }
  Theorem args=argument_equality(n->a);
  Theorem same=source_congruence(d.original,args,e->D1);
  Symbol value=term(d.original,argument_projected(n->a),e->D1);
  same=change(same,eq_value(n->source,value));
  Theorem def=instantiate_definition(d.projected,compile(n->a,true,0,true),Y);
  if(e->options->replay_only) {
    if(!d.predicate) {
      Theorem typed=logic_eq_rewrite(n->type,source_congruence(e->inU,same,e->D1));
      same=logic_eq_transitive(same,logic_eq_symmetry(fixed_point(typed)));
      value=project(value);
    }
    def=proof_trans(def,match(get_thm(def)->f,value));
    n->equality=endpoints(same,proof_refl(n->source),proof_symm(def));
    return;
  }
  Theorem pick=selected(e->gate,value,boolean.True);
  def=proof_trans(def,match(get_thm(def)->f,ite(e->C,value,boolean.True)));
  pick=endpoints(pick,proof_symm(def),proof_refl(value));
  n->equality=logic_eq_transitive(same,logic_eq_symmetry(pick));
}
static void prove_quantifier(Node *n);
static void prove(Node *n) {
  if(n->equality)return;
  ScratchMark mark=theory_scratch_mark();Elimination *e=active;
  compiled_endpoints(n);
  switch(n->kind) {
    case VARIABLE:
      n->equality=exact(e->C,proof_refl(n->source));n->type=range(variable_at(n,0));break;
    case TRUTH:n->equality=exact(e->C,proof_refl(n->source));break;
    case APPLICATION:prove_application(n);break;
    case UNIVERSAL:case EXISTENTIAL:prove_quantifier(n);break;
    default:
      prove(n->a);prove(n->b);
      n->equality=logic_eq_congruence(n->kind==TUPLE?boolean.Pair:n->op,node_agreement(n->a),node_agreement(n->b));break;
  }
  n->equality=theory_retain(change(n->equality,eq_value(n->source,n->target)));
  if(n->type)n->type=theory_retain(n->type);
  theory_scratch_reset(mark);
}

static Symbol tuple_value(Symbol w,size_t arity,bool projected) {
  if(arity==1)return projected?project(w):w;
  size_t left=(arity+1)/2;
  return term(boolean.Pair,tuple_value(unary(boolean.P0,w),left,projected),
              tuple_value(unary(boolean.P1,w),arity-left,projected));
}
static Theorem tuple_range(Symbol w,size_t arity) {
  if(arity==1)return range(w);
  size_t left=(arity+1)/2;
  return bool_implications_conjoin(tuple_range(unary(boolean.P0,w),left),tuple_range(unary(boolean.P1,w),arity-left));
}
static Theorem tuple_fixed(Theorem domain,size_t arity) {
  if(arity==1)return fixed_point(domain);
  size_t left=(arity+1)/2;
  return logic_eq_congruence(boolean.Pair,tuple_fixed(logic_and_left(domain),left),tuple_fixed(logic_and_right(domain),arity-left));
}
static Theorem child_at(Node *n,Symbol w,Symbol guard) {
  return weaken(instance(node_agreement(n),term(boolean.Pair,w,X)),guard);
}
static ThmBody eq_body(Theorem t) {return *get_thm(theory_node(get_thm(t)->y).definition);}
static Theorem rewrite_body(Theorem claim,Theorem equality,Symbol body) {
  Theorem eq=fol_predicate_congruence(equality,body);
  claim=change(claim,eq_body(eq).x);
  return logic_eq_rewrite(claim,eq);
}
/* Turn a guarded equality into an exact equation between Boolean guards.
 * This equation is valid even for an unrounded C. */
static Theorem global_guard(Theorem equality) {
  ThmBody h=*get_thm(equality),eq=eq_body(equality);
  Theorem masked=eq_conditional_mask(equality,X,Y);
  Symbol atoms[]={h.x,eq.x};
  Theorem t=boolean_equation(term(boolean.Impl,h.x,eq.x),
    term(boolean.Impl,h.x,term(boolean.And,h.x,eq.x)),2,atoms);
  t=proof_trans(t,proof_congruence(boolean.Impl,proof_refl(h.x),masked));
  atoms[1]=eq.y;
  return proof_trans(t,boolean_equation(term(boolean.Impl,h.x,term(boolean.And,h.x,eq.y)),
    term(boolean.Impl,h.x,eq.y),2,atoms));
}
static Symbol projected_at(Symbol w,size_t arity,Symbol data) {
  if(arity==1)return term(active->toU,w,data);
  size_t left=(arity+1)/2;
  return term(boolean.Pair,projected_at(unary(boolean.P0,w),left,data),projected_at(unary(boolean.P1,w),arity-left,data));
}
static Symbol head_map(Symbol value) {return term(boolean.Pair,value,context.Tail);}
static QuantSchema *quant_schema(size_t arity,bool exists,bool forward_only) {
  Elimination *e=active;
  QuantSchema *q=e->quant_schemas;
  while(q && (q->arity!=arity || q->exists!=exists))q=q->next;
  if(q && (forward_only?q->forward:q->guarded))return q;
  uint64_t start=record_proof_input_steps(),helpers=e->stats->library+e->stats->symbols;
  if(!q) {
    q=calloc(1,sizeof(*q));theory_require(q!=NULL,"quantifier projection schema");
    q->arity=arity;q->exists=exists;q->next=e->quant_schemas;e->quant_schemas=q;
  }
  Symbol body=arity==1?X:ctx_comp(X,head_map(tuple_value(context.Bvar0,arity,false)));
  Symbol projected=ctx_comp(X,head_map(projected_at(context.Bvar0,arity,model(1))));
  Symbol domain=quant_guard(context.Bvar0,arity,model(1));
  q->source=exists?quant_exists_and(domain,body):quant_all_implies(domain,body);
  q->target=exists?quant_exists(projected):quant_all(projected);
  Theorem directions[2];
  for(unsigned reverse=0;reverse<(forward_only?1u:2u);++reverse) {
    if(!reverse && q->forward){directions[0]=q->forward;continue;}
    Symbol from=reverse?q->target:q->source,to=reverse?q->source:q->target;
    Symbol c=term(boolean.And,e->C,from),w=fol_witness(exists?from:to,exists),pw=tuple_value(w,arity,true);
    Theorem result;
    if(!exists && !reverse) {
      Theorem types=weaken(tuple_range(w,arity),c);
      result=fol_all_eliminate(logic_extract(c,from),pw);
      Symbol wanted=get_thm(fol_evaluate(w,projected))->f;
      result=change(result,term(boolean.Impl,get_thm(types)->y,wanted));
      result=fol_all_intro(to,logic_apply(result,types));
    } else if(!exists) {
      Symbol typed=quant_guard(w,arity,Y),inner=term(boolean.And,c,typed);
      result=fol_all_eliminate(logic_extract(inner,from),w);
      Theorem fixed=tuple_fixed(logic_extract(inner,typed),arity);
      result=rewrite_body(result,fixed,X);
      result=change(result,get_thm(fol_evaluate(w,body))->f);
      result=logic_curry(result);
      result=change(result,get_thm(fol_evaluate(w,fol_body(to,false)))->f);
      result=fol_all_intro(to,result);
    } else if(!reverse) {
      result=fol_exists_eliminate(logic_extract(c,from));
      Theorem types=change(logic_and_left(result),quant_guard(w,arity,Y));
      Theorem claim=logic_and_right(result),fixed=tuple_fixed(types,arity);
      claim=rewrite_body(claim,logic_eq_symmetry(fixed),X);
      result=fol_exists_intro(to,w,claim);
    } else {
      result=fol_exists_eliminate(logic_extract(c,from));
      Theorem types=weaken(tuple_range(w,arity),c);
      result=bool_implications_conjoin(types,result);
      result=fol_exists_intro(to,pw,result);
    }
    directions[reverse]=logic_curry(result);
    if(!reverse)q->forward=theory_retain(directions[0]);
  }
  if(!forward_only)q->guarded=theory_retain(logic_equivalence(directions[0],directions[1]));
  if(!forward_only && !e->options->replay_only) {
    q->kernel=theory_keep(global_guard(q->guarded));
    char key[96];snprintf(key,sizeof(key),"tptp.proof.%s_projection/%zu",exists?"exists":"all",arity);
    keep_fact(e,key,q->kernel);
  }
  e->stats->symbols+=record_proof_input_steps()-start-(e->stats->library+e->stats->symbols-helpers);
  return q;
}
static void prove_quantifier_direct(Node *n) {
  Elimination *e=active;prove(n->a);
  bool exists=n->kind==EXISTENTIAL;
  ThmBody q=*get_thm(theory_node(n->source).definition);
  Symbol body=q.f==quantifiers.Exists?boolean.True:q.y;
  Theorem directions[2];
  for(unsigned reverse=0;reverse<2;++reverse) {
    Symbol from=reverse?n->target:n->source,to=reverse?n->source:n->target;
    Symbol guard=term(boolean.And,e->C,from);
    Symbol w=fol_witness(exists?from:to,exists),pw=tuple_value(w,n->arity,true);
    Theorem result;
    if(!exists && !reverse) {
      Theorem inner=child_at(n->a,w,guard),types=weaken(tuple_range(w,n->arity),guard);
      result=fol_all_eliminate(logic_extract(guard,from),pw);
      result=change(result,term(boolean.Impl,get_thm(types)->y,eq_body(inner).x));
      result=logic_eq_rewrite(logic_apply(result,types),inner);
      result=fol_all_intro(to,result);
    } else if(!exists) {
      Symbol typed=quant_guard(w,n->arity,Y),inner_guard=term(boolean.And,guard,typed);
      Theorem inner=child_at(n->a,w,inner_guard);
      result=fol_all_eliminate(logic_extract(inner_guard,from),w);
      result=logic_eq_rewrite(change(result,eq_body(inner).y),logic_eq_symmetry(inner));
      Theorem fixed=tuple_fixed(logic_extract(inner_guard,typed),n->arity);
      result=rewrite_body(result,fixed,body);
      result=change(result,get_thm(fol_evaluate(w,body))->f);
      result=logic_curry(result);
      result=change(result,get_thm(fol_evaluate(w,fol_body(to,false)))->f);
      result=fol_all_intro(to,result);
    } else if(!reverse) {
      result=fol_exists_eliminate(logic_extract(guard,from));
      Theorem types,claim;
      if(q.f==quantifiers.Exists) {types=result;claim=logic_from_truth(guard,proof_refl(boolean.True));}
      else {types=logic_and_left(result);claim=logic_and_right(result);}
      types=change(types,quant_guard(w,n->arity,Y));
      Theorem fixed=tuple_fixed(types,n->arity);
      claim=rewrite_body(claim,logic_eq_symmetry(fixed),body);
      Theorem inner=child_at(n->a,w,guard);
      claim=logic_eq_rewrite(change(claim,eq_body(inner).x),inner);
      result=fol_exists_intro(to,w,claim);
    } else {
      result=fol_exists_eliminate(logic_extract(guard,from));
      Theorem inner=child_at(n->a,w,guard);
      result=logic_eq_rewrite(change(result,eq_body(inner).y),logic_eq_symmetry(inner));
      Theorem types=weaken(tuple_range(w,n->arity),guard);
      result=q.f==quantifiers.Exists?types:bool_implications_conjoin(types,result);
      result=fol_exists_intro(to,pw,result);
    }
    directions[reverse]=logic_curry(result);
  }
  n->equality=logic_equivalence(directions[0],directions[1]);
}
static bool contains_quantifier(Node *n) {
  if(!n)return false;
  if(!n->quantified)n->quantified=(n->kind==UNIVERSAL || n->kind==EXISTENTIAL ||
    contains_quantifier(n->a) || contains_quantifier(n->b))?2:1;
  return n->quantified==2;
}
/* Lift the already proved child agreement through its enclosing quantifier.
 * The projection schema's intermediate body can have a different context
 * spelling, so bridge it with a checked equality before composing. */
static Theorem quantified_body_agreement(Node *n,Symbol projected) {
  Elimination *e=active;bool exists=n->kind==EXISTENTIAL;
  Symbol projected_body=fol_body(projected,exists),target_body=fol_body(n->target,exists);
  Symbol all_equal=quant_all(eq_value(projected_body,target_body));
  Symbol w=fol_witness(all_equal,false);
  Theorem inner=child_at(n->a,w,e->C);
  inner=change(inner,get_thm(fol_evaluate(w,fol_body(all_equal,false)))->f);
  Theorem together=fol_all_intro(all_equal,inner);
  Theorem law=exists?quant_exists_equal_body(projected_body,target_body):quant_all_equal_body(projected_body,target_body);
  Theorem same=bool_implication_transitive(together,law);
  ThmBody middle=eq_body(same);
  if(projected!=middle.x) {
    Theorem bridge=fol_match(middle.x,projected);
    if(!bridge)return 0;
    same=endpoints(same,bridge,proof_refl(middle.y));
  }
  return same;
}
static void prove_quantifier(Node *n) {
  /* Nested bodies have a compact closure interface. Transport the child
   * agreement through that interface, keeping the subformula folded.
   * The direct path also handles unary exists(domain) for a true body. */
  if(contains_quantifier(n->a) || n->a->kind==TRUTH){prove_quantifier_direct(n);return;}
  prove(n->a);
  bool exists=n->kind==EXISTENTIAL;
  QuantSchema *schema=quant_schema(n->arity,exists,false);
  ThmBody h=*get_thm(theory_node(n->source).definition);
  Symbol body=h.f==quantifiers.Exists?boolean.True:h.y;
  /* Instantiate a predicate-body theorem, not a proof of this particular
   * formula. The source body may inspect only the tuple's projections. */
  Theorem projected=instance(schema->guarded,body);
  ThmBody parts=eq_body(projected);
  projected=endpoints(projected,match(parts.x,n->source),proof_refl(parts.y));
  Theorem same=quantified_body_agreement(n,parts.y);
  if(!same){prove_quantifier_direct(n);return;}
  n->equality=logic_eq_transitive(projected,same);
}

static void signature(Elimination *e) {
  size_t count=e->metadata->symbol_id_count;
  for(size_t i=0;i<count;++i) {
    const char *key=e->metadata->symbol_ids[i].key,*start=NULL;
    bool predicate=false;
    if(!strncmp(key,"tptp.function.",14))start=key+14;
    else if(!strncmp(key,"tptp.predicate.",15)){start=key+15;predicate=true;}
    else if(!strncmp(key,"tptp.object.",12))start=key+12;
    else continue;
    Declaration d={.original=e->metadata->symbol_ids[i].value,.predicate=predicate};
    if(!tptp_preprocess_needed(e->options,d.original))continue;
    d.arity=strtoull(start,NULL,10);
    if(!d.arity)fol_prove_unary(d.original);
    size_t length=strlen(key)+32;char *next=malloc(length);theory_require(next!=NULL,"source symbol key");
    snprintf(next,length,"tptp.projected.%s",key+5);d.projected=id(e,next);
    if(!predicate){snprintf(next,length,"tptp.typing.%s",key+5);d.typing=id(e,next);}
    free(next);
    e->decl=realloc(e->decl,(e->count+1)*sizeof(*e->decl));theory_require(e->decl!=NULL,"source signature");
    e->decl[e->count++]=d;
    source_constructor(d.original);proof_recipes_add_constructor(d.projected);
  }
  e->folds=calloc(2*e->count+4+e->metadata->symbol_id_count,sizeof(*e->folds));theory_require(e->folds!=NULL,"model context laws");
  /* Source model data is only consumed by applying a function body to
   * an actual argument. Enable its separately proved weakening law. */
  fol_fold_function_data_begin(e->folds+e->fold_count++,e->inU);
  fol_fold_function_data_begin(e->folds+e->fold_count++,e->source_guard);
  if(e->conjecture)fol_fold_function_data_begin(e->folds+e->fold_count++,e->conjecture);
  /* Closed source statements occur repeatedly inside the full guard. Give
   * each its own checked context law instead of reopening the guard tree. */
  for(size_t i=0;i<e->metadata->symbol_id_count;++i) {
    const char *key=e->metadata->symbol_ids[i].key;Symbol op=e->metadata->symbol_ids[i].value;
    if(op==e->source_guard || op==e->conjecture || primitive_source_alias(op))continue;
    if(!tptp_preprocess_needed(e->options,op))continue;
    const char *arity=!strncmp(key,"tptp.function.",14)?key+14:
      !strncmp(key,"tptp.predicate.",15)?key+15:!strncmp(key,"tptp.object.",12)?key+12:NULL;
    if(arity) {
      if(strtoull(arity,NULL,10))fol_fold_function_data_begin(e->folds+e->fold_count++,op);
      else fol_fold_begin(e->folds+e->fold_count++,op);
    }
    else if(!strncmp(key,"tptp.formula.",13) || !strncmp(key,"tptp.typing.",12) ||
       !strncmp(key,"tptp.distinct.",14) || !strcmp(key,"tptp.domain_nonempty"))
      fol_fold_function_data_begin(e->folds+e->fold_count++,op);
  }
  fol_fold_model_begin(e->folds+e->fold_count++,e->toU,true);
  for(size_t i=0;i<e->count;++i)
    fol_fold_model_begin(e->folds+e->fold_count++,e->decl[i].projected,e->decl[i].arity!=0);
}
static Symbol name_expression(Elimination *e,Symbol source,Symbol body,const char *key,const char *suffix,unsigned arity) {
  Symbol value=arity==1?get_thm(proof_substitute(body,X,X))->out:body;
  Symbol s=definition_fresh(e->definitions,X,value,value);
  const char *original=theorem_metadata_name(e->metadata,source);theory_require(original!=NULL,"source formula label");
  size_t length=strlen(original)+48;char *label=malloc(length);theory_require(label!=NULL,"formula label");
  snprintf(label,length,"%s%s",original,suffix);
  for(size_t index=1;;++index){
    if(!theorem_metadata_name_exists(e->metadata,label))break;
    snprintf(label,length,"%s%s_%zu",original,suffix,index);
  }
  theory_require(theorem_metadata_add_symbol_id(e->metadata,key,s) && theorem_metadata_add_name(e->metadata,s,label) &&
    theorem_metadata_add_syntax(e->metadata,s,arity,0),"unguarded formula metadata");free(label);return s;
}
/* Clause literals are deliberately recognized structurally. Metadata selects
 * CNF inputs; it does not justify their syntax or any inference. */
static bool positive_literal(Node *n) {
  return n->kind==EQUALITY || (n->kind==APPLICATION && active->decl[n->declaration].predicate) ||
    (n->kind==TRUTH && n->op==boolean.True);
}
static bool clause_shape(Node *n) {
  if(positive_literal(n) || n->kind==TRUTH)return true;
  if(n->kind!=CONNECTIVE)return false;
  if(n->op==boolean.Not)return positive_literal(n->a);
  return n->op==boolean.Or && clause_shape(n->a) && clause_shape(n->b);
}
static Theorem default_value(Symbol value);
static Theorem default_operator_derive(Symbol op,Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Elimination *e=active;bool unary_op=theory_node(op).unary!=0;
  Theorem def=instantiate_definition(op,unary_op?Y:a,Y);
  Symbol body=get_thm(def)->f;ThmBody h=*get_thm(theory_node(body).definition);
  Theorem result;
  if(h.f==e->toU)result=default_value(body); /* Projected object constant. */
  else {
    theory_require(h.f==conditional.Ite,"projected symbol guard");
    ThmBody branches=*get_thm(theory_node(h.y).definition);
    theory_require(branches.f==boolean.Pair && branches.y==boolean.True,"projected symbol fallback");
    if(h.x!=e->C)
      def=proof_trans(def,ite_rewrite(match(h.x,e->C),proof_refl(branches.x),proof_refl(boolean.True)));
    result=selected(logic_assume(unary(boolean.Not,e->C)),boolean.True,branches.x);
    result=endpoints(result,ite_swap(e->C,boolean.True,branches.x),proof_refl(boolean.True));
  }
  return endpoints(result,proof_symm(def),proof_refl(boolean.True));
}
static Theorem default_value(Symbol value) {
  Elimination *e=active;
  if(value==boolean.True)return exact(unary(boolean.Not,e->C),proof_refl(value));
  Symbol op;ThmBody h;
  bool bare=value==e->toU;
  for(size_t i=0;i<e->count;++i)bare|=value==e->decl[i].projected;
  if(bare)h=(ThmBody){value,value,X,theory_node(value).unary?X:Y};
  else {theory_require(theory_node(value).definition!=0,"projected value definition");h=*get_thm(theory_node(value).definition);}
  op=h.f;
  bool allowed=op==e->toU;
  for(size_t i=0;i<e->count;++i)allowed|=op==e->decl[i].projected;
  theory_require(allowed,"projected value at literal root");
  ProofRecipe r={.name="TPTP full-guard default.v1",.arity=1,.parameter=op,.derive_for=default_operator_derive};
  Theorem t=proof_recipe_apply(&r,h.x,Y,Y);
  return change(t,eq_value(value,boolean.True));
}
/* Results of projected object symbols lie in the retraction's image, even
 * outside C (where both sides are True). These equations make ordinary FOL
 * substitutions possible without repeatedly unfolding typing premises. */
static Node *generic_arguments(size_t count,const char *path) {
  if(count==1) {
    Node *n=node(VARIABLE);n->path=strdup(path);
    theory_require(n->path!=NULL,"generic argument path");return share(n);
  }
  size_t length=strlen(path);char *next=malloc(length+2);
  theory_require(next!=NULL,"generic argument path");memcpy(next,path,length);next[length+1]=0;
  Node *n=node(TUPLE);size_t left=(count+1)/2;
  next[length]='0';n->a=generic_arguments(left,next);
  next[length]='1';n->b=generic_arguments(count-left,next);free(next);return share(n);
}
static void output_retractions(Elimination *e) {
  for(size_t i=0;i<e->count;++i) {
    Declaration d=e->decl[i];if(d.predicate)continue;
    ScratchMark mark=theory_scratch_mark();
    Theorem eq;
    if(e->options->replay_only) {
      /* Every interpreted function explicitly projects its output. Its
       * output law is an instance of idempotence, independent of C and of
       * the function's typing premise. */
      Theorem def=instantiate_definition(d.projected,d.arity?X:Y,Y);
      ThmBody body=*get_thm(theory_node(get_thm(def)->f).definition);
      theory_require(body.f==e->toU && body.y==Y,"projected function output");
      Theorem law;theory_require(theorem_metadata_theorem_id(e->metadata,"tptp.proof.toU_idempotent",&law),"projection idempotence");
      law=proof_template_instantiate(law,body.x,Y);
      eq=proof_trans(proof_congruence(e->toU,def,proof_refl(Y)),law);
      eq=proof_trans(eq,proof_symm(def));
    } else {
      Node *n=node(APPLICATION);n->declaration=i;n->arity=d.arity;
      if(d.arity)n->a=generic_arguments(d.arity,"");
      n=share(n);prove(n);
      Theorem typed=logic_eq_rewrite(n->type,source_congruence(e->inU,n->equality,e->D1));
      Theorem yes=fixed_point(typed);
      Theorem no=logic_eq_transitive(default_value(project(n->target)),logic_eq_symmetry(default_value(n->target)));
      Symbol nc=unary(boolean.Not,e->C);
      Theorem split=logic_from_truth(boolean.True,proof_symm(bool_or_complement(e->C)));
      yes=logic_weaken(term(boolean.And,boolean.True,e->C),yes);
      no=logic_weaken(term(boolean.And,boolean.True,nc),no);
      Theorem truth=logic_close(logic_or_cases(split,yes,no));
      eq=eq_eliminate(proof_as_application(truth,equality_axioms.Eq,project(n->target),n->target));
      eq=proof_template_instantiate(eq,term(boolean.Pair,X,X),Y);
      Symbol value=d.arity?term(d.projected,X,Y):unary(d.projected,Y);
      Theorem fold=match(get_thm(eq)->f,value);
      eq=proof_trans(proof_trans(proof_symm(proof_congruence(e->toU,fold,proof_refl(Y))),eq),fold);
    }
    const char *key=NULL;
    for(size_t j=0;j<e->metadata->symbol_id_count;++j) {
      const TheoremIdentifier *entry=e->metadata->symbol_ids+j;
      if(entry->value==d.projected && !strncmp(entry->key,"tptp.projected.",15)){key=entry->key;break;}
    }
    theory_require(key!=NULL,"projected output symbol key");
    size_t length=strlen(key)+32;char *stable=malloc(length);theory_require(stable!=NULL,"output lemma key");
    snprintf(stable,length,"tptp.proof.projected_output/%s",key+15);keep_fact(e,stable,eq);free(stable);
    theory_scratch_reset(mark);
  }
}
static Theorem discharge_positive(Theorem guarded,Node *literal) {
  Elimination *e=active;Symbol value=get_thm(guarded)->y,nc=unary(boolean.Not,e->C);
  Theorem defaults;
  if(literal->kind==EQUALITY) {
    ThmBody h=*get_thm(theory_node(value).definition);
    theory_require(h.f==equality_axioms.Eq,"positive equality literal");
    defaults=logic_eq_congruence(equality_axioms.Eq,default_value(h.x),default_value(h.y));
    defaults=endpoints(defaults,proof_refl(value),proof_symm(proof_equation(eq_reflexive(boolean.True))));
  } else defaults=default_value(value);
  Theorem opposite=logic_eq_rewrite(logic_from_truth(nc,proof_refl(boolean.True)),logic_eq_symmetry(defaults));
  Theorem disjunction=logic_from_truth(boolean.True,proof_symm(bool_or_complement(e->C)));
  Theorem positive=logic_weaken(term(boolean.And,boolean.True,e->C),guarded);
  opposite=logic_weaken(term(boolean.And,boolean.True,nc),opposite);
  return logic_close(logic_or_cases(disjunction,positive,opposite));
}
static void cnf_statement(Elimination *e,Node *n,Symbol original,const char *key,Theorem guarded,TptpPreprocessStats *stats,bool body_ready) {
  size_t length=strlen(key)+48;char *stable=malloc(length);theory_require(stable!=NULL,"CNF theorem key");
  snprintf(stable,length,"tptp.cnf.%s",key+13);Symbol marked;
  if(strncmp(key,"tptp.formula.",13) || !theorem_metadata_symbol_id(e->metadata,stable,&marked)) {free(stable);return;}
  theory_require(marked==original,"CNF source metadata");
  unsigned previous_tag=proof_export_profile_scope(3);
  uint64_t start=record_proof_input_steps(),helpers=stats->library+stats->symbols;
  Node *clause=n->kind==UNIVERSAL?n->a:n;
  theory_require(clause_shape(clause),"CNF input has one universal block and a clause body");
  if(!body_ready)guarded=change(guarded,n->target);
  Symbol body=n->target;
  if(n->kind==UNIVERSAL) {
    if(!body_ready)guarded=fol_all_eliminate(guarded,X);
    /* The child template uses a stack of binder blocks; this CNF has one.
     * Its tuple is X, so the clause's model data remains independently in Y. */
    body=get_thm(proof_template_substitute(clause->target,term(boolean.Pair,X,X),Y))->out;
    guarded=change(guarded,body);
  }
  snprintf(stable,length,"tptp.clause.%s",key+13);
  Symbol named=name_expression(e,original,body,stable,"_clause",2);
  Theorem def=proof_equation(theory_node(named).definition);
  Theorem fact=logic_rewrite_reverse(guarded,def);
  snprintf(stable,length,"tptp.proof.clause/%s",key+13);keep_fact(e,stable,fact);
  snprintf(stable,length,"tptp.clause_variables.%s",key+13);
  theory_require(theorem_metadata_add_property(e->metadata,stable,n->kind==UNIVERSAL?n->arity:0),"CNF variable count");
  ++stats->clauses;
  if(!e->options->replay_only && positive_literal(clause)) {
    Theorem truth=discharge_positive(guarded,clause);
    truth=proof_trans(truth,proof_symm(def));
    snprintf(stable,length,"tptp.proof.unit/%s",key+13);keep_fact(e,stable,truth);++stats->units;
    if(clause->kind==EQUALITY) {
      ThmBody h=*get_thm(theory_node(body).definition);
      Theorem eq=eq_eliminate(proof_as_application(proof_trans(truth,def),equality_axioms.Eq,h.x,h.y));
      snprintf(stable,length,"tptp.proof.unit_equality/%s",key+13);keep_fact(e,stable,eq);
    }
  }
  stats->cnf+=record_proof_input_steps()-start-(stats->library+stats->symbols-helpers);free(stable);
  proof_export_profile_scope(previous_tag);
}

static bool clause_input_only(Elimination *e,Symbol original,const char *key) {
  const TptpPreprocessOptions *s=e->options;
  if(!s->replay_only || !s->clause_only || original>=s->needed_count ||
     !s->clause_only[original] || strncmp(key,"tptp.formula.",13))return false;
  size_t length=strlen(key)+1;char *cnf=malloc(length);
  theory_require(cnf!=NULL,"CNF demand key");snprintf(cnf,length,"tptp.cnf.%s",key+13);
  Symbol source;bool found=theorem_metadata_symbol_id(e->metadata,cnf,&source);free(cnf);
  theory_require(!found || source==original,"CNF demand source");return found;
}
static size_t prepared_fact_hash(Symbol first,Symbol second) {
  uint64_t h=first*UINT64_C(0x9e3779b97f4a7c15)^second;
  h^=h>>30;h*=UINT64_C(0xbf58476d1ce4e5b9);h^=h>>27;
  return (size_t)h;
}
/* Entries can move on lookup. No caller may keep an entry pointer across
 * another lookup; theorem handles remain owned until prepared_facts_end. */
static PreparedFact *prepared_fact_entry(PreparedFacts *facts,Symbol first,Symbol second) {
  if(facts->count>=facts->capacity/2) {
    size_t capacity=facts->capacity?2*facts->capacity:16;
    theory_require(capacity>facts->capacity && capacity<=SIZE_MAX/sizeof(PreparedFact),
                   "prepared fact capacity");
    PreparedFact *entries=calloc(capacity,sizeof(*entries));
    theory_require(entries!=NULL,"prepared fact allocation");
    for(size_t i=0;i<facts->capacity;++i)if(facts->entries[i].proof) {
      PreparedFact f=facts->entries[i];size_t slot=prepared_fact_hash(f.first,f.second)&(capacity-1);
      while(entries[slot].proof)slot=(slot+1)&(capacity-1);
      entries[slot]=f;
    }
    free(facts->entries);facts->entries=entries;facts->capacity=capacity;
  }
  size_t slot=prepared_fact_hash(first,second)&(facts->capacity-1);
  while(facts->entries[slot].proof &&
        (facts->entries[slot].first!=first || facts->entries[slot].second!=second))
    slot=(slot+1)&(facts->capacity-1);
  return facts->entries+slot;
}
static Theorem prepared_fact_save(PreparedFacts *facts,Symbol first,Symbol second,Theorem proof) {
  PreparedFact *entry=prepared_fact_entry(facts,first,second);
  theory_require(proof && !entry->proof,"new prepared fact");
  *entry=(PreparedFact){first,second,theory_retain(proof)};++facts->count;
  return entry->proof;
}
static void prepared_facts_end(PreparedFacts *facts) {
  for(size_t i=0;i<facts->capacity;++i)if(facts->entries[i].proof)
    theory_release(facts->entries[i].proof);
  free(facts->entries);*facts=(PreparedFacts){0};
}
/* The same projected variable tuple inhabits the same domain in many input
 * clauses. Own this exact typing fact for the preparation lifetime, keyed by
 * both the selector and the witness, independently of the general cache. */
static Theorem tuple_domain(Node *n,Symbol value,Symbol witness,Symbol selector) {
  Elimination *e=active;
  Theorem found=prepared_fact_entry(&e->tuple_domains,selector,witness)->proof;
  if(found)return found;
  ScratchMark mark=theory_scratch_mark();
  Theorem types=tuple_range(value,n->arity),evaluation=fol_evaluate(witness,selector);
  types=change(types,get_thm(evaluation)->f);
  Theorem result=prepared_fact_save(&e->tuple_domains,selector,witness,logic_rewrite_reverse(types,evaluation));
  theory_scratch_reset(mark);return result;
}
/* Variable argument layouts are shared across predicates. Their conversion
 * depends on the tuple and environment, never on the predicate using them.
 * Restrict sharing to projection/pair syntax so changes in folding scopes
 * cannot change the chosen result. This is not a cache of formula proofs. */
static bool variable_layout(Symbol s) {
  if(s==context.Bvar0)return true;
  Theorem d=theory_node(s).definition;if(!d)return false;
  ThmBody h=*get_thm(d);
  if(h.f==boolean.Pair)return variable_layout(h.x) && variable_layout(h.y);
  return (h.f==boolean.P0 || h.f==boolean.P1) && variable_layout(h.x);
}
static Theorem tuple_conversion(Symbol tuple,Symbol env) {
  Elimination *e=active;
  Theorem found=prepared_fact_entry(&e->tuple_conversions,tuple,env)->proof;
  if(found)return found;
  if(!variable_layout(tuple))return 0;
  ScratchMark mark=theory_scratch_mark();
  Theorem result=prepared_fact_save(&e->tuple_conversions,tuple,env,fol_compose(tuple,env));
  theory_scratch_reset(mark);return result;
}
static void argument_conversions(Symbol body,Symbol env,Theorem **facts,size_t *count,size_t *capacity) {
  Theorem d=theory_node(body).definition;if(!d)return;
  ThmBody h=*get_thm(d);
  if(h.f==boolean.Not || h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl ||
     prover_library_matches(h.f,LIB_IFF) || prover_library_matches(h.f,LIB_XOR)) {
    argument_conversions(h.x,env,facts,count,capacity);
    if(h.x!=h.y)argument_conversions(h.y,env,facts,count,capacity);
    return;
  }
  unsigned mask;
  if(!fol_fold_signature(h.f,&mask) || mask!=2)return;
  Theorem tuple=theory_node(h.x).definition;
  if(!tuple || get_thm(tuple)->f!=boolean.Pair)return;
  Theorem fact=tuple_conversion(h.x,env);if(!fact)return;
  if(*count==*capacity) {
    *capacity=*capacity?2 * *capacity:8;*facts=realloc(*facts,*capacity*sizeof(**facts));
    theory_require(*facts!=NULL,"argument conversion facts");
  }
  (*facts)[(*count)++]=fact;
}
static Theorem evaluate_clause_body(Symbol witness,Symbol body) {
  Theorem *facts=NULL;size_t count=0,capacity=0;
  argument_conversions(body,ctx_extend(witness),&facts,&count,&capacity);
  Theorem result=count?fol_evaluate_using(witness,body,count,facts):fol_evaluate(witness,body);
  free(facts);return result;
}
/* Instantiate the actual premise at projected objects, then transport its
 * body. CNF consumers keep this open fact instead of introducing a universal
 * quantifier and immediately eliminating it again. */
static Theorem universal_premise_at(Node *n,Theorem premise,Symbol value) {
  Elimination *e=active;
  Theorem inner=child_at(n->a,value,e->C);
  Symbol witness=tuple_value(value,n->arity,true);
  ThmBody q=*get_thm(theory_node(get_thm(premise)->y).definition);
  theory_require(q.f==quantifiers.AllImpl,"typed universal premise");
  Theorem types=tuple_domain(n,value,witness,q.x);
  Theorem result=bool_implication_transitive(premise,quant_all_implies_eliminate(witness,q.x,q.y));
  result=logic_apply(result,types);
  result=logic_rewrite(result,evaluate_clause_body(witness,q.y));
  result=change(result,eq_body(inner).x);
  return logic_eq_rewrite(result,inner);
}

/* 0 = unused, 1 = one forward use, 2 = shared forward use, 3 = equivalence. */
static void universal_demand(Elimination *e,size_t arity,bool equivalence) {
  if(arity>=e->universal_capacity) {
    size_t old=e->universal_capacity,capacity=old?old:16;
    while(capacity<=arity) {
      theory_require(capacity<=SIZE_MAX/2,"universal schema demand capacity");capacity*=2;
    }
    e->universal_demand=realloc(e->universal_demand,capacity);
    theory_require(e->universal_demand!=NULL,"universal schema demand");
    memset(e->universal_demand+old,0,capacity-old);e->universal_capacity=capacity;
  }
  unsigned char *uses=e->universal_demand+arity;
  *uses=equivalence || *uses==3?3:*uses?2:1;
}
/* Full equivalences remain necessary below connectives and for negated
 * conjectures. Repeated arities also benefit from a shared projection schema.
 * A single forward use needs neither that schema nor its reverse direction.
 * Walk each abstract node once, before any proof generation. */
static void require_equivalence(Elimination *e,Node *n) {
  if(!n || n->equivalence_needed)return;
  n->equivalence_needed=true;
  if(n->kind==UNIVERSAL)universal_demand(e,n->arity,true);
  require_equivalence(e,n->a);require_equivalence(e,n->b);
}
static void statements(Elimination *e,TptpPreprocessStats *stats) {
  size_t count=e->metadata->symbol_id_count;
  if(e->options->replay_only)for(size_t i=0;i<count;++i) {
    const char *key=e->metadata->symbol_ids[i].key;
    if(strncmp(key,"tptp.formula.",13) && strncmp(key,"tptp.distinct.",14))continue;
    Symbol original=e->metadata->symbol_ids[i].value;
    if(!tptp_preprocess_needed(e->options,original))continue;
    Node *n=parse(original,true);
    bool forward=original!=e->conjecture && n->kind==UNIVERSAL;
    if(forward && !clause_input_only(e,original,key))universal_demand(e,n->arity,false);
    require_equivalence(e,forward?n->a:n);
  }
  for(size_t i=0;i<count;++i) {
    const char *key=e->metadata->symbol_ids[i].key;
    if(strncmp(key,"tptp.formula.",13) && strncmp(key,"tptp.distinct.",14))continue;
    Symbol original=e->metadata->symbol_ids[i].value;
    if(!tptp_preprocess_needed(e->options,original))continue;
    size_t length=strlen(key)+32;char *stable=malloc(length),*law=malloc(length+12);
    theory_require(stable && law,"transformed statement key");
    snprintf(stable,length,"tptp.unguarded.%s",key+5);snprintf(law,length+12,"tptp.proof.unguarded/%s",key+5);
    uint64_t start=record_proof_input_steps(),helpers=stats->library+stats->symbols,cnf_start=stats->cnf;ScratchMark mark=theory_scratch_mark();
    if(e->options->sharing_budget)proof_share_begin_bounded(e->options->sharing_budget);
    Node *n=parse(original,true);
    bool direct_cnf=clause_input_only(e,original,key);
    /* A known universal premise only needs forward transport. Its reverse
     * direction requires fixed-point witnesses and tuple reconstruction,
     * neither of which contributes to this use of the premise. Keep the
     * equivalence path for conjectures and reusable preprocessing exports. */
    bool forward=e->options->replay_only && original!=e->conjecture && n->kind==UNIVERSAL &&
      (direct_cnf || e->universal_demand[n->arity]<3);
    if(forward) {
      compiled_endpoints(n);
      prove(n->a);
    } else prove(n);
    Theorem expanded=instantiate_definition(original,e->D0,e->D1);
    Theorem source_body=n->closure[0]?closure_expansion(n->source):proof_refl(n->source);
    expanded=proof_trans(expanded,proof_trans(match(get_thm(expanded)->f,get_thm(source_body)->f),proof_symm(source_body)));
    if(direct_cnf) {
      Theorem result=logic_rewrite(premise(original),expanded);
      result=n->kind==UNIVERSAL?universal_premise_at(n,result,X):logic_eq_rewrite(result,n->equality);
      cnf_statement(e,n,original,key,result,stats,true);
    } else {
      Theorem target_body=n->closure[0]?closure_expansion(n->target):proof_refl(n->target);
      if(n->closure[0])target_body=proof_trans(target_body,match(get_thm(target_body)->f,compile(n,true,0,false)));
      Symbol named=name_expression(e,original,get_thm(target_body)->f,stable,"_unguarded",1);
      Theorem named_def=instantiate_definition(named,Y,Y);
      named_def=proof_trans(named_def,proof_trans(match(get_thm(named_def)->f,get_thm(target_body)->f),proof_symm(target_body)));
      Theorem result;
      if(e->options->replay_only) {
        /* Replay needs the known implication, not a separately reusable
         * equality between guarded formulas. Consume the conditional equality
         * directly instead of proving a stronger transport theorem first. */
        Theorem equality=n->equality;
        if(original==e->conjecture) {
          equality=logic_eq_congruence(boolean.Not,equality,equality);
          expanded=proof_diagonal_congruence(boolean.Not,expanded);
          named_def=proof_diagonal_congruence(boolean.Not,named_def);
          result=e->not_goal;
        } else result=premise(original);
        result=logic_rewrite(result,expanded);
        bool shared_forward=forward && e->universal_demand[n->arity]==2 &&
          !contains_quantifier(n->a) && n->a->kind!=TRUTH;
        if(shared_forward) {
          QuantSchema *schema=quant_schema(n->arity,false,true);
          ThmBody source=*get_thm(theory_node(n->source).definition);
          theory_require(source.f==quantifiers.AllImpl,"guarded universal source");
          Theorem law=instance(schema->forward,source.y);
          ThmBody implication=*get_thm(theory_node(get_thm(law)->y).definition);
          Theorem agreement=quantified_body_agreement(n,implication.y);
          if(agreement) {
            result=logic_apply(law,change(result,implication.x));
            result=logic_eq_rewrite(result,agreement);
          } else shared_forward=false;
        }
        if(forward && !shared_forward) {
          result=universal_premise_at(n,result,fol_witness(n->target,false));
          result=fol_all_intro(n->target,result);
        } else if(!forward)result=logic_eq_rewrite(result,equality);
        result=logic_rewrite_reverse(result,named_def);
      } else {
        if(!n->kernel)n->kernel=theory_retain(global_guard(n->equality));
        Theorem kernel=proof_congruence(boolean.Impl,proof_refl(e->C),expanded);
        kernel=proof_trans(kernel,n->kernel);
        kernel=proof_trans(kernel,proof_congruence(boolean.Impl,proof_refl(e->C),proof_symm(named_def)));
        char *equation=malloc(length+12);theory_require(equation!=NULL,"guarded equation key");
        snprintf(equation,length+12,"tptp.proof.guarded_equation/%s",key+5);
        keep_fact(e,equation,kernel);free(equation);
        Theorem fact;Symbol conclusion=unary(named,Y);
        if(original==e->conjecture) {
          Theorem equality=endpoints(n->equality,proof_symm(expanded),proof_symm(named_def));
          equality=logic_eq_congruence(boolean.Not,equality,equality);
          kernel=global_guard(equality);fact=e->not_goal;conclusion=unary(boolean.Not,conclusion);
        } else fact=premise(original);
        /* Rewrite the known implication with an exact kernel equation. */
        result=proof_trans(proof_equation(fact),kernel);
        result=proof_as_application(result,boolean.Impl,e->C,conclusion);
      }
      keep_fact(e,law,meet_from_implication(result));
      cnf_statement(e,n,original,key,result,stats,false);
    }
    uint64_t preparation=stats->library+stats->symbols-helpers,work=record_proof_input_steps()-start-preparation-(stats->cnf-cnf_start);
    stats->formulas+=work;++stats->statements;
    if(e->options->individual_costs)fprintf(stderr,"  %s: %" PRIu64 " formula steps, %" PRIu64 " CNF steps, %" PRIu64 " new lemma steps\n",
      theorem_metadata_name(e->metadata,original),work,stats->cnf-cnf_start,preparation);
    if(e->options->sharing_budget)proof_share_end();
    theory_scratch_reset(mark);free(stable);free(law);
  }
}

void tptp_eliminate_guards(TheoremMetadata *metadata,const TptpPreprocessOptions *options,TptpPreprocessStats *stats) {
  uint64_t start=record_proof_input_steps(),helpers=stats->library+stats->symbols;
  Elimination e={.options=options,.stats=stats,.metadata=metadata,.definitions=prover_definitions_begin(metadata)};active=&e;
  e.inU=id(&e,"tptp.inU");e.toU=id(&e,"tptp.toU");e.source_guard=id(&e,"tptp.refutation_guard");
  theorem_metadata_symbol_id(metadata,"tptp.conjecture",&e.conjecture);
  e.D0=unary(boolean.P0,Y);if(options->extra_assumptions)e.D0=unary(boolean.P0,e.D0);
  e.D1=unary(boolean.P1,Y);
  e.C=id(&e,"tptp.assumption");
  e.P=term(e.inU,context.Bvar0,ctx_comp(e.D1,ctx_keep(context.Tail)));e.W=quant_choice(e.P);
  proof_recipes_add_constructor(e.inU);proof_recipes_add_constructor(e.toU);
  proof_recipes_add_constructor(e.source_guard);if(e.conjecture)proof_recipes_add_constructor(e.conjecture);
  for(size_t i=0;i<metadata->symbol_id_count;++i)if(!strncmp(metadata->symbol_ids[i].key,"tptp.",5) && strcmp(metadata->symbol_ids[i].key,"tptp.assumption"))
    source_constructor(metadata->symbol_ids[i].value);
  e.parse_limit=theory_symbol_count();
  e.formula_cache=calloc(e.parse_limit,sizeof(Node*));e.object_cache=calloc(e.parse_limit,sizeof(Node*));
  theory_require(e.formula_cache && e.object_cache,"parsed formula sharing");
  proof_profile_enter("tptp model facts");
  signature(&e);
  model_facts(&e);
  proof_profile_leave();
  stats->model+=record_proof_input_steps()-start-(stats->library+stats->symbols-helpers);
  proof_export_profile_scope(2);
  proof_profile_enter("tptp statements");
  statements(&e,stats);
  proof_profile_leave();
  start=record_proof_input_steps();helpers=stats->library+stats->symbols;
  proof_export_profile_scope(4);
  proof_profile_enter("tptp output retractions");
  output_retractions(&e);
  proof_profile_leave();
  stats->symbols+=record_proof_input_steps()-start-(stats->library+stats->symbols-helpers);
  while(e.closures){Node *n=e.closures;e.closures=n->previous_closure;fol_fold_end(n->closure_folds+1);fol_fold_end(n->closure_folds);}
  while(e.fold_count)fol_fold_end(e.folds+--e.fold_count);
  free(e.folds);
  for(size_t i=0;i<e.node_count;++i){Node *n=e.nodes[i];if(n->equality)theory_release(n->equality);if(n->type)theory_release(n->type);if(n->kernel)theory_release(n->kernel);if(n->arguments)theory_release(n->arguments);if(n->types)theory_release(n->types);for(unsigned j=0;j<2;++j)if(n->expansion[j])theory_release(n->expansion[j]);if(n->folded_equality)theory_release(n->folded_equality);free(n->captures);free(n->path);free(n);}
  while(e.quant_schemas){QuantSchema *q=e.quant_schemas;e.quant_schemas=q->next;if(q->forward)theory_release(q->forward);if(q->guarded)theory_release(q->guarded);free(q);}
  prepared_facts_end(&e.tuple_domains);
  prepared_facts_end(&e.tuple_conversions);
  free(e.nodes);free(e.decl);free(e.formula_cache);free(e.object_cache);free(e.shared);free(e.universal_demand);free(e.closure_operators);free(e.models);
  for(size_t i=0;i<e.round_count;++i) if(e.round[i])theory_release(e.round[i]);
  theory_release(e.gate);if(e.not_goal)theory_release(e.not_goal);theory_release(e.nonempty);
  free(e.round);definitions_end(e.definitions);active=NULL;
}
