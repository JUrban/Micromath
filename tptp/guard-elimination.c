#include "prover/logic/boolean-prover.h"
#include "guard-elimination.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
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
} Node;
typedef struct QuantSchema { size_t arity;bool exists;Symbol source,target;Theorem guarded,kernel;struct QuantSchema *next; } QuantSchema;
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
  TptpPreprocessStats *stats;
} Elimination;
static Elimination *active;
static Symbol id(Elimination *e,const char *key) {
  Symbol s; theory_require(theorem_metadata_symbol_id(e->metadata,key,&s),key);return s;
}
static void keep_fact(Elimination *e,const char *key,Theorem t) {
  theory_keep(t);theory_require(theorem_metadata_add_theorem_id(e->metadata,key,t),key);
}
static Theorem expand(Symbol op,Symbol a,Symbol b) {
  Theorem definition=theory_node(op).definition;ThmBody h=*get_thm(definition);
  Theorem x=proof_template_substitute(h.x,a,b),y=h.x==h.y?x:proof_template_substitute(h.y,a,b);
  Theorem out=proof_app(h.f,get_thm(x)->out,get_thm(y)->out),t=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,x,y,out,t),"folded definition instance");
  return proof_equation_symm(t);
}
static Theorem match(Symbol a,Symbol b) {
  if(a==b)return proof_refl(a);
  Theorem t=fol_match(a,b);if(t)return t;
  Theorem da=theory_node(a).definition,db=theory_node(b).definition;
  if(da && db){
    ThmBody x=*get_thm(da),y=*get_thm(db);
    bool source=x.f==active->inU;
    for(size_t i=0;i<active->count;++i)source|=x.f==active->decl[i].original;
    if(source && x.f==y.f){
      Theorem left=expand(x.f,x.x,x.y),right=expand(y.f,y.x,y.y);
      t=fol_match(get_thm(left)->f,get_thm(right)->f);
      if(t)return proof_trans(proof_trans(left,t),proof_symm(right));
    }
  }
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
  Theorem l=expand(op,a,data),r=expand(op,b,data);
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
  return expand(active->toU,a,Y);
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
  return e->stats->extra_assumptions?logic_weaken(e->C,result):logic_change_guard(result,proof_equation(theory_node(e->C).definition));
}
static void model_facts(Elimination *e) {
  if(e->conjecture) {
    Theorem fact;theory_require(theorem_metadata_theorem_id(e->metadata,"tptp.proof.negated_conjecture",&fact),"negated conjecture");
    Symbol oldgate=get_thm(fact)->y;
    Theorem c=proof_app(e->source_guard,e->D0,e->D1),g=proof_app(oldgate,e->D0,e->D1),t=theory_scratch_reserve(1);
    theory_require(rule_substitute1(fact,c,g,c,t),"packed conjecture guard");
    t=bool_implies_intro(get_thm(c)->out,get_thm(g)->out,proof_symm(proof_equation(t)));
    t=logic_rewrite(t,proof_expand_once(oldgate,e->D0,e->D1));
    e->not_goal=theory_retain(e->stats->extra_assumptions?logic_weaken(e->C,t):logic_change_guard(t,proof_equation(theory_node(e->C).definition)));
  }
  e->gate=theory_retain(logic_assume(e->C));
  Symbol domain=id(e,"tptp.domain_nonempty");
  e->nonempty=theory_retain(change(logic_rewrite(premise(domain),expand(domain,e->D0,e->D1)),quant_exists(e->P)));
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
static Symbol tail_map(unsigned depth) {
  Symbol s=context.Id;while(depth--)s=s==context.Id?context.Tail:ctx_comp(context.Tail,s);return s;
}
static Symbol model(unsigned depth) {
  if(!depth)return Y;
  return term(boolean.Pair,lift(unary(boolean.P0,Y),depth),ctx_comp(active->D1,ctx_keep(tail_map(depth))));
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
    if(!d.arity)return unary(target?d.projected:d.original,target?data:unary(boolean.P0,e->stats->extra_assumptions?unary(boolean.P0,data):data));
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
static Theorem range(Symbol value) {
  return change(instance(active->range,value),member(project(value)));
}
static void prove(Node *n);
static Theorem argument_equality(Node *n) {
  Elimination *e=active;prove(n);
  if(n->kind==VARIABLE)return n->equality; /* target argument is raw: f2 projects it */
  if(n->kind==TUPLE)return logic_eq_congruence(boolean.Pair,argument_equality(n->a),argument_equality(n->b));
  Theorem target_type=logic_eq_rewrite(n->type,source_congruence(e->inU,n->equality,e->D1));
  return logic_eq_transitive(n->equality,logic_eq_symmetry(fixed_point(target_type)));
}
static Symbol argument_projected(Node *n) {
  if(n->kind==TUPLE)return term(boolean.Pair,argument_projected(n->a),argument_projected(n->b));
  return project(compile(n,true,0,true));
}
static Theorem argument_types(Node *n) {
  prove(n);
  if(n->kind==TUPLE)return bool_implications_conjoin(argument_types(n->a),argument_types(n->b));
  return n->type;
}
static void prove_application(Node *n) {
  Elimination *e=active;Declaration d=e->decl[n->declaration];
  if(!d.arity) {
    if(d.predicate) {
      Theorem t=selected(e->gate,n->source,boolean.True);
      Theorem def=expand(d.projected,Y,Y);
      t=endpoints(t,proof_symm(proof_trans(def,match(get_thm(def)->f,ite(e->C,n->source,boolean.True)))),proof_refl(n->source));
      n->equality=logic_eq_symmetry(t);
    } else {
      n->type=change(logic_rewrite(premise(d.typing),expand(d.typing,e->D0,e->D1)),member(n->source));
      Theorem t=fixed_point(n->type),def=expand(d.projected,Y,Y);
      t=endpoints(t,proof_symm(proof_trans(def,match(get_thm(def)->f,project(n->source)))),proof_refl(n->source));
      n->equality=logic_eq_symmetry(t);
    }
    return;
  }
  prove(n->a);
  if(!d.predicate) {
    Theorem closure=logic_rewrite(premise(d.typing),expand(d.typing,e->D0,e->D1));
    Theorem inputs=argument_types(n->a);
    closure=fol_all_eliminate(closure,n->a->source);
    closure=change(closure,term(boolean.Impl,get_thm(inputs)->y,member(n->source)));
    n->type=logic_apply(closure,inputs);
  }
  Theorem args=argument_equality(n->a);
  Theorem same=source_congruence(d.original,args,e->D1);
  Symbol value=term(d.original,argument_projected(n->a),e->D1);
  same=change(same,eq_value(n->source,value));
  Theorem pick=selected(e->gate,value,boolean.True);
  Theorem def=expand(d.projected,compile(n->a,true,0,true),Y);
  def=proof_trans(def,match(get_thm(def)->f,ite(e->C,value,boolean.True)));
  pick=endpoints(pick,proof_symm(def),proof_refl(value));
  n->equality=logic_eq_transitive(same,logic_eq_symmetry(pick));
}
static void prove_quantifier(Node *n);
static void prove(Node *n) {
  if(n->equality)return;
  ScratchMark mark=theory_scratch_mark();Elimination *e=active;
  n->source=compile(n,false,0,false);n->target=compile(n,true,0,false);
  switch(n->kind) {
    case VARIABLE:
      n->equality=exact(e->C,proof_refl(n->source));n->type=range(variable_at(n,0));break;
    case TRUTH:n->equality=exact(e->C,proof_refl(n->source));break;
    case APPLICATION:prove_application(n);break;
    case UNIVERSAL:case EXISTENTIAL:prove_quantifier(n);break;
    default:
      prove(n->a);prove(n->b);
      n->equality=logic_eq_congruence(n->kind==TUPLE?boolean.Pair:n->op,n->a->equality,n->b->equality);break;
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
  return weaken(instance(n->equality,term(boolean.Pair,w,X)),guard);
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
static Theorem quantifier_extensional_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Theorem propagation=op==quantifiers.All?quant_all_context(X,Y):quant_exists_context(X,Y);
  return binder_extensionality((BinderPropagation){op,propagation},a,b);
}
static Theorem quantifier_extensional(Symbol op,Symbol a,Symbol b) {
  ProofRecipe r={.name="quantifier equality extensionality.v1",.arity=2,.parameter=op,.derive_for=quantifier_extensional_derive};
  return proof_recipe_apply(&r,a,b,Y);
}
static QuantSchema *quant_schema(size_t arity,bool exists) {
  Elimination *e=active;
  for(QuantSchema *q=e->quant_schemas;q;q=q->next)if(q->arity==arity && q->exists==exists)return q;
  uint64_t start=record_proof_input_steps(),helpers=e->stats->library+e->stats->symbols;
  QuantSchema *q=calloc(1,sizeof(*q));theory_require(q!=NULL,"quantifier projection schema");
  q->arity=arity;q->exists=exists;q->next=e->quant_schemas;e->quant_schemas=q;
  Symbol body=arity==1?X:ctx_comp(X,head_map(tuple_value(context.Bvar0,arity,false)));
  Symbol projected=ctx_comp(X,head_map(projected_at(context.Bvar0,arity,model(1))));
  Symbol domain=quant_guard(context.Bvar0,arity,model(1));
  q->source=exists?quant_exists_and(domain,body):quant_all_implies(domain,body);
  q->target=exists?quant_exists(projected):quant_all(projected);
  Theorem directions[2];
  for(unsigned reverse=0;reverse<2;++reverse) {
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
  }
  q->guarded=theory_retain(logic_equivalence(directions[0],directions[1]));
  q->kernel=theory_keep(global_guard(q->guarded));
  char key[96];snprintf(key,sizeof(key),"tptp.proof.%s_projection/%zu",exists?"exists":"all",arity);
  keep_fact(e,key,q->kernel);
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
  return n && (n->kind==UNIVERSAL || n->kind==EXISTENTIAL || contains_quantifier(n->a) || contains_quantifier(n->b));
}
static void prove_quantifier(Node *n) {
  /* Fuse nested transport with the child proof: applying the generic
   * predicate schema here creates avoidable context-map comparisons.
   * The direct path also handles unary exists(domain) for a true body. */
  if(contains_quantifier(n->a) || n->a->kind==TRUTH){prove_quantifier_direct(n);return;}
  Elimination *e=active;prove(n->a);
  bool exists=n->kind==EXISTENTIAL;
  QuantSchema *schema=quant_schema(n->arity,exists);
  ThmBody h=*get_thm(theory_node(n->source).definition);
  Symbol body=h.f==quantifiers.Exists?boolean.True:h.y;
  /* Instantiate a predicate-body theorem, not a proof of this particular
   * formula. The source body may inspect only the tuple's projections. */
  Theorem projected=instance(schema->guarded,body);
  ThmBody parts=eq_body(projected);
  projected=endpoints(projected,match(parts.x,n->source),proof_refl(parts.y));
  Symbol projected_body=fol_body(parts.y,exists),target_body=fol_body(n->target,exists);
  Symbol all_equal=quant_all(eq_value(projected_body,target_body));
  Symbol w=fol_witness(all_equal,false);
  Theorem inner=child_at(n->a,w,e->C);
  inner=change(inner,get_thm(fol_evaluate(w,fol_body(all_equal,false)))->f);
  Theorem together=fol_all_intro(all_equal,inner);
  Theorem law=quantifier_extensional(exists?quantifiers.Exists:quantifiers.All,projected_body,target_body);
  Theorem same=bool_implication_transitive(together,law);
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
    d.arity=strtoull(start,NULL,10);
    if(!d.arity)fol_prove_unary(d.original);
    size_t length=strlen(key)+32;char *next=malloc(length);theory_require(next!=NULL,"source symbol key");
    snprintf(next,length,"tptp.projected.%s",key+5);d.projected=id(e,next);
    if(!predicate){snprintf(next,length,"tptp.typing.%s",key+5);d.typing=id(e,next);}
    free(next);
    e->decl=realloc(e->decl,(e->count+1)*sizeof(*e->decl));theory_require(e->decl!=NULL,"source signature");
    e->decl[e->count++]=d;
    proof_recipes_add_constructor(d.original);proof_recipes_add_constructor(d.projected);
  }
  e->folds=calloc(2*e->count+4+e->metadata->symbol_id_count,sizeof(*e->folds));theory_require(e->folds!=NULL,"model context laws");
  fol_fold_binder_begin(e->folds+e->fold_count++,e->inU,2);
  fol_fold_binder_begin(e->folds+e->fold_count++,e->source_guard,2);
  if(e->conjecture)fol_fold_binder_begin(e->folds+e->fold_count++,e->conjecture,2);
  for(size_t i=0;i<e->count;++i)
    fol_fold_binder_begin(e->folds+e->fold_count++,e->decl[i].original,e->decl[i].arity?2:0);
  /* Closed source statements occur repeatedly inside the full guard. Give
   * each its own checked context law instead of reopening the guard tree. */
  for(size_t i=0;i<e->metadata->symbol_id_count;++i) {
    const char *key=e->metadata->symbol_ids[i].key;Symbol op=e->metadata->symbol_ids[i].value;
    if(op==e->source_guard || op==e->conjecture)continue;
    if(!strncmp(key,"tptp.formula.",13) || !strncmp(key,"tptp.typing.",12) ||
       !strncmp(key,"tptp.distinct.",14) || !strcmp(key,"tptp.domain_nonempty"))
      fol_fold_binder_begin(e->folds+e->fold_count++,op,2);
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
    bool used=false;for(size_t i=0;i<e->metadata->name_count;++i)used|=!strcmp(label,e->metadata->names[i].name);
    if(!used)break;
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
  Theorem def=expand(op,unary_op?Y:a,Y);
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
    Theorem eq=eq_eliminate(proof_as_application(truth,equality_axioms.Eq,project(n->target),n->target));
    eq=proof_template_instantiate(eq,term(boolean.Pair,X,X),Y);
    Symbol value=d.arity?term(d.projected,X,Y):unary(d.projected,Y);
    Theorem fold=match(get_thm(eq)->f,value);
    eq=proof_trans(proof_trans(proof_symm(proof_congruence(e->toU,fold,proof_refl(Y))),eq),fold);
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
static void cnf_statement(Elimination *e,Node *n,Symbol original,const char *key,Theorem guarded,TptpPreprocessStats *stats) {
  size_t length=strlen(key)+48;char *stable=malloc(length);theory_require(stable!=NULL,"CNF theorem key");
  snprintf(stable,length,"tptp.cnf.%s",key+13);Symbol marked;
  if(strncmp(key,"tptp.formula.",13) || !theorem_metadata_symbol_id(e->metadata,stable,&marked)) {free(stable);return;}
  theory_require(marked==original,"CNF source metadata");
  uint64_t start=record_proof_input_steps(),helpers=stats->library+stats->symbols;
  Node *clause=n->kind==UNIVERSAL?n->a:n;
  theory_require(clause_shape(clause),"CNF input has one universal block and a clause body");
  guarded=change(guarded,n->target);
  Symbol body=n->target;
  if(n->kind==UNIVERSAL) {
    guarded=fol_all_eliminate(guarded,X);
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
  if(positive_literal(clause)) {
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
}

static void statements(Elimination *e,TptpPreprocessStats *stats) {
  size_t count=e->metadata->symbol_id_count;
  for(size_t i=0;i<count;++i) {
    const char *key=e->metadata->symbol_ids[i].key;
    if(strncmp(key,"tptp.formula.",13) && strncmp(key,"tptp.distinct.",14))continue;
    Symbol original=e->metadata->symbol_ids[i].value;
    size_t length=strlen(key)+32;char *stable=malloc(length),*law=malloc(length+12);
    theory_require(stable && law,"transformed statement key");
    snprintf(stable,length,"tptp.unguarded.%s",key+5);snprintf(law,length+12,"tptp.proof.unguarded/%s",key+5);
    uint64_t start=record_proof_input_steps(),helpers=stats->library+stats->symbols,cnf_start=stats->cnf;ScratchMark mark=theory_scratch_mark();
    Node *n=parse(original,true);prove(n);
    Theorem expanded=expand(original,e->D0,e->D1);
    expanded=proof_trans(expanded,match(get_thm(expanded)->f,n->source));
    Symbol named=name_expression(e,original,n->target,stable,"_unguarded",1);
    Theorem named_def=expand(named,Y,Y);
    named_def=proof_trans(named_def,match(get_thm(named_def)->f,n->target));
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
    Theorem result=proof_trans(proof_equation(fact),kernel);
    result=proof_as_application(result,boolean.Impl,e->C,conclusion);
    keep_fact(e,law,meet_from_implication(result));
    cnf_statement(e,n,original,key,result,stats);
    uint64_t preparation=stats->library+stats->symbols-helpers,work=record_proof_input_steps()-start-preparation-(stats->cnf-cnf_start);
    stats->formulas+=work;++stats->statements;
    if(stats->individual_costs)fprintf(stderr,"  %s: %" PRIu64 " formula steps, %" PRIu64 " CNF steps, %" PRIu64 " new lemma steps\n",
      theorem_metadata_name(e->metadata,original),work,stats->cnf-cnf_start,preparation);
    theory_scratch_reset(mark);free(stable);free(law);
  }
}

void tptp_eliminate_guards(TheoremMetadata *metadata,TptpPreprocessStats *stats) {
  uint64_t start=record_proof_input_steps(),helpers=stats->library+stats->symbols;
  Elimination e={.stats=stats,.metadata=metadata,.definitions=prover_definitions_begin(metadata)};active=&e;
  e.inU=id(&e,"tptp.inU");e.toU=id(&e,"tptp.toU");e.source_guard=id(&e,"tptp.refutation_guard");
  theorem_metadata_symbol_id(metadata,"tptp.conjecture",&e.conjecture);
  e.D0=unary(boolean.P0,Y);if(stats->extra_assumptions)e.D0=unary(boolean.P0,e.D0);
  e.D1=unary(boolean.P1,Y);
  e.C=id(&e,"tptp.assumption");
  e.P=term(e.inU,context.Bvar0,ctx_comp(e.D1,ctx_keep(context.Tail)));e.W=quant_choice(e.P);
  proof_recipes_add_constructor(e.inU);proof_recipes_add_constructor(e.toU);
  proof_recipes_add_constructor(e.source_guard);if(e.conjecture)proof_recipes_add_constructor(e.conjecture);
  for(size_t i=0;i<metadata->symbol_id_count;++i)if(!strncmp(metadata->symbol_ids[i].key,"tptp.",5) && strcmp(metadata->symbol_ids[i].key,"tptp.assumption"))
    proof_recipes_add_constructor(metadata->symbol_ids[i].value);
  e.parse_limit=theory_symbol_count();
  e.formula_cache=calloc(e.parse_limit,sizeof(Node*));e.object_cache=calloc(e.parse_limit,sizeof(Node*));
  theory_require(e.formula_cache && e.object_cache,"parsed formula sharing");
  signature(&e);
  model_facts(&e);
  stats->model+=record_proof_input_steps()-start-(stats->library+stats->symbols-helpers);
  statements(&e,stats);
  start=record_proof_input_steps();helpers=stats->library+stats->symbols;
  output_retractions(&e);
  stats->symbols+=record_proof_input_steps()-start-(stats->library+stats->symbols-helpers);
  while(e.fold_count)fol_fold_end(e.folds+--e.fold_count);
  free(e.folds);
  for(size_t i=0;i<e.node_count;++i){Node *n=e.nodes[i];if(n->equality)theory_release(n->equality);if(n->type)theory_release(n->type);if(n->kernel)theory_release(n->kernel);free(n->path);free(n);}
  while(e.quant_schemas){QuantSchema *q=e.quant_schemas;e.quant_schemas=q->next;theory_release(q->guarded);free(q);}
  free(e.nodes);free(e.decl);free(e.formula_cache);free(e.object_cache);free(e.shared);
  for(size_t i=0;i<e.round_count;++i) if(e.round[i])theory_release(e.round[i]);
  theory_release(e.gate);if(e.not_goal)theory_release(e.not_goal);theory_release(e.nonempty);
  free(e.round);definitions_end(e.definitions);active=NULL;
}
