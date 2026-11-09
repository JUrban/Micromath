#include "preprocess.h"
#include "guard-elimination.h"
#include "prover/core/definition-state.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/export.h"
#include "prover/core/profile.h"
#include "prover/core/load-axioms.h"
#include "prover/logic/quant.h"
#include "prover/logic/meet.h"
#include "prover/logic/ite-rewrite.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  TheoremMetadata *metadata;
  DefinitionState *definitions;
  Symbol guard, condition, inU, conjecture, projection;
  Theorem idempotent;
  bool extra;
  const TptpPreprocessOptions *options;
  unsigned char *premise_tree;
} Preprocess;
static Symbol symbol(Preprocess *p,const char *key) {
  Symbol s; theory_require(theorem_metadata_symbol_id(p->metadata,key,&s),key); return s;
}
static Symbol name_symbol(Preprocess *p,Symbol s,const char *key,const char *display,unsigned arity) {
  /* A source symbol can already use the proposed display name. Stable keys,
   * rather than these labels, identify the new operators. */
  size_t size=strlen(display)+48;
  char *label=malloc(size); theory_require(label!=NULL,"preprocessing name allocation");
  snprintf(label,size,"%s",display);
  for (size_t suffix=1;;++suffix) {
    if (!theorem_metadata_name_exists(p->metadata,label)) break;
    snprintf(label,size,"%s_%zu",display,suffix);
  }
  theory_require(theorem_metadata_add_symbol_id(p->metadata,key,s) &&
    theorem_metadata_add_name(p->metadata,s,label) &&
    theorem_metadata_add_syntax(p->metadata,s,arity,0),"preprocessing definition metadata");
  free(label);
  return s;
}
static Symbol name(Preprocess *p,Symbol body,const char *key,const char *display,unsigned arity) {
  return name_symbol(p,definition_fresh(p->definitions,X,body,body),key,display,arity);
}
static void fact(Preprocess *p,const char *key,Theorem t) {
  theory_keep(t);
  theory_require(theorem_metadata_add_theorem_id(p->metadata,key,t),"preprocessing theorem metadata");
}
static void extract(Preprocess *p,const MeetDescent *descent,Symbol node,size_t count,Theorem parent) {
  if(p->premise_tree && !p->premise_tree[node])return;
  if (count==1) {
    char key[96]; snprintf(key,sizeof(key),"tptp.proof.premise/%" PRIu64,node); fact(p,key,parent); return;
  }
  ScratchMark mark=theory_scratch_mark();
  Theorem definition=theory_node(node).definition; ThmBody h=*get_thm(definition);
  theory_require(h.f==boolean.And,"balanced premise conjunction");
  size_t left=(count+1)/2;
  bool a=!p->premise_tree || p->premise_tree[h.x],b=!p->premise_tree || p->premise_tree[h.y];
  if(a && b) {
    Theorem both=meet_descend_both(descent,parent,definition);
    extract(p,descent,h.x,left,both);extract(p,descent,h.y,count-left,both+1);
  } else {
    Theorem child=meet_descend_one(descent,parent,definition,b);
    extract(p,descent,b?h.y:h.x,b?count-left:left,child);
  }
  theory_scratch_reset(mark);
}
/* Visit the balanced challenge once without deriving discarded branches. */
static bool select_premises(Preprocess *p,Symbol node,size_t count) {
  bool needed;
  if(count==1)needed=tptp_preprocess_needed(p->options,node);
  else {
    ThmBody h=*get_thm(theory_node(node).definition);
    theory_require(h.f==boolean.And,"balanced premise conjunction");
    size_t left=(count+1)/2;
    bool a=select_premises(p,h.x,left),b=select_premises(p,h.y,count-left);
    needed=a || b;
  }
  p->premise_tree[node]=needed;return needed;
}
static Theorem premise_guard(Theorem fact,Theorem guard) {
  Symbol statement=get_thm(fact)->y;
  Theorem t=proof_trans(guard,proof_equation(fact));
  t=proof_trans(t,proof_congruence(boolean.And,proof_symm(guard),proof_refl(statement)));
  return proof_as_application(t,boolean.And,get_thm(guard)->out,statement);
}
static void initial_facts(Preprocess *p) {
  ScratchMark mark=theory_scratch_mark();
  Symbol challenge=p->metadata->roles.challenge, premises=symbol(p,"tptp.premises");
  ThmBody h=*get_thm(theory_node(challenge).definition);
  Theorem negated=proof_congruence(boolean.Not,proof_equation(theory_node(challenge).definition),
                                  proof_equation(theory_node(challenge).definition));
  Theorem root,not_goal=0;
  if (h.f==boolean.Not) {
    theory_require(h.x==premises && h.y==premises,"refutation challenge shape");
    p->guard=premises;
    negated=proof_trans(negated,proof_equation_symm(proof_instantiate(boolean.involution,premises,Y)));
    root=proof_as_application(proof_symm(bool_and_idempotent(premises)),boolean.And,premises,premises);
  } else {
    p->conjecture=symbol(p,"tptp.conjecture");
    theory_require(h.f==boolean.Impl && h.x==premises && h.y==p->conjecture,"FOF challenge shape");
    Symbol negated_goal=unary(boolean.Not,p->conjecture);
    p->guard=term(boolean.And,premises,negated_goal);
    Theorem definition=bool_implies_not_and(premises,p->conjecture);
    negated=proof_trans(negated,proof_congruence(boolean.Not,definition,definition));
    negated=proof_trans(negated,proof_equation_symm(proof_instantiate(boolean.involution,p->guard,Y)));
    root=meet_projection(premises,negated_goal,false);
    not_goal=meet_projection(premises,negated_goal,true);
  }
  /* Keep the user's negated challenge as the common antecedent. Extract
   * each needed leaf once; no smaller conjunction is assembled afterwards. */
  root=premise_guard(root,negated);
  if(not_goal)not_goal=premise_guard(not_goal,negated);
  p->guard=unary(boolean.Not,challenge);
  fact(p,"tptp.proof.negated_challenge",proof_refl(p->guard));
  uint64_t count; theory_require(theorem_metadata_property(p->metadata,"tptp.premise_count",&count) && count,"premise count");
  if(p->options->needed) {
    p->premise_tree=calloc(theory_symbol_count(),1);
    theory_require(p->premise_tree!=NULL,"selected premise tree");
    select_premises(p,premises,(size_t)count);
  }
  MeetDescent descent=meet_prepare_descent();
  extract(p,&descent,premises,(size_t)count,root);
  free(p->premise_tree);p->premise_tree=NULL;
  if(not_goal)fact(p,"tptp.proof.negated_conjecture",not_goal);
  theory_require(theorem_metadata_add_symbol_id(p->metadata,"tptp.refutation_guard",p->guard),"refutation guard metadata");
  theory_scratch_reset(mark);
}

/* r(a)=I(g,I(let(a,P),a,w),T). This is idempotent for any P, w, g:
 * the fallback need not yet have been proved to satisfy P. */
static Symbol retract(Symbol g,Symbol predicate,Symbol witness,Symbol a) {
  return ite(g,ite(ctx_let(a,predicate),a,witness),boolean.True);
}
/* Synchronized ite arguments, including the pair used by ternary notation. */
static Theorem synchronize(Symbol c,Symbol a,Symbol b,Symbol d,Symbol e,Symbol f,Symbol g) {
  ScratchMark mark=theory_scratch_mark();
  Theorem pairs=ite_congruence(boolean.Pair,c,d,e,f,g);
  Theorem t=proof_congruence(conditional.Ite,proof_refl(ite(c,a,b)),pairs);
  t=proof_trans(t,ite_congruence(conditional.Ite,c,a,b,term(boolean.Pair,d,f),term(boolean.Pair,e,g)));
  return theory_scratch_return(mark,t);
}
static Theorem retract_selection(Symbol guard,Symbol predicate,Symbol witness,Symbol c,Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark(); Symbol ua=ctx_let(a,predicate),ub=ctx_let(b,predicate);
  Theorem t=ite_rewrite(proof_refl(guard),ite_rewrite(ctx_let_ite(c,a,b,predicate),
    proof_refl(ite(c,a,b)),proof_symm(ite_diagonal(c,witness))),proof_refl(boolean.True));
  Theorem inner=synchronize(c,ua,ub,a,b,witness,witness);
  t=proof_trans(t,ite_rewrite(proof_symm(ite_diagonal(c,guard)),inner,
    proof_symm(ite_diagonal(c,boolean.True))));
  t=proof_trans(t,synchronize(c,guard,guard,ite(ua,a,witness),ite(ub,b,witness),boolean.True,boolean.True));
  return theory_scratch_return(mark,t);
}
static Theorem same_else(Symbol c,Symbol a,Symbol b,Symbol d) {
  ScratchMark mark=theory_scratch_mark(); Symbol nc=unary(boolean.Not,c);
  Theorem t=proof_symm(ite_swap(c,ite(c,b,d),a));
  t=proof_trans(t,ite_rewrite(proof_refl(nc),proof_symm(ite_swap(c,d,b)),proof_refl(a)));
  t=proof_trans(t,ite_same_then(nc,d,b,a));
  return theory_scratch_return(mark,proof_trans(t,ite_swap(c,d,a)));
}
static Theorem retract_idempotent_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],predicate=v[1],w=v[2],a=v[3],ua=ctx_let(a,predicate);
  Symbol z=ite(ua,a,w),rtrue=retract(g,predicate,w,boolean.True);
  Theorem t=retract_selection(g,predicate,w,g,z,boolean.True);
  Theorem second=retract_selection(g,predicate,w,ua,a,w);
  Theorem rw=ite_rewrite(proof_refl(g),ite_diagonal(ctx_let(w,predicate),w),proof_refl(boolean.True));
  second=proof_trans(second,ite_rewrite(proof_refl(ua),proof_refl(retract(g,predicate,w,a)),rw));
  second=proof_trans(second,ite_interchange(ua,g,z,boolean.True,w,boolean.True));
  second=proof_trans(second,ite_rewrite(proof_refl(g),ite_same_then(ua,a,w,w),ite_diagonal(ua,boolean.True)));
  t=proof_trans(t,ite_rewrite(proof_refl(g),second,proof_refl(rtrue)));
  t=proof_trans(t,ite_same_then(g,z,boolean.True,rtrue));
  t=proof_trans(t,same_else(g,z,ite(ctx_let(boolean.True,predicate),boolean.True,w),boolean.True));
  return theory_scratch_return(mark,t);
}
static Theorem retract_idempotent(Symbol g,Symbol predicate,Symbol w,Symbol a) {
  static const ProofRecipe recipe={.name="guarded predicate retraction idempotent.v1",.arity=4,.equation=true,
    .derive_many=retract_idempotent_derive};
  Symbol args[]={g,predicate,w,a}; return proof_recipe_apply_many(&recipe,args);
}

static void projection(Preprocess *p) {
  Symbol functions=unary(boolean.P1,Y);
  /* Replay uses C only as a proof antecedent. The retraction itself needs
   * no challenge-dependent gate; existence of a domain witness is consumed
   * separately when proving its range under C. */
  Symbol gate=p->options->replay_only?boolean.True:p->condition;
  Symbol predicate=term(p->inU,context.Bvar0,ctx_comp(functions,ctx_keep(context.Tail)));
  Symbol witness=quant_choice(predicate);
  Symbol body=retract(gate,predicate,witness,X);
  p->projection=name(p,body,"tptp.toU","toU",2);
  Symbol once=term(p->projection,X,Y),twice=term(p->projection,once,Y);
  Symbol wanted=retract(gate,predicate,witness,retract(gate,predicate,witness,X));
  Theorem definition=proof_equation(theory_node(p->projection).definition);
  Theorem left=proof_congruence(p->projection,definition,proof_refl(Y));
  left=proof_trans(left,proof_expand(p->projection,body,Y));
  theory_require(get_thm(left)->out==twice && get_thm(left)->f==wanted,"projection expansion endpoints");
  Theorem law=retract_idempotent(gate,predicate,witness,X);
  Theorem right=proof_symm(definition);
  p->idempotent=proof_trans(proof_trans(left,law),right);
  fact(p,"tptp.proof.toU_idempotent",p->idempotent);
}

/* The second argument contains BOTH kinds of model data. Composing it as
 * an ordinary first-order argument would lose the application head of the
 * function component. Rebase the two projections separately instead:
 *   rebase(E,D) = (p0(D) ** E, p1(D) ** ctxKeep(E)).
 * Under a formula binder E is ctxTail. This operator deliberately has no
 * standard binder bit: the printer's one-bit model cannot describe D. */
static void packed_data(Preprocess *p) {
  Symbol a=ctx_comp(unary(boolean.P0,Y),X);
  Symbol b=ctx_comp(unary(boolean.P1,Y),ctx_keep(X));
  name(p,term(boolean.Pair,a,b),"tptp.data_rebase","modelRebase",2);

  Symbol objects=unary(boolean.P0,Y);
  Symbol extra=unary(boolean.P1,objects);
  if(p->extra) objects=unary(boolean.P0,objects);
  Symbol condition_body=term(p->guard,objects,unary(boolean.P1,Y));
  if(p->extra) condition_body=term(boolean.And,condition_body,ite_round(extra));
  p->condition=name_symbol(p,condition_body,"tptp.assumption","assumption",2);
  proof_recipes_add_constructor(p->guard);

  if(p->options->replay_only)return;

  /* Also expose the assumptions using Y as their sole data argument. This is
   * kernel substitution, not an assumption about the projected model. */
  Symbol x=objects,y=unary(boolean.P1,Y);
  Theorem condition=proof_app(p->guard,x,y);
  size_t count=p->metadata->theorem_id_count;
  for (size_t i=0;i<count;++i) {
    const char *key=p->metadata->theorem_ids[i].key;
    if (strncmp(key,"tptp.proof.premise/",19) && strcmp(key,"tptp.proof.negated_conjecture")) continue;
    size_t size=strlen(key)+8; char *packed=malloc(size);
    theory_require(packed!=NULL,"packed theorem identifier");
    snprintf(packed,size,"tptp.packed.%s",key+5);
    Theorem source=p->metadata->theorem_ids[i].value;
    ThmBody h=*get_thm(source);
    theory_require(h.out==p->guard && h.f==boolean.And && h.x==p->guard,"packed meet premise");
    Theorem claim=proof_app(h.y,x,y),t=theory_scratch_reserve(1);
    theory_require(rule_substitute1(source,condition,claim,condition,t),"pack premise data");
    if(p->extra) t=meet_chain(meet_projection(get_thm(condition)->out,ite_round(extra),false),t);
    fact(p,packed,t); free(packed);
  }
}

static Symbol projected_tuple(Preprocess *p,Symbol value,size_t arity) {
  if (arity==1) return term(p->projection,value,Y);
  size_t left=(arity+1)/2;
  Symbol a=projected_tuple(p,unary(boolean.P0,value),left);
  Symbol b=projected_tuple(p,unary(boolean.P1,value),arity-left);
  return term(boolean.Pair,a,b);
}
/* Projecting an argument tuple twice projects each leaf twice. The pair
 * projections reduce by the ordinary kernel application helpers; no pair
 * eta law (or assumption that all objects are pairs) is used. */
static Theorem tuple_idempotent(Preprocess *p,Symbol value,size_t arity) {
  if (arity==1) {
    ScratchMark mark=theory_scratch_mark();
    /* Keep the named inner projection folded during instantiation. */
    Theorem law=proof_as_application(proof_symm(p->idempotent),p->projection,p->projection,Y);
    Theorem projected=proof_app(p->projection,value,Y), data=proof_app(Y,value,Y);
    Theorem t=theory_scratch_reserve(1);
    theory_require(rule_substitute1(law,projected,data,projected,t),"projection idempotence instance");
    return theory_scratch_return(mark,proof_equation_symm(t));
  }
  size_t left=(arity+1)/2;
  Theorem a=tuple_idempotent(p,unary(boolean.P0,value),left);
  Theorem b=tuple_idempotent(p,unary(boolean.P1,value),arity-left);
  return proof_congruence(boolean.Pair,a,b);
}
/* These definitions are syntactically independent of Y. Prove that fact
 * through their argument DAG, without unfolding operator heads (in
 * particular the arbitrary conjecture and the definition of toU). */
static Theorem diagonal_arguments(Symbol s,bool second) {
  TheoryNode node=theory_node(s);
  if (!second && node.unary) return node.unary;
  if (node.constant) return second?proof_app(s,Y,Y):node.constant;
  Theorem t=theory_scratch_reserve(1);
  if (s==(second?Y:X)) {
    theory_require(second?rule_proj2(Y,Y,t):rule_proj1(X,X,t),"independent argument projection");return t;
  }
  theory_require(s!=(second?X:Y) && node.definition,"syntactically independent definition");
  ThmBody h=*get_thm(node.definition);
  Theorem a=diagonal_arguments(h.x,second),b=h.x==h.y ? a : diagonal_arguments(h.y,second);
  theory_require(rule_substitute2(node.definition,a,b,node.definition,t),"unary definition arguments");
  return t;
}
static void projected_symbols(Preprocess *p) {
  Symbol functions=unary(boolean.P1,Y);
  Symbol gate=p->condition;
  size_t count=p->metadata->symbol_id_count;
  for (size_t i=0;i<count;++i) {
    const char *key=p->metadata->symbol_ids[i].key,*arity_text=NULL;
    bool predicate=false;
    if (!strncmp(key,"tptp.function.",14)) arity_text=key+14;
    else if (!strncmp(key,"tptp.predicate.",15)) { arity_text=key+15; predicate=true; }
    else if (!strncmp(key,"tptp.object.",12)) arity_text=key+12;
    else continue;
    char *end; unsigned long long n=strtoull(arity_text,&end,10);
    theory_require(end!=arity_text && *end=='.' && n<=SIZE_MAX,"TPTP declaration arity");
    size_t arity=(size_t)n;
    Symbol original=p->metadata->symbol_ids[i].value;
    if(!tptp_preprocess_needed(p->options,original))continue;
    const char *display=theorem_metadata_name(p->metadata,original);
    theory_require(display!=NULL,"TPTP declaration name");
    size_t size=strlen(key)+40, label_size=strlen(display)+12;
    char *stable=malloc(size),*label=malloc(label_size),*law_key=malloc(size+24);
    theory_require(stable && label && law_key,"projected symbol identifiers");
    snprintf(stable,size,"tptp.projected.%s",key+5);
    snprintf(label,label_size,"%s_projected",display);
    Symbol body,tuple=0;
    if (arity) {
      tuple=projected_tuple(p,X,arity);
      Symbol value=term(original,tuple,functions);
      /* Explicit output projection gives an unconditional output law by
       * idempotence, without a shared fallback outside the challenge. */
      body=p->options->replay_only?(predicate?value:term(p->projection,value,Y)):
        ite(gate,value,boolean.True);
    } else {
      /* Nullary symbols take D in their sole argument, unlike f2(A,D). */
      Symbol d0=unary(boolean.P0,p->extra?unary(boolean.P0,X):X);
      Symbol value=unary(original,d0);
      if (predicate) {
        /* Substitute the model into C's template. A raw C(X,X) call
         * incorrectly presents the packed model as ordinary pointwise data
         * when deriving the nullary predicate's context law. */
        Symbol g=p->options->replay_only?boolean.True:get_thm(proof_template_substitute(p->condition,X,X))->out;
        body=p->options->replay_only?value:ite(g,value,boolean.True);
      } else body=term(p->projection,value,X);
    }
    Symbol projected=name(p,body,stable,label,arity ? 2 : 1);
    if (arity) {
      ScratchMark mark=theory_scratch_mark();
      Theorem t=proof_expand(projected,tuple,Y);
      if (arity==1) {
        /* The single tuple leaf is the bare toU symbol. Ordinary recursive
         * substitution opens it; fold this one application back. */
        Theorem inner=proof_symm(proof_expand(p->projection,tuple,Y));
        Theorem value=proof_congruence(original,inner,proof_refl(functions));
        t=proof_trans(t,p->options->replay_only?(predicate?value:proof_congruence(p->projection,value,proof_refl(Y))):
          ite_rewrite(proof_refl(gate),value,proof_refl(boolean.True)));
      }
      Theorem args=tuple_idempotent(p,X,arity);
      Theorem value=proof_congruence(original,args,proof_refl(functions));
      t=proof_trans(t,p->options->replay_only?(predicate?value:proof_congruence(p->projection,value,proof_refl(Y))):
        ite_rewrite(proof_refl(gate),value,proof_refl(boolean.True)));
      t=proof_trans(t,proof_equation_symm(theory_node(projected).definition));
      snprintf(law_key,size+24,"tptp.proof.projected_input/%s",stable+15);
      fact(p,law_key,t); theory_scratch_reset(mark);
    } else {
      /* Arity metadata is presentation only; obtain actual unary evidence. */
      ScratchMark mark=theory_scratch_mark();
      Theorem law=theory_keep(diagonal_arguments(projected,false));
      theory_unary(projected,law); theory_scratch_reset(mark);
    }
    free(stable); free(label); free(law_key);
  }
}

static TptpPreprocessStats *costs;
static unsigned cost_stack[512],export_stack[512],cost_depth;
static uint64_t cost_last;
static void recipe_cost(const ProofRecipe *r,bool entering) {
  uint64_t now=record_proof_input_steps();
  if(cost_depth) {
    if(cost_stack[cost_depth-1])costs->symbols+=now-cost_last;
    else costs->library+=now-cost_last;
  }
  cost_last=now;
  if(entering) {
    theory_require(cost_depth<sizeof(cost_stack)/sizeof(*cost_stack),"lemma profiling depth");
    cost_stack[cost_depth]=r->parameter && !prover_foundation_symbol(r->parameter);
    export_stack[cost_depth]=proof_export_profile_scope(cost_stack[cost_depth]?6:5);
    ++cost_depth;
  } else {theory_require(cost_depth!=0,"lemma profiling balance");proof_export_profile_scope(export_stack[--cost_depth]);}
}
void tptp_preprocess(TheoremMetadata *metadata,const TptpPreprocessOptions *options,TptpPreprocessStats *stats) {
  unsigned previous_tag=proof_export_profile_scope(1);
  costs=stats;cost_depth=0;cost_last=record_proof_input_steps();
  proof_recipes_observe_builds(recipe_cost);
  uint64_t start=record_proof_input_steps();
  Preprocess p={.metadata=metadata,.definitions=prover_definitions_begin(metadata),.extra=options->extra_assumptions,.options=options};
  uint64_t version; theory_require(theorem_metadata_property(metadata,"tptp.encoding_version",&version) && version==2,"TPTP encoding version 2");
  Symbol previous; theory_require(!theorem_metadata_symbol_id(metadata,"tptp.toU",&previous),"TPTP preprocessing already present");
  p.inU=symbol(&p,"tptp.inU");
  proof_profile_enter("tptp initial premises");
  initial_facts(&p); packed_data(&p);
  proof_profile_leave();
  proof_profile_enter("tptp projected symbols");
  fact(&p,"tptp.proof.assumption_independent_X",diagonal_arguments(p.condition,true));
  projection(&p); projected_symbols(&p);
  proof_profile_leave();
  definitions_end(p.definitions);
  stats->model=record_proof_input_steps()-start-stats->library-stats->symbols;
  tptp_eliminate_guards(metadata,options,stats);
  proof_recipes_observe_builds(NULL);costs=NULL;
  proof_export_profile_scope(previous_tag);
}
