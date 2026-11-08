#define _POSIX_C_SOURCE 200809L
#include "lrat.h"
#include "equality.h"
#include "prover/logic/signed.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "text.h"

typedef struct { Symbol symbol; Theorem definition; size_t left,right,index; bool negative; unsigned signs; SignedPacking cache; } Node;
struct FilterClause;
typedef struct Clause {
  struct FilterClause *filtered;
  uint64_t id; Symbol symbol; Theorem absorption,truth,conversion;
  Numbers literals; Node *nodes; size_t used,root;
  /* Dependency pass: hints stay in the input file, not in a retained DAG. */
  off_t hint_position; size_t hint_line; bool needed;
  /* One bit per literal position; literals are reread for the proof replay. */
  uint64_t *goal_bits;
  size_t goal_words;
  uint64_t last_proof_use, first_proof_use, proof_uses;
  Numbers deferred; /* Validated RUP recipe, retained only until its sole use. */
  size_t pins;
  Theorem input_law;
  int64_t input_output;
  bool small_counted; /* Eligible preparation counted by the goal plan. */
  bool conflict_needed;
  bool active; struct Clause *next;
} Clause;
typedef struct { uint64_t id; Clause *clause; } Bucket;
static Bucket *table; static size_t table_size,table_used;
static Clause *all_clauses;
static bool declared_inputs,plan_attempted,dependencies_planned;
static bool filter_optimized,goals_planned,filter_lifetimes,filter_lazy;
static uint64_t initial_count;
static FILE *planned_file;
static uint64_t replay_row;
static void release_clause(Clause *c);
static uint64_t hash(uint64_t v) { v^=v>>30; v*=UINT64_C(0xbf58476d1ce4e5b9); v^=v>>27; return v; }
static void insert(Clause *c) {
  if (!table_size || table_used>=table_size/2) {
    size_t next=table_size ? table_size*2 : 32;
    theory_require(next>table_size,"LRAT clause table capacity");
    Bucket *more=alloc(next,sizeof(*more));
    for (size_t i=0;i<table_size;++i) if (table[i].id) {
      size_t j=hash(table[i].id)&(next-1);
      while (more[j].id) j=(j+1)&(next-1);
      more[j]=table[i];
    }
    free(table); table=more; table_size=next;
  }
  size_t j=hash(c->id)&(table_size-1);
  while (table[j].id) { theory_require(table[j].id!=c->id,"duplicate LRAT clause ID"); j=(j+1)&(table_size-1); }
  table[j]=(Bucket){c->id,c}; ++table_used;
  c->next=all_clauses; all_clauses=c;
}
static Clause *lookup(uint64_t id) {
  if (!table_size) return NULL;
  size_t j=hash(id)&(table_size-1);
  while (table[j].id && table[j].id!=id) j=(j+1)&(table_size-1);
  return table[j].clause;
}
static size_t nvars;
static const Symbol *variables;
static Theorem *global,*local;
static size_t *epoch,*lift_epoch;
static Theorem *lifted;
static size_t round_id,hint_id;
static Symbol cnf,environment;
static Theorem environment_app;
static TheoryRoots *variable_roots,*cnf_roots;
static Theorem cnf_false;
static uint64_t join_count,join_steps,unit_count,conflict_count,skipped_count,global_hint_count;
static uint64_t additions,deletions,rup_steps,unused_additions;
static bool constant_literal(int64_t lit) { return lit==0 || lit==INT64_MIN; }
static size_t key(int64_t lit) {
  theory_require(!constant_literal(lit),"expected a SAT variable literal");
  uint64_t v=(uint64_t)(lit<0 ? -lit : lit);
  theory_require(v && v<=nvars,"literal outside snapshot variables");
  return 2*((size_t)v-1)+(lit<0);
}
static Symbol atom_value(int64_t lit) {
  if (constant_literal(lit)) return lit ? boolean.True : boolean.False;
  return variables[key(lit)/2];
}
static size_t node(Clause *c,Symbol symbol,Theorem d,size_t left,size_t right,size_t index,bool negative,unsigned signs) {
  size_t i=c->used++;
  c->nodes[i]=(Node){.symbol=symbol,.definition=d ? theory_retain(d) : 0,.left=left,.right=right,.index=index,.negative=negative,.signs=signs};
  return i;
}
/* Keep the source OR tree, attaching its signed view once. A literal can
 * itself be defined by OR, so literal identity takes precedence over descent.
 * Learned clauses below still use balanced trees. */
static size_t import_tree(Clause *c,Symbol loaded,bool root,size_t *position,Theorem *conversion) {
  theory_require(*position<c->literals.n || (!c->literals.n && root),"snapshot clause has too many literals");
  int64_t lit=c->literals.n ? c->literals.v[*position] : 0;
  Symbol value=atom_value(lit);bool neg=!constant_literal(lit) && lit<0;
  Theorem d=theory_node(loaded).definition;ThmBody h=d?*get_thm(d):(ThmBody){0};
  if (root && c->literals.n<=1 && loaded!=value && d && h.f==X && h.x==h.y) {
    size_t leaf=import_tree(c,h.x,true,position,conversion);
    *conversion=proof_trans(proof_equation(d),*conversion);return leaf;
  }
  bool matches=neg ? d && h.f==boolean.Not && h.x==value && h.y==value : loaded==value;
  if (matches) {
    size_t index=c->literals.n ? (*position)++ : SIZE_MAX;
    if (conversion) *conversion=neg ? proof_equation(d) : proof_refl(value);
    return node(c,value,0,SIZE_MAX,SIZE_MAX,index,neg,0);
  }
  theory_require(d && h.f==boolean.Or,"snapshot clause tree matches its literals");
  size_t a=import_tree(c,h.x,false,position,NULL);
  size_t b=import_tree(c,h.y,false,position,NULL);
  Node na=c->nodes[a],nb=c->nodes[b];unsigned signs=na.negative+2*nb.negative;
  if (conversion) *conversion=0;
  Theorem body=signed_import(signs,d,na.symbol,nb.symbol);
  return node(c,loaded,body,a,b,SIZE_MAX,false,signs);
}
static size_t build_tree(Clause *c,size_t first,size_t count) {
  if (count<2) {
    int64_t lit=count ? c->literals.v[first] : 0;
    Symbol value=atom_value(lit);bool neg=count && !constant_literal(lit) && lit<0;
    return node(c,value,0,SIZE_MAX,SIZE_MAX,count ? first : SIZE_MAX,neg,0);
  }
  size_t left=count/2+count%2;
  size_t a=build_tree(c,first,left),b=build_tree(c,first+left,count-left);
  Node na=c->nodes[a],nb=c->nodes[b];unsigned signs=na.negative+2*nb.negative;
  Theorem d=proof_app(signed_operator(signs),na.symbol,nb.symbol);Symbol result=get_thm(d)->out;
  return node(c,result,d,a,b,SIZE_MAX,false,signs);
}
static bool filter_backend;
static void build_clause(Clause *c,Numbers list,Symbol loaded) {
  c->literals=list;
  theory_require(list.n<=(SIZE_MAX-3)/2,"clause tree capacity");
  c->nodes=alloc(2*list.n+3,sizeof(*c->nodes));
  if (loaded) {
    size_t position=0;c->root=import_tree(c,loaded,true,&position,&c->conversion);
    theory_require(position==list.n,"snapshot clause has too few literals");
  } else c->root=build_tree(c,0,list.n);
  c->symbol=c->nodes[c->root].symbol;
}
static Clause *new_clause(uint64_t id, Numbers list, Symbol loaded) {
  Clause *c=alloc(1,sizeof(*c)); c->id=id; c->active=true;
  build_clause(c,list,loaded); insert(c); return c;
}
static bool known(int64_t lit) {
  if (constant_literal(lit)) return lit==0;
  size_t k=key(lit); return epoch[k]==round_id || global[k];
}
static Theorem known_fact(int64_t lit) {
  if (lit==0) return signed_false(environment);
  size_t k=key(lit);
  if (epoch[k]!=round_id) {
    theory_require(global[k]!=0,"missing unit propagation premise");
    local[k]=signed_weaken(global[k],environment_app); epoch[k]=round_id;
    theory_require(get_thm(local[k])->out==environment,"global literal weakening mask");
  }
  return local[k];
}
static void assumptions(Clause *c,size_t i,Theorem fact) {
  Node *n=c->nodes+i;
  if (n->left==SIZE_MAX) {
    if (n->index!=SIZE_MAX) {
      int64_t lit=c->literals.v[n->index];
      if (!constant_literal(lit)) { size_t k=key(lit); if (epoch[k]!=round_id) { local[k]=fact; epoch[k]=round_id; } }
    }
  } else {
    Theorem children[2]; signed_split(n->signs,n->definition,fact,&n->cache,children);
    assumptions(c,n->left,children[0]); assumptions(c,n->right,children[1]);
  }
}
static Theorem collapse(Clause *c,size_t i,Symbol mask) {
  ScratchMark mark=theory_scratch_mark(); Node *n=c->nodes+i; Theorem result;
  if (n->left==SIZE_MAX) {
    if (n->index==SIZE_MAX || c->literals.v[n->index]==0) result=signed_false(mask);
    else {
      size_t k=key(c->literals.v[n->index]);
      theory_require(lift_epoch[k]==hint_id,"prepared signed leaf fact"); result=lifted[k];
    }
  } else {
    Theorem left=collapse(c,n->left,mask),right=collapse(c,n->right,mask);
    uint64_t start=record_proof_input_steps();
    result=signed_join(n->signs,n->definition,left,right,&n->cache);
    join_steps+=record_proof_input_steps()-start; ++join_count;
  }
  return theory_scratch_return(mark,result);
}
static Theorem descend_unit(Clause *c,size_t i,size_t target,Theorem premise) {
  ScratchMark mark=theory_scratch_mark(); Node *n=c->nodes+i;
  if (i==target) return theory_scratch_return(mark,premise);
  bool right=target>n->left;
  size_t selected=right ? n->right : n->left,sibling=right ? n->left : n->right;
  Theorem known=collapse(c,sibling,environment);
  Theorem result=signed_unit(n->signs,n->definition,known,premise,right,&n->cache);
  if (selected!=target) result=descend_unit(c,selected,target,result);
  return theory_scratch_return(mark,result);
}
static Theorem contradiction(Theorem truth,Theorem falsity,bool negative) {
  return signed_refute(negative ? falsity : truth,negative ? truth : falsity);
}
static Theorem clause_premise(Clause *c) {
  if (c->truth) return signed_truth(environment,c->truth);
  return signed_weaken(c->absorption,environment_app);
}
/* Units and all intermediate selected branches stay in their signed
 * absorption form. Only a completed contradiction is an exact False=M. */
static Theorem propagate(Clause *c,int64_t unit) {
  size_t occurrences=0,target=SIZE_MAX;
  for (size_t i=0;i<c->literals.n;++i) {
    if (c->literals.v[i]==unit && unit) ++occurrences;
    else if (c->literals.v[i]) known_fact(c->literals.v[i]);
  }
  ScratchMark mark=theory_scratch_mark();
  Theorem premise=(unit && occurrences==1 && c->nodes[c->root].left!=SIZE_MAX && c->truth) ? c->truth : clause_premise(c);
  theory_require(++hint_id!=0,"hint generation overflow");
  if (!unit || occurrences==1) {
    for (size_t i=0;i<c->used;++i) {
      Node n=c->nodes[i]; if (n.index==SIZE_MAX) continue;
      int64_t lit=c->literals.v[n.index];
      if (unit && lit==unit) target=i;
      else if (lit) { size_t k=key(lit); lifted[k]=known_fact(lit); lift_epoch[k]=hint_id; }
    }
    Theorem result;
    if (unit) {
      theory_require(target!=SIZE_MAX,"unit descent target");
      result=descend_unit(c,c->root,target,premise);
    } else result=contradiction(premise,collapse(c,c->root,environment),c->nodes[c->root].negative);
    return theory_scratch_return(mark,result);
  }
  /* Repeated unknown occurrences can straddle both branches. Falsify the
   * unit once, weaken the other facts, and close that additional assumption. */
  Symbol atom=atom_value(unit);
  Theorem mask=proof_app(signed_filter(unit>0),environment,atom);
  Symbol extended=get_thm(mask)->out;
  for (size_t i=0;i<c->literals.n;++i) {
    int64_t lit=c->literals.v[i]; if (!lit) continue;
    size_t k=key(lit); if (lift_epoch[k]==hint_id) continue;
    lifted[k]=lit==unit ? signed_block(mask) : signed_weaken(known_fact(lit),mask);
    lift_epoch[k]=hint_id;
  }
  Theorem false_clause=collapse(c,c->root,extended),true_clause=signed_weaken(premise,mask);
  Theorem zero=contradiction(true_clause,false_clause,c->nodes[c->root].negative);
  zero=sat_false_unfold(zero,mask);
  return theory_scratch_return(mark,signed_finish(environment,atom,unit<0,zero));
}
static Theorem opposites(int64_t lit) {
  size_t v=key(lit)/2;
  return signed_refute(known_fact(-((int64_t)v+1)),known_fact((int64_t)v+1));
}
static void learn_global(Clause *c) {
  for (size_t i=0;i<c->literals.n;++i) if (c->literals.v[i]==INT64_MIN) return;
  bool empty=true;
  for (size_t i=0;i<c->literals.n;++i) empty &= c->literals.v[i]==0;
  if (empty) {
    environment=cnf; environment_app=0;
    cnf_false=theory_keep(propagate(c,0));
  } else if (c->literals.n==1) {
    size_t k=key(-c->literals.v[0]);
    if (!global[k]) {
      environment=cnf; environment_app=0;
      global[k]=theory_retain(clause_premise(c));
    }
    if (global[k^1]) cnf_false=theory_keep(signed_refute(global[k|1],global[k&~(size_t)1]));
  }
}
/* If the first effective hint directly proves the proposed unit from global
 * facts, use the CNF itself as the environment. No negated-unit assumption is
 * needed. This read-only lookahead performs no kernel work; the ordinary hint
 * loop still validates every ID, including hints after the conclusion. */
static bool direct_binary_unit(Clause *c,Numbers hints) {
  int64_t target=c->literals.v[0];
  for (size_t i=0;i<hints.n;++i) {
    if (hints.v[i]<=0) return false;
    Clause *used=lookup((uint64_t)hints.v[i]);
    if (!used || !used->active || used==c) return false;
    bool satisfied=false;
    for (size_t j=0;j<used->literals.n;++j) {
      int64_t lit=used->literals.v[j];
      if (lit==INT64_MIN || (!constant_literal(lit) && known(-lit))) { satisfied=true; break; }
    }
    if (satisfied) continue;
    if (used->literals.n!=2) return false;
    bool found=false;
    for (unsigned j=0;j<2;++j) {
      int64_t lit=used->literals.v[j];
      if (lit==target && !known(lit)) found=true;
      else if (!known(lit)) return false;
    }
    return found;
  }
  return false;
}
static void rup_body(Reader *r, Clause *c, Numbers hints) {
  ScratchMark mark=theory_scratch_mark();
  theory_require(++round_id!=0,"RUP generation overflow");
  bool singleton=c->literals.n==1, empty=c->literals.n==0;
  bool direct=singleton && !cnf_false && direct_binary_unit(c,hints);
  Theorem env_app=(empty || direct) ? 0 : proof_app(signed_filter(!c->nodes[c->root].negative),cnf,c->symbol);
  environment_app=env_app;
  environment=(empty || direct) ? cnf : get_thm(env_app)->out;
  Theorem contradiction=0,direct_result=0;
  if (cnf_false && empty) contradiction=cnf_false;
  else if (cnf_false) {
    direct_result=signed_exfalso(cnf_false,c->symbol,c->nodes[c->root].negative);
  } else if (!direct) {
    if (!empty) assumptions(c,c->root,signed_block(env_app));
    for (size_t i=0;i<c->literals.n && !contradiction;++i)
      if (known(-c->literals.v[i])) contradiction=opposites(c->literals.v[i]);
  }
  for (size_t i=0;i<hints.n;++i) {
    if (hints.v[i]<0) fail(r,"RAT hints are not supported; expected positive RUP hints");
    Clause *used=lookup((uint64_t)hints.v[i]);
    if (!used || !used->active || used==c) fail(r,"unknown, deleted, or self-referencing hint");
    if (contradiction || direct_result) continue;
    int64_t unit=0; bool satisfied=false,multiple=false;
    for (size_t j=0;j<used->literals.n;++j) {
      int64_t lit=used->literals.v[j];
      if (lit==INT64_MIN || (!constant_literal(lit) && known(-lit))) { satisfied=true; break; }
      if (!known(lit)) {
        if (unit && unit!=lit) multiple=true;
        unit=lit;
      }
    }
    if (satisfied) { ++skipped_count; continue; } /* Already justified by a global/unit theorem. */
    if (multiple) fail(r,"hint is neither unit nor conflicting");
    Theorem result=propagate(used,unit);
    if (used->truth) ++global_hint_count;
    if (!unit) { ++conflict_count; contradiction=result; }
    else {
      ++unit_count;
      if (direct) {
        theory_require(unit==c->literals.v[0],"direct binary learned unit");
        direct_result=result;
        continue;
      }
      size_t k=key(-unit); local[k]=result; epoch[k]=round_id;
      if (known(unit)) contradiction=opposites(unit);
    }
    theory_collect_definitions(false);
  }
  if (!contradiction && !direct_result) fail(r,"RUP hints do not establish a contradiction");
  if (empty) {
    cnf_false=theory_keep(contradiction);
    theory_scratch_reset(mark);
    return;
  }
  Theorem learned;
  if (direct_result) learned=direct_result;
  else {
    Theorem zero=sat_false_unfold(contradiction,env_app);
    learned=signed_finish(cnf,c->symbol,c->nodes[c->root].negative,zero);
  }
  if (singleton) {
    size_t k=key(-c->literals.v[0]);
    if (!global[k]) global[k]=theory_retain(learned);
    learn_global(c); theory_scratch_reset(mark); return;
  }
  c->absorption=theory_retain(learned);
  ThmBody h=*get_thm(c->absorption);
  theory_require(h.out==cnf && h.f==signed_filter(c->nodes[c->root].negative) && h.x==cnf && h.y==c->symbol,"learned signed clause absorption");
  learn_global(c);
  theory_scratch_reset(mark);
}

#include "filter-backend.inc"

static void rup(Reader *r, Clause *c, Numbers hints) {
  proof_share_begin();
  if (filter_backend) { if(!fglobal_rup(r,c,hints)) frup(r,c,hints); }
  else rup_body(r,c,hints);
  proof_share_end();
}

bool sat_lrat_filters_enabled(void) {
  const char *value=getenv("MICROMATH_SAT_FILTERS");
  return !value || strcmp(value,"0")!=0;
}
void sat_lrat_begin(Symbol formula,size_t count,const Symbol *atoms) {
  theory_require(!table && !global,"LRAT session already active");
  theory_require(count<=SIZE_MAX/2 && count<=INT64_MAX,"SAT variable capacity");
  cnf=formula; nvars=count; variables=atoms;
  filter_backend=sat_lrat_filters_enabled();
  filter_optimized=filter_backend && !getenv("MICROMATH_FILTER_LEGACY");
  filter_embed=filter_optimized && (!getenv("MICROMATH_FILTER_EMBED_CNF") || strcmp(getenv("MICROMATH_FILTER_EMBED_CNF"),"0"));
  fsmall_policy_begin();
  filter_lifetimes=filter_optimized && !getenv("MICROMATH_FILTER_KEEP_PREPARATION");
  filter_lazy=filter_optimized && !getenv("MICROMATH_FILTER_NO_LAZY");
  if (filter_backend) {
    filter_cnf=NULL; /* Definitions must be created after proof recording begins. */
    filter_literals=alloc(2*nvars,sizeof(*filter_literals));
    filter_binary_cofactors=alloc(2*nvars,sizeof(*filter_binary_cofactors));
    filter_binary_orientations=alloc(2*nvars,sizeof(*filter_binary_orientations));
    filter_literal_prefixes=alloc(2*nvars,sizeof(*filter_literal_prefixes));
    filter_globals=alloc(2*nvars,sizeof(*filter_globals));
    filter_global_laws=alloc(2*nvars,sizeof(*filter_global_laws));
    filter_global_ids=alloc(2*nvars,sizeof(*filter_global_ids));
  }
  variable_roots=theory_roots(variables,nvars);
  cnf_roots=theory_roots(&cnf,1);
  global=alloc(2*nvars,sizeof(*global)); local=alloc(2*nvars,sizeof(*local));
  epoch=alloc(2*nvars,sizeof(*epoch)); lift_epoch=alloc(2*nvars,sizeof(*lift_epoch)); lifted=alloc(2*nvars,sizeof(*lifted));
}
void sat_lrat_declare(uint64_t id,const int64_t *lits,size_t count) {
  theory_require(!plan_attempted && (declared_inputs || !table_used) && id==table_used+1,"initial clause declaration order");
  declared_inputs=true;
  Clause *c=alloc(1,sizeof(*c));c->id=id;c->active=true;
  c->literals=(Numbers){.v=alloc(count,sizeof(*lits)),.n=count};
  if (count) memcpy(c->literals.v,lits,count*sizeof(*lits));
  for (size_t i=0;i<count;++i) if (!constant_literal(lits[i])) key(lits[i]);
  insert(c);
}
void sat_lrat_add(uint64_t id,const int64_t *lits,size_t count,Symbol symbol,Theorem premise,bool truth) {
  theory_require(declared_inputs ? plan_attempted && id<=initial_count && sat_lrat_needed(id) : !plan_attempted && id==table_used+1,"initial clause proof order");
  Numbers list={.v=alloc(count,sizeof(*lits)),.n=count};
  if(count) memcpy(list.v,lits,count*sizeof(*lits));
  ScratchMark mark=theory_scratch_mark();
  Clause *c;
  if (declared_inputs) {
    c=lookup(id);
    theory_require(c && !c->nodes && c->literals.n==count && (!count || !memcmp(c->literals.v,lits,count*sizeof(*lits))),"proof matches declared clause");
    free(c->literals.v);build_clause(c,list,symbol);
  } else c=new_clause(id,list,symbol);
  ThmBody h=*get_thm(premise);
  if (truth) {
    theory_require(h.out==boolean.True && h.f==symbol && h.x==X && h.y==Y,"global clause theorem");
    Theorem converted=c->conversion ? proof_trans(premise,c->conversion) : premise;
    if (c->nodes[c->root].negative) {
      Theorem absorption=signed_truth(cnf,converted);
      Theorem negation=sat_not(c->symbol);
      c->absorption=theory_retain(signed_negative_unit(absorption,negation));
    } else c->truth=theory_retain(converted);
  } else {
    theory_require(h.out==cnf && h.f==boolean.And && h.x==cnf && h.y==symbol,"initial clause absorption");
    Theorem converted=c->conversion ? proof_rewrite_arguments(premise,proof_refl(cnf),c->conversion) : premise;
    if (c->nodes[c->root].negative) converted=signed_negative_unit(converted,sat_not(c->symbol));
    c->absorption=theory_retain(converted);
  }
  c->conversion=0;
  learn_global(c);
  if (filter_backend && count==1 && !constant_literal(lits[0]))
    filter_global_ids[key(lits[0])]=c->id;
  theory_scratch_reset(mark);
}
static void release_clause(Clause *c) {
  if (c->pins) return;
  flazy_discard(c);
  fclause_free(c->filtered);c->filtered=NULL;
  theory_release(c->input_law); c->input_law=0;
  theory_release(c->absorption); c->absorption=0;
  theory_release(c->truth); c->truth=0;
  for (size_t i=0;c->nodes && i<c->used;++i) { signed_packing_release(&c->nodes[i].cache); theory_release(c->nodes[i].definition); }
  free(c->literals.v); c->literals=(Numbers){0}; free(c->nodes); c->nodes=NULL;
}

typedef struct {
  uint64_t id; bool deletion; Numbers literals,hints;
  off_t hint_position; size_t hint_line;
} LratStep;
/* Common parsing for the dependency scan and replay. Even discarded rows
 * must have valid syntax, vocabulary, and supported (positive RUP) hints. */
static bool read_step(Reader *r,LratStep *step,bool positions) {
  char *w=word(r); if (!w) return false;
  *step=(LratStep){0};
  int64_t id=integer(r,w); if (id<=0) fail(r,"invalid LRAT ID");
  step->id=(uint64_t)id;
  w=word(r); if (!w) fail(r,"incomplete LRAT line");
  if (!strcmp(w,"d")) { step->deletion=true; step->hints=numbers(r); return true; }
  int64_t first=integer(r,w);
  if (first) {
    step->literals=numbers(r); Numbers *a=&step->literals;
    theory_require(a->n<SIZE_MAX/sizeof(*a->v)-1,"LRAT literal count");
    int64_t *p=realloc(a->v,(a->n+1)*sizeof(*p)); theory_require(p!=NULL,"LRAT literal allocation");
    memmove(p+1,p,a->n*sizeof(*p)); p[0]=first; a->v=p; ++a->n;
  }
  for (size_t i=0;i<step->literals.n;++i) {
    int64_t lit=step->literals.v[i]; uint64_t v=(uint64_t)(lit<0 ? -lit : lit);
    if (v>nvars) fail(r,"fresh SAT variables are unsupported by RUP replay; regenerate CaDiCaL LRAT with --no-factor");
    key(lit);
  }
  if (positions) {
    off_t end=ftello(r->f);
    if (end<0) fail(r,"cannot locate LRAT hints");
    /* getline has read the whole current line. Its unconsumed suffix has
     * not yet been tokenized, so its length recovers the next byte offset. */
    step->hint_position=end-(off_t)strlen(r->cursor);
    step->hint_line=r->number;
  }
  step->hints=numbers(r);
  for (size_t i=0;i<step->hints.n;++i)
    if (step->hints.v[i]<0) fail(r,"RAT hints are not supported; expected positive RUP hints");
  return true;
}
static Clause *active_clause(Reader *r,int64_t id,bool deletion) {
  Clause *c=id>0 ? lookup((uint64_t)id) : NULL;
  if (!c || !c->active) fail(r,deletion ? "deleting unknown or deleted clause" : "unknown, deleted, or self-referencing hint");
  return c;
}
/* This is a clause-level plan, independent of kernel recording. Monotone
 * addition IDs let one reverse traversal mark all ancestors of the target.
 * Store only offsets and marks per clause; reread needed hint lists from disk.
 * Learned units are also roots: replay may use their global certificates
 * without an explicit LRAT hint. Only the first unit of each polarity matters.
 * Nonseekable input retains the original one-pass behavior. */
static bool plan_dependencies(FILE *file,const char *path,uint64_t initial) {
  off_t start=ftello(file);
  if (start<0) { clearerr(file); return false; }
  Reader r={.path=path,.f=file}; LratStep step;
  uint64_t last=initial; Clause *target=NULL;
  bool *units=alloc(2*nvars,sizeof(*units));
  for (size_t i=0;i<2*nvars;++i) units[i]=global[i]!=0;
  if (declared_inputs) for (uint64_t id=1;id<=initial;++id) {
    Clause *c=lookup(id);bool empty=true,tautology=false;
    for (size_t j=0;j<c->literals.n;++j) { empty &= c->literals.v[j]==0;tautology |= c->literals.v[j]==INT64_MIN; }
    if (empty) c->needed=true;
    else if (!tautology && c->literals.n==1) {
      size_t k=key(-c->literals.v[0]);
      if (!units[k]) { c->needed=true;units[k]=true; }
    }
  }
  while (read_step(&r,&step,true)) {
    if (step.deletion) {
      for (size_t i=0;i<step.hints.n;++i) active_clause(&r,step.hints.v[i],true)->active=false;
    } else {
      if (step.id<=last) fail(&r,"addition IDs must increase");
      /* Validate before insertion, rejecting forward and self references. */
      for (size_t i=0;i<step.hints.n;++i) active_clause(&r,step.hints.v[i],false);
      Clause *c=alloc(1,sizeof(*c)); c->id=step.id; c->active=true;
      c->hint_position=step.hint_position; c->hint_line=step.hint_line; insert(c);
      if (!target && !step.literals.n) target=c;
      if (!target && step.literals.n==1) {
        size_t k=key(-step.literals.v[0]);
        if (!units[k]) { c->needed=true; units[k]=true; }
      }
      last=step.id;
    }
    free(step.literals.v); free(step.hints.v);
  }
  free(units);
  if (target) target->needed=true;
  for (Clause *c=all_clauses;c && c->id>initial;c=c->next) {
    /* Traces may finish with opposing units instead of an explicit empty
     * clause. Preserve the existing replay in that case. */
    if (!target) c->needed=true;
    if (!c->needed) continue;
    if (fseeko(file,c->hint_position,SEEK_SET)) fail(&r,"cannot seek to LRAT hints");
    r.cursor=NULL; r.number=c->hint_line-1;
    Numbers hints=numbers(&r);
    for (size_t i=0;i<hints.n;++i) {
      Clause *parent=lookup((uint64_t)hints.v[i]);
      theory_require(parent && parent->id<c->id,"RUP dependency order"); parent->needed=true;
    }
    free(hints.v);
  }
  for (Clause *c=all_clauses;c;c=c->next) c->active=c->id<=initial;
  if (fseeko(file,start,SEEK_SET)) fail(&r,"cannot rewind LRAT input");
  free(r.line); return true;
}
#include "lrat-goals.inc"
bool sat_lrat_plan(FILE *file,const char *path) {
  theory_require(!plan_attempted,"single LRAT dependency plan");
  initial_count=table_used;planned_file=file;plan_attempted=true;
  dependencies_planned=plan_dependencies(file,path,initial_count);
  if(filter_optimized && dependencies_planned)goals_planned=plan_goals(file,path,initial_count);
  return dependencies_planned;
}
bool sat_lrat_needed(uint64_t id) {
  theory_require(plan_attempted && id && id<=initial_count,"planned initial clause");
  return !dependencies_planned || lookup(id)->needed;
}
Theorem sat_lrat_replay(FILE *file,const char *path) {
  if (!plan_attempted) sat_lrat_plan(file,path);
  theory_require(file==planned_file,"replay planned LRAT input");
  if (declared_inputs) for (uint64_t id=1;id<=initial_count;++id)
    theory_require(!sat_lrat_needed(id) || lookup(id)->nodes,"needed input clause has a proof");
  uint64_t setup_end=record_proof_input_steps(), last_id=initial_count;
  bool planned=dependencies_planned;
  Reader lrat={.path=path,.f=file}; LratStep step;
  while (read_step(&lrat,&step,false)) {
    if (step.deletion) {
      for (size_t i=0;i<step.hints.n;++i) {
        Clause *c=active_clause(&lrat,step.hints.v[i],true);
        c->active=false; ++deletions;
        release_clause(c);
      }
      free(step.hints.v); theory_collect_definitions(false);
      theory_report_slots("rup-delete",step.id); continue;
    }
    if (step.id<=last_id) fail(&lrat,"addition IDs must increase");
    Clause *c=planned ? lookup(step.id) : NULL;
    last_id=step.id; replay_row=step.id;
    if (planned) {
      theory_require(c && !c->active,"planned LRAT addition"); c->active=true;
      if (!c->needed) { free(step.literals.v); free(step.hints.v); ++unused_additions; continue; }
      if (filter_backend) c->literals=step.literals;
      else build_clause(c,step.literals,0);
    } else if (filter_backend) {
      c=alloc(1,sizeof(*c));c->id=step.id;c->active=true;c->literals=step.literals;insert(c);
    } else c=new_clause(step.id,step.literals,0);
    if (!flazy_defer(&lrat,c,&step.hints)) rup(&lrat,c,step.hints);
    if (filter_lifetimes && goals_planned) {
      for (size_t i=0;i<step.hints.n;++i)
        fretire_clause(lookup(step.hints.v[i]),c->id);
      fretire_clause(c,c->id);
    }
    free(step.hints.v); ++additions;
    theory_collect_definitions(false);
    theory_report_slots("rup-clause",c->id);
  }
  if (!(cnf_false || (filter_backend && filter_false))) fail(&lrat,"no empty clause or global contradiction was proved");
  free(lrat.line);
  if(filter_backend && !cnf_false) cnf_false=theory_retain(ffinish());
  rup_steps=record_proof_input_steps()-setup_end;
  return cnf_false;

}
SatLratStats sat_lrat_stats(void) {
  return (SatLratStats){.additions=additions,.deletions=deletions,.unit_hints=unit_count,
    .unused_additions=unused_additions,
    .conflicts=conflict_count,.redundant_hints=skipped_count,.global_clause_hints=global_hint_count,
    .kernel_steps=rup_steps,.or_nodes=join_count,.or_steps=join_steps};
}
void sat_lrat_end(void) {
  /* Teardown releases all records together, without walking recipe edges. */
  for (Clause *c=all_clauses;c;c=c->next) {
    free(c->deferred.v); c->deferred=(Numbers){0}; c->pins=0;
  }
  while (all_clauses) { Clause *c=all_clauses; all_clauses=c->next; release_clause(c); free(c->goal_bits); free(c); }
  for (size_t i=0;i<2*nvars;++i) theory_release(global[i]);
  theory_roots_end(variable_roots); theory_roots_end(cnf_roots);
  free(table); table=NULL; table_size=table_used=0;
  free(global); global=NULL; free(local); free(epoch); free(lift_epoch); free(lifted);
  if (filter_backend) {
    finput_end();
    flazy_end();
    fprogram_end();
    fsmall_end();
    fsmall_policy_end();
    for(unsigned i=0;i<EMBED_LAW_COUNT;++i){theory_release(embed_templates[i]);embed_templates[i]=0;}
    if (getenv("MICROMATH_FILTER_PROFILE"))
      fprintf(stderr,"Filter applications %llu: %llu kernel steps; orientation preparation %llu; assumptions %llu\n",
        (unsigned long long)filter_hot_uses,(unsigned long long)filter_hot_steps,
        (unsigned long long)filter_orientation_steps,(unsigned long long)filter_assumption_steps);
    if(getenv("MICROMATH_FILTER_PROFILE"))fprintf(stderr,"Filter replay tree %llu; assumptions %llu; orientations %llu; propagation %llu; other %llu\n",
      (unsigned long long)filter_replay_tree,(unsigned long long)filter_assumption_steps,
      (unsigned long long)filter_replay_orientation,(unsigned long long)filter_replay_hot,(unsigned long long)filter_replay_other);
    filter_replay_tree=filter_replay_orientation=filter_replay_hot=filter_replay_other=0;
    filter_hot_steps=filter_hot_uses=filter_orientation_steps=filter_assumption_steps=filter_materialization_steps=0;
    for (size_t i=0;i<2*nvars;++i) { theory_release(filter_global_laws[i]); fdrop(filter_literal_prefixes[i]);fdrop(filter_binary_cofactors[i]);fdrop(filter_binary_orientations[i]);fdrop(filter_literals[i]); fclause_free(filter_globals[i]); }
    free(filter_literal_prefixes);filter_literal_prefixes=NULL;
    free(filter_binary_cofactors);filter_binary_cofactors=NULL;
    free(filter_binary_orientations);filter_binary_orientations=NULL;
    free(filter_literals); free(filter_globals); free(filter_global_ids); free(filter_global_laws); fdrop(filter_cnf); theory_release(filter_false);
    if(getenv("MICROMATH_FILTER_PROFILE"))fprintf(stderr,"Filter certificate cache hits %llu; misses %llu; capacity %u\n",
      (unsigned long long)filter_certificate_hits,(unsigned long long)filter_certificate_misses,FILTER_CERTIFICATE_CACHE);
    for(size_t i=0;i<FILTER_CERTIFICATE_CACHE;++i)fcertificate_clear(&filter_certificates[i]);
    filter_certificate_hits=filter_certificate_misses=0;
    theory_release(filter_compose_template);filter_compose_template=0;
    theory_release(filter_idempotence_template);filter_idempotence_template=0;
    theory_release(filter_mask_right_template);filter_mask_right_template=0;
    theory_release(filter_exchange_template);filter_exchange_template=0;
    theory_release(filter_pair_template);filter_pair_template=0;
    theory_release(filter_opposites_template);filter_opposites_template=0;
    theory_release(filter_or_left_identity_template);filter_or_left_identity_template=0;
    theory_release(filter_or_identity_template);filter_or_identity_template=0;
    theory_release(filter_diff_zero);filter_diff_zero=0;
    filter_carry_first=filter_carry_second=filter_carry_inner=0;
    flaw_end();
    theory_release(filter_split_templates[0]);theory_release(filter_split_templates[1]);
    filter_split_templates[0]=filter_split_templates[1]=0;
    boolean_lemma_release(filter_split_lemmas[0]);boolean_lemma_release(filter_split_lemmas[1]);
    boolean_lemma_release(filter_idempotent_lemma);
    filter_split_lemmas[0]=filter_split_lemmas[1]=filter_idempotent_lemma=NULL;
    filter_false=0; filter_cnf=NULL; filter_backend=false;
  }
  signed_end();
  cnf_false=round_id=hint_id=0;
  additions=deletions=rup_steps=unused_additions=0;
  declared_inputs=plan_attempted=dependencies_planned=false;initial_count=0;planned_file=NULL;
  goals_planned=filter_optimized=filter_lifetimes=filter_lazy=filter_embed=false; replay_row=0;
  join_count=join_steps=unit_count=conflict_count=skipped_count=global_hint_count=0;
}
