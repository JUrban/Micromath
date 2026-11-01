#define _POSIX_C_SOURCE 200809L
#include "cli-file.h"
#include "proof-file.h"
#include <ctype.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "setup.h"
#include "prover.h"
#include "encoding.h"
#include "proving-clauses.h"
#include "equality.h"
#include "proof-recipes.h"
#include "record-proof.h"

#include "text.h"

typedef struct { Symbol symbol; Theorem definition; size_t left,right,index; SatOrCache cache; } Node;
typedef struct Clause {
  uint64_t id; Symbol symbol; Theorem absorption;
  char name[32];
  Numbers literals; Node *nodes; size_t used,root;
  bool active; struct Clause *next;
} Clause;
typedef struct { uint64_t id; Clause *clause; } Bucket;
static Bucket *table; static size_t table_size,table_used;
static Clause *all_clauses;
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
static Symbol *variables,*negatives;
static Theorem *global,*local;
static size_t *epoch,*lift_epoch;
static Theorem *lifted;
static size_t round_id,hint_id;
static Symbol cnf,environment,negated_clause;
static Theorem cnf_false;
static uint64_t join_count,join_steps,unit_count,conflict_count,skipped_count;
static size_t key(int64_t lit) {
  uint64_t v=(uint64_t)(lit<0 ? -lit : lit);
  theory_require(v && v<=nvars,"literal outside snapshot variables");
  return 2*((size_t)v-1)+(lit<0);
}
static Symbol literal(int64_t lit) {
  size_t k=key(lit), v=k/2;
  if (!(k&1)) return variables[v];
  if (!negatives[v]) negatives[v]=get_thm(sat_not(variables[v]))->out;
  return negatives[v];
}
static Symbol fresh(Symbol f, Symbol x, Symbol y, Theorem *definition, const char *name) {
  *definition=theory_reserve(1);
  Symbol s=new_node_def(f,x,y,*definition);
  theory_require(s!=0,"learned clause definition"); theory_import_node(s,name,*definition); return s;
}
static size_t node(Clause *c, Symbol symbol, Theorem d, size_t left, size_t right, size_t index) {
  size_t i=c->used++; c->nodes[i]=(Node){.symbol=symbol,.definition=d,.left=left,.right=right,.index=index}; return i;
}
static size_t build_tree(Clause *c, size_t first, size_t count, bool root, Symbol loaded, bool existing) {
  if (count<2) {
    Symbol value=count ? literal(c->literals.v[first]) : boolean.False;
    size_t leaf;
    if (existing) {
      ThmBody h=*get_thm(theory_node(loaded).definition);
      if (root) {
        theory_require(h.f==X && h.x==h.y,"snapshot unit/empty alias");
        leaf=build_tree(c,first,count,false,h.x,true);
        return node(c,loaded,theory_node(loaded).definition,leaf,SIZE_MAX,SIZE_MAX);
      }
      if (count && c->literals.v[first]<0) {
        Symbol v=variables[key(c->literals.v[first])/2];
        theory_require(h.f==boolean.Not && h.x==v && h.y==v,"snapshot negative literal matches snapshot");
      } else theory_require(loaded==value,"snapshot literal matches snapshot");
      value=loaded;
    }
    leaf=node(c,value,0,SIZE_MAX,SIZE_MAX,count ? first : SIZE_MAX);
    if (!root) return leaf;
    Theorem d; Symbol s=fresh(X,value,value,&d,c->name);
    return node(c,s,d,leaf,SIZE_MAX,SIZE_MAX);
  }
  size_t left=count/2+count%2;
  ThmBody h={0}; Theorem d=0;
  if (existing) { d=theory_node(loaded).definition; h=*get_thm(d); theory_require(h.f==boolean.Or,"snapshot balanced OR node"); }
  size_t a=build_tree(c,first,left,false,existing ? h.x : 0,existing);
  size_t b=build_tree(c,first+left,count-left,false,existing ? h.y : 0,existing);
  Symbol s=existing ? loaded : fresh(boolean.Or,c->nodes[a].symbol,c->nodes[b].symbol,&d,root ? c->name : NULL);
  return node(c,s,d,a,b,SIZE_MAX);
}
static Clause *new_clause(uint64_t id, Numbers list, Symbol loaded) {
  Clause *c=alloc(1,sizeof(*c)); c->id=id; c->literals=list; c->active=true;
  snprintf(c->name,sizeof(c->name),"cl%" PRIu64,id);
  theory_require(list.n<=(SIZE_MAX-3)/2,"clause tree capacity");
  c->nodes=alloc(2*list.n+3,sizeof(*c->nodes));
  c->root=build_tree(c,0,list.n,true,loaded,loaded!=0); c->symbol=c->nodes[c->root].symbol;
  insert(c); return c;
}
static bool known(int64_t lit) { size_t k=key(lit); return epoch[k]==round_id || global[k]; }
static Theorem known_fact(int64_t lit) {
  size_t k=key(lit);
  if (epoch[k]!=round_id) {
    theory_require(global[k]!=0,"missing unit propagation premise");
    local[k]=sat_false_weaken(global[k],negated_clause); epoch[k]=round_id;
    /* and(cnf,true) is normalized to cnf for the empty learned clause. */
    ThmBody h=*get_thm(local[k]);
    theory_require(h.x==environment,"global literal weakening mask");
  }
  return local[k];
}
static Theorem canonical_fact(Theorem fact, Symbol actual, int64_t lit) {
  Symbol canonical=literal(lit);
  if (actual==canonical) return fact;
  Theorem eq=proof_equation(theory_node(actual).definition);
  theory_require(get_thm(eq)->f==canonical,"canonical literal identity");
  return proof_rewrite_arguments(fact,proof_refl(environment),eq);
}
static void assumptions(Clause *c, size_t i, Theorem fact) {
  Node n=c->nodes[i];
  if (n.left==SIZE_MAX) {
    if (n.index!=SIZE_MAX) {
      int64_t lit=c->literals.v[n.index]; size_t k=key(lit);
      if (epoch[k]!=round_id) { local[k]=canonical_fact(fact,n.symbol,lit); epoch[k]=round_id; }
    }
  } else if (n.right==SIZE_MAX) {
    Theorem eq=proof_equation(n.definition);
    assumptions(c,n.left,proof_rewrite_arguments(fact,proof_refl(environment),eq));
  } else {
    assumptions(c,n.left,sat_false_split(n.definition,fact,false));
    assumptions(c,n.right,sat_false_split(n.definition,fact,true));
  }
}
static Theorem collapse(Clause *c, size_t i, Symbol mask) {
  ScratchMark mark=theory_scratch_mark(); Node n=c->nodes[i]; Theorem result;
  if (n.left==SIZE_MAX) {
    if (n.index==SIZE_MAX) result=sat_and(mask,boolean.False);
    else {
      int64_t lit=c->literals.v[n.index]; size_t k=key(lit);
      theory_require(lift_epoch[k]==hint_id,"prepared leaf fact"); result=lifted[k];
      if (n.symbol!=literal(lit)) result=sat_false_alias(result,theory_node(n.symbol).definition);
    }
  } else if (n.right==SIZE_MAX) result=sat_false_alias(collapse(c,n.left,mask),n.definition);
  else {
    Theorem left=collapse(c,n.left,mask), right=collapse(c,n.right,mask);
    uint64_t start=record_proof_input_steps();
    result=sat_false_or_cached(n.definition,left,right,&c->nodes[i].cache);
    join_steps+=record_proof_input_steps()-start; ++join_count;
  }
  return theory_scratch_return(mark,result);
}
/* Returns false=environment or false=And(environment,!unit). All products
 * distributed below have exactly the same opaque mask. */
static Theorem propagate(Clause *c, int64_t unit) {
  for (size_t i=0;i<c->literals.n;++i) if (c->literals.v[i]!=unit) known_fact(c->literals.v[i]);
  ScratchMark mark=theory_scratch_mark();
  Symbol extra=unit ? literal(-unit) : boolean.True;
  Theorem mask_app=unit ? sat_and(environment,extra) : 0;
  Symbol mask=unit ? get_thm(mask_app)->out : environment;
  theory_require(++hint_id!=0,"hint generation overflow");
  for (size_t i=0;i<c->literals.n;++i) {
    int64_t lit=c->literals.v[i]; size_t k=key(lit);
    if (lift_epoch[k]==hint_id) continue;
    lifted[k]=lit==unit ? sat_block(environment,literal(unit),true) :
      unit ? sat_false_weaken(known_fact(lit),extra) : known_fact(lit);
    lift_epoch[k]=hint_id;
    ThmBody h=*get_thm(lifted[k]);
    theory_require(h.out==boolean.False && h.f==boolean.And && h.x==mask && h.y==literal(lit),"unit leaf equation");
  }
  Theorem falsity=collapse(c,c->root,mask);
  Theorem absorb=sat_absorb_weaken(c->absorption,negated_clause);
  if (unit) absorb=sat_absorb_weaken(absorb,extra);
  Theorem r=sat_false_collapse(falsity,absorb);
  if (unit) r=sat_false_unfold(r,mask_app);
  if (unit) ++unit_count; else ++conflict_count;
  return theory_scratch_return(mark,r);
}
static Theorem opposites(int64_t lit) {
  size_t v=key(lit)/2;
  return sat_opposites(known_fact((int64_t)v+1),known_fact(-((int64_t)v+1)),variables[v]);
}
static Theorem unit_global(Clause *c) {
  int64_t lit=c->literals.v[0];
  Theorem block=sat_block(cnf,c->symbol,false);
  Theorem eq=proof_equation(c->absorption);
  Theorem r=proof_rewrite_arguments(block,proof_symm(eq),proof_refl(literal(-lit)));
  ThmBody h=*get_thm(r);
  theory_require(h.out==boolean.False && h.f==boolean.And && h.x==cnf && h.y==literal(-lit),"global literal equation");
  return r;
}
static void learn_global(Clause *c) {
  if (!c->literals.n) {
    Theorem alias=proof_equation(c->nodes[c->root].definition);
    Theorem fact=proof_rewrite_arguments(c->absorption,proof_refl(cnf),alias);
    cnf_false=theory_keep(sat_false_collapse(sat_and(cnf,boolean.False),fact));
  } else if (c->literals.n==1) {
    size_t k=key(-c->literals.v[0]);
    if (!global[k]) global[k]=theory_keep(unit_global(c));
    if (global[k^1]) cnf_false=theory_keep(sat_opposites(global[k&~(size_t)1],global[k|1],variables[k/2]));
  }
}
static void rup(Reader *r, Clause *c, Numbers hints) {
  ScratchMark mark=theory_scratch_mark();
  theory_require(++round_id!=0,"RUP generation overflow");
  Theorem neg=sat_not(c->symbol); negated_clause=get_thm(neg)->out;
  Theorem env_app=sat_and(cnf,negated_clause); environment=get_thm(env_app)->out;
  Theorem contradiction=0;
  if (cnf_false) {
    Theorem z=sat_and(boolean.False,negated_clause);
    z=proof_rewrite_arguments(z,cnf_false,proof_refl(negated_clause));
    contradiction=proof_trans(proof_equation(z),proof_symm(proof_equation(env_app)));
  } else {
    assumptions(c,c->root,sat_block(cnf,c->symbol,true));
    for (size_t i=0;i<c->literals.n && !contradiction;++i)
      if (known(-c->literals.v[i])) contradiction=opposites(c->literals.v[i]);
  }
  for (size_t i=0;i<hints.n;++i) {
    if (hints.v[i]<0) fail(r,"RAT hints are not supported; expected positive RUP hints");
    Clause *used=lookup((uint64_t)hints.v[i]);
    if (!used || !used->active || used==c) fail(r,"unknown, deleted, or self-referencing hint");
    if (contradiction) continue;
    int64_t unit=0; bool satisfied=false,multiple=false;
    for (size_t j=0;j<used->literals.n;++j) {
      int64_t lit=used->literals.v[j];
      if (known(-lit)) { satisfied=true; break; }
      if (!known(lit)) {
        if (unit && unit!=lit) multiple=true;
        unit=lit;
      }
    }
    if (satisfied) { ++skipped_count; continue; } /* Already justified by a global/unit theorem. */
    if (multiple) fail(r,"hint is neither unit nor conflicting");
    Theorem result=propagate(used,unit);
    if (!unit) contradiction=result;
    else {
      size_t k=key(-unit); local[k]=result; epoch[k]=round_id;
      if (known(unit)) contradiction=opposites(unit);
    }
  }
  if (!contradiction) fail(r,"RUP hints do not establish a contradiction");
  Theorem false_complement=sat_false_unfold(contradiction,env_app);
  Theorem learned=sat_finish(cnf,c->symbol,false_complement);
  if (get_thm(learned)->out!=cnf && environment==cnf) {
    learned=proof_as_application(proof_trans(proof_symm(contradiction),proof_equation(learned)),
                                  boolean.And,cnf,c->symbol);
  }
  c->absorption=theory_keep(learned);
  ThmBody h=*get_thm(c->absorption);
  if (h.out!=cnf || h.f!=boolean.And || h.x!=cnf || h.y!=c->symbol) {
    fprintf(stderr,"clause %" PRIu64 ": expected %" PRIu64 "=And(%" PRIu64 ",%" PRIu64 "), got %" PRIu64 "=%" PRIu64 "(%" PRIu64 ",%" PRIu64 ")\n",c->id,cnf,cnf,c->symbol,h.out,h.f,h.x,h.y);
  }
  theory_require(h.out==cnf && h.f==boolean.And && h.x==cnf && h.y==c->symbol,"learned clause absorption");
  learn_global(c);
  theory_scratch_reset(mark);
}

int main(int argc, char **argv) {
  bool raw=argc==5 && !strcmp(argv[4],"--raw");
  if ((argc!=4 && !raw)) {
    fputs("Usage: sat/prove-lrat CHALLENGE.umd INPUT.lrat SOLUTION.ump[.zst] [--raw]\n",stderr); return EXIT_FAILURE;
  }
  SatClauses s; sat_prover_load(argv[1],&s); cnf=s.cnf;
  SatEncoding encoding;
  const char *error;
  bool decoded = sat_encoding_read(&s, &encoding, &error);
  theory_require(decoded, error);
  nvars=encoding.nvars; variables=encoding.variables;
  negatives=alloc(nvars,sizeof(*negatives));
  Reader lrat={.path=argv[2]};
  lrat.f=cli_fopen(lrat.path,"rb");
  if (!lrat.f) return EXIT_FAILURE;
  char *w;
  global=alloc(2*nvars,sizeof(*global)); local=alloc(2*nvars,sizeof(*local));
  epoch=alloc(2*nvars,sizeof(*epoch)); lift_epoch=alloc(2*nvars,sizeof(*lift_epoch)); lifted=alloc(2*nvars,sizeof(*lifted));
  ProofFile proof_file;
  FILE *output=proof_file_open(&proof_file,argv[3],true); if (!output) return EXIT_FAILURE;
  theory_require(raw ? record_proof_begin_raw(output) : record_proof_begin(output),"record RUP proof");
  axioms_prove_bool_metadata();
  proof_recipes_begin_boolean(64);
  sat_equality_prepare();
  uint64_t prepared=record_proof_input_steps();
  Theorem *initial=alloc(s.count,sizeof(*initial)); sat_prove_clauses(&s,initial);
  uint64_t initial_steps=record_proof_input_steps()-prepared;
  for (size_t i=0;i<s.count;++i) {
    Numbers lits={.v=encoding.clauses[i].literals,.n=encoding.clauses[i].count};
    encoding.clauses[i].literals=NULL; /* Clause takes ownership. */
    Clause *c=new_clause(i+1,lits,s.clauses[i]); c->absorption=initial[i];
    ScratchMark mark=theory_scratch_mark(); learn_global(c); theory_scratch_reset(mark);
  }
  uint64_t setup_end=record_proof_input_steps(), last_id=s.count, additions=0,deletions=0;
  while ((w=word(&lrat))) {
    int64_t id=integer(&lrat,w); if (id<=0) fail(&lrat,"invalid LRAT ID");
    w=word(&lrat); if (!w) fail(&lrat,"incomplete LRAT line");
    if (!strcmp(w,"d")) {
      Numbers ids=numbers(&lrat);
      for (size_t i=0;i<ids.n;++i) {
        Clause *c=ids.v[i]>0 ? lookup((uint64_t)ids.v[i]) : NULL;
        if (!c || !c->active) fail(&lrat,"deleting unknown or deleted clause");
        c->active=false; ++deletions;
        free(c->literals.v); c->literals=(Numbers){0}; free(c->nodes); c->nodes=NULL;
      }
      free(ids.v); continue;
    }
    if ((uint64_t)id<=last_id) fail(&lrat,"addition IDs must increase");
    /* The first literal was already read to distinguish a deletion. */
    Numbers lits={0}; int64_t first=integer(&lrat,w);
    if (first) {
      lits=numbers(&lrat);
      theory_require(lits.n<SIZE_MAX/sizeof(*lits.v)-1,"LRAT literal count");
      int64_t *p=realloc(lits.v,(lits.n+1)*sizeof(*p)); theory_require(p!=NULL,"LRAT literal allocation");
      memmove(p+1,p,lits.n*sizeof(*p)); p[0]=first; lits.v=p; ++lits.n;
    }
    for (size_t i=0;i<lits.n;++i) key(lits.v[i]);
    Numbers hints=numbers(&lrat);
    Clause *c=new_clause((uint64_t)id,lits,0);
    rup(&lrat,c,hints); free(hints.v); last_id=(uint64_t)id; ++additions;
  }
  if (!cnf_false) fail(&lrat,"no empty clause or global contradiction was proved");
  uint64_t rup_steps=record_proof_input_steps()-setup_end;
  Symbol challenge; theory_require(theorem_metadata_symbol(&s.metadata,"challenge",&challenge),"challenge name");
  Theorem conclusion=proof_rewrite_arguments(sat_not(boolean.False),cnf_false,cnf_false);
  Theorem result=theory_scratch_reserve(1), c=proof_refl(cnf);
  theory_require(rule_substitute2(s.definitions[challenge],c,c,conclusion,result),"final SAT challenge equality");
  theory_require(get_thm(result)->out==boolean.True && get_thm(result)->f==challenge &&
    get_thm(result)->x==X && get_thm(result)->y==Y,"SAT final theorem");
  proof_recipes_end();
  bool finished = record_proof_end();
  bool closed = proof_file_close(&proof_file);
  theory_require(finished && closed,"finish solution proof");
  fprintf(stderr,"RUP additions %" PRIu64 ", deletions %" PRIu64 ", unit hints %" PRIu64 ", conflicts %" PRIu64 ", redundant hints %" PRIu64 "\n",additions,deletions,unit_count,conflict_count,skipped_count);
  fprintf(stderr,"Preparation %" PRIu64 ", initial clause proofs %" PRIu64 ", initial clause import/global facts %" PRIu64 ", RUP %" PRIu64 " kernel calls\n",prepared,initial_steps,setup_end-prepared-initial_steps,rup_steps);
  fprintf(stderr,"Fused OR nodes %" PRIu64 ": %" PRIu64 " calls; exported %" PRIu64 " of %" PRIu64 " kernel steps\n",join_count,join_steps,record_proof_steps(),record_proof_input_steps());
  fclose(lrat.f); free(lrat.line);
  while (all_clauses) { Clause *c=all_clauses; all_clauses=c->next; free(c->literals.v); free(c->nodes); free(c); }
  free(table); sat_encoding_free(&encoding); free(negatives); free(global); free(local); free(epoch); free(lift_epoch); free(lifted); free(initial);
  sat_clauses_free(&s); return 0;
}
