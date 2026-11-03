#define _POSIX_C_SOURCE 200809L
#include "lrat.h"
#include "equality.h"
#include "record-proof.h"
#include "proof-cache.h"
#include "text.h"

typedef struct { Symbol symbol; Theorem definition; size_t left,right,index; SatOrCache cache; } Node;
typedef struct Clause {
  uint64_t id; Symbol symbol; Theorem absorption,truth;
  char name[32];
  Numbers literals; Node *nodes; size_t used,root;
  /* Dependency pass: hints stay in the input file, not in a retained DAG. */
  off_t hint_position; size_t hint_line; bool needed;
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
static const Symbol *variables;
static Symbol *negatives;
static Theorem *global,*local;
static size_t *epoch,*lift_epoch;
static Theorem *lifted;
static size_t round_id,hint_id;
static Symbol cnf,environment,negated_clause;
static TheoryRoots *variable_roots,*negative_roots,*cnf_roots;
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
static Symbol literal(int64_t lit) {
  if (constant_literal(lit)) return lit ? boolean.True : boolean.False;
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
      if (count && !constant_literal(c->literals.v[first]) && c->literals.v[first]<0) {
        Symbol v=variables[key(c->literals.v[first])/2];
        theory_require(h.f==boolean.Not && h.x==v && h.y==v,"snapshot negative literal matches snapshot");
      } else theory_require(loaded==value,"snapshot literal matches snapshot");
      value=loaded;
    }
    leaf=node(c,value,0,SIZE_MAX,SIZE_MAX,count ? first : SIZE_MAX);
    /* Imported root aliases were handled above. Learned units/empty clauses
     * use the literal/False itself: no wrapper definition is needed. */
    return leaf;
  }
  size_t left=count/2+count%2;
  ThmBody h={0}; Theorem d=0;
  if (existing) { d=theory_node(loaded).definition; h=*get_thm(d); theory_require(h.f==boolean.Or,"snapshot balanced OR node"); }
  size_t a=build_tree(c,first,left,false,existing ? h.x : 0,existing);
  size_t b=build_tree(c,first+left,count-left,false,existing ? h.y : 0,existing);
  Symbol s=existing ? loaded : fresh(boolean.Or,c->nodes[a].symbol,c->nodes[b].symbol,&d,root ? c->name : NULL);
  return node(c,s,d,a,b,SIZE_MAX);
}
static void build_clause(Clause *c, Numbers list, Symbol loaded) {
  c->literals=list;
  snprintf(c->name,sizeof(c->name),"cl%" PRIu64,c->id);
  theory_require(list.n<=(SIZE_MAX-3)/2,"clause tree capacity");
  c->nodes=alloc(2*list.n+3,sizeof(*c->nodes));
  c->root=build_tree(c,0,list.n,true,loaded,loaded!=0); c->symbol=c->nodes[c->root].symbol;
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
  if (lit==0) return sat_and(environment,boolean.False);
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
    Theorem children=sat_false_split_both(n.definition,fact);
    assumptions(c,n.left,children);
    assumptions(c,n.right,children+1);
  }
}
static Theorem collapse(Clause *c, size_t i, Symbol mask) {
  ScratchMark mark=theory_scratch_mark(); Node n=c->nodes[i]; Theorem result;
  if (n.left==SIZE_MAX) {
    if (n.index==SIZE_MAX || c->literals.v[n.index]==0) result=sat_and(mask,boolean.False);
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
/* A unique remaining literal selects a path through the OR tree. Falsify
 * each sibling under the original environment, then retain the selected
 * branch using the binary lemma. The disjoint siblings are visited once. */
static Theorem descend_unit(Clause *c,size_t i,size_t target,Theorem premise) {
  ScratchMark mark=theory_scratch_mark();
  Node n=c->nodes[i];
  theory_require(n.left!=SIZE_MAX && n.right!=SIZE_MAX,"unit descent OR node");
  /* Nodes are stored in postorder, with the whole left subtree preceding
   * the right subtree. target is the selected leaf's node index. */
  bool right=target>n.left;
  size_t selected=right ? n.right : n.left, sibling=right ? n.left : n.right;
  Theorem known=collapse(c,sibling,environment);
  Theorem result=sat_unit_binary(n.definition,known,premise,right,&c->nodes[i].cache);
  if (selected!=target) {
    Theorem absorption=sat_finish(environment,c->nodes[selected].symbol,result);
    result=descend_unit(c,selected,target,absorption);
  }
  return theory_scratch_return(mark,result);
}
/* Returns false=environment or false=And(environment,!unit). All products
 * distributed below have exactly the same opaque mask. */
static Theorem propagate(Clause *c, int64_t unit) {
  /* Materialize cached global facts outside the temporary hint frame.
   * False is already known and has no cache entry to retain. */
  size_t occurrences=0;
  for (size_t i=0;i<c->literals.n;++i) {
    if (c->literals.v[i]==unit) ++occurrences;
    else if (c->literals.v[i]) known_fact(c->literals.v[i]);
  }
  ScratchMark mark=theory_scratch_mark();
  if (c->literals.n==2) {
    Node root=c->nodes[c->root];
    Theorem premise=c->truth ? c->truth : sat_absorb_weaken(c->absorption,negated_clause);
    if (!unit) {
      Theorem facts[2];
      size_t children[]={root.left,root.right};
      for (unsigned i=0;i<2;++i) {
        int64_t lit=c->literals.v[i]; Node leaf=c->nodes[children[i]];
        facts[i]=known_fact(lit);
        if (leaf.symbol!=literal(lit)) facts[i]=sat_false_alias(facts[i],theory_node(leaf.symbol).definition);
      }
      Theorem result=sat_conflict_binary(root.definition,facts[0],facts[1],premise,&c->nodes[c->root].cache);
      return theory_scratch_return(mark,result);
    }
    if (c->literals.v[0]==c->literals.v[1]) {
      Theorem result=sat_unit_duplicate(root.definition,environment,premise);
      return theory_scratch_return(mark,result);
    }
    bool right=c->literals.v[1]==unit;
    Node other=c->nodes[right ? root.left : root.right];
    int64_t lit=c->literals.v[right ? 0 : 1];
    Theorem known=known_fact(lit);
    if (other.symbol!=literal(lit)) known=sat_false_alias(known,theory_node(other.symbol).definition);
    Theorem result=sat_unit_binary(root.definition,known,premise,right,&c->nodes[c->root].cache);
    return theory_scratch_return(mark,result);
  }
  if (unit && occurrences==1 && c->literals.n>2) {
    theory_require(++hint_id!=0,"hint generation overflow");
    size_t target=SIZE_MAX;
    for (size_t i=0;i<c->used;++i) {
      Node n=c->nodes[i];
      if (n.index==SIZE_MAX) continue;
      int64_t lit=c->literals.v[n.index];
      if (lit==unit) target=i;
      else if (lit) {
        size_t k=key(lit);
        lifted[k]=known_fact(lit); lift_epoch[k]=hint_id;
      }
    }
    theory_require(target!=SIZE_MAX,"unit descent target");
    Theorem premise=c->truth ? c->truth : sat_absorb_weaken(c->absorption,negated_clause);
    Theorem result=descend_unit(c,c->root,target,premise);
    return theory_scratch_return(mark,result);
  }
  /* Repeated unit literals can occur in both branches. In that case neither
   * branch is false under M alone; retain the general masked proof. */
  Symbol extra=unit ? literal(-unit) : boolean.True;
  Theorem mask_app=unit ? sat_and(environment,extra) : 0;
  Symbol mask=unit ? get_thm(mask_app)->out : environment;
  theory_require(++hint_id!=0,"hint generation overflow");
  for (size_t i=0;i<c->literals.n;++i) {
    int64_t lit=c->literals.v[i]; if (lit==0) continue;
    size_t k=key(lit);
    if (lift_epoch[k]==hint_id) continue;
    lifted[k]=lit==unit ? sat_block(environment,literal(unit),true) :
      unit ? sat_false_weaken(known_fact(lit),extra) : known_fact(lit);
    lift_epoch[k]=hint_id;
    ThmBody h=*get_thm(lifted[k]);
    theory_require(h.out==boolean.False && h.f==boolean.And && h.x==mask && h.y==literal(lit),"unit leaf equation");
  }
  Theorem falsity=collapse(c,c->root,mask);
  Theorem r;
  if (c->truth) {
    /* The clause is true everywhere. Remove it from mask & clause directly;
     * neither cnf absorption nor weakening by the RUP assumptions is needed. */
    r=sat_false_global(falsity,c->truth);
  } else {
    Theorem absorb=sat_absorb_weaken(c->absorption,negated_clause);
    if (unit) absorb=sat_absorb_weaken(absorb,extra);
    r=sat_false_collapse(falsity,absorb);
  }
  if (unit) r=sat_false_unfold(r,mask_app);
  return theory_scratch_return(mark,r);
}
static Theorem opposites(int64_t lit) {
  size_t v=key(lit)/2;
  return sat_opposites(known_fact((int64_t)v+1),known_fact(-((int64_t)v+1)),variables[v]);
}
static Theorem unit_global(Clause *c) {
  int64_t lit=c->literals.v[0];
  Theorem r=sat_unit_global(c->absorption);
  ThmBody h=*get_thm(r);
  theory_require(h.out==boolean.False && h.f==boolean.And && h.x==cnf && h.y==literal(-lit),"global literal equation");
  return r;
}
static void learn_global(Clause *c) {
  for (size_t i=0;i<c->literals.n;++i) if (c->literals.v[i]==INT64_MIN) return;
  bool empty=true;
  for (size_t i=0;i<c->literals.n;++i) empty &= c->literals.v[i]==0;
  if (empty && (c->literals.n || c->truth)) {
    environment=cnf; negated_clause=boolean.True;
    cnf_false=theory_keep(propagate(c,0));
  } else if (!c->literals.n) {
    Theorem alias=proof_equation(c->nodes[c->root].definition);
    Theorem fact=proof_rewrite_arguments(c->absorption,proof_refl(cnf),alias);
    cnf_false=theory_keep(sat_false_collapse(sat_and(cnf,boolean.False),fact));
  } else if (c->literals.n==1 && !c->truth) {
    size_t k=key(-c->literals.v[0]);
    if (!global[k]) global[k]=theory_retain(unit_global(c));
    if (global[k^1]) cnf_false=theory_keep(sat_opposites(global[k&~(size_t)1],global[k|1],variables[k/2]));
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
  negated_clause=(empty || direct) ? boolean.True : singleton ? literal(-c->literals.v[0]) : get_thm(sat_not(c->symbol))->out;
  Theorem env_app=(empty || direct) ? 0 : sat_and(cnf,negated_clause);
  environment=(empty || direct) ? cnf : get_thm(env_app)->out;
  Theorem contradiction=0,learned_unit=0;
  if (cnf_false && empty) contradiction=cnf_false;
  else if (cnf_false) {
    Theorem z=sat_and(boolean.False,negated_clause);
    z=proof_rewrite_arguments(z,cnf_false,proof_refl(negated_clause));
    contradiction=proof_trans(proof_equation(z),proof_symm(proof_equation(env_app)));
  } else if (!direct) {
    if (singleton) {
      int64_t lit=c->literals.v[0];
      local[key(lit)]=sat_block(cnf,literal(lit),true); epoch[key(lit)]=round_id;
    } else if (!empty) assumptions(c,c->root,sat_block(cnf,c->symbol,true));
    for (size_t i=0;i<c->literals.n && !contradiction;++i)
      if (known(-c->literals.v[i])) contradiction=opposites(c->literals.v[i]);
  }
  for (size_t i=0;i<hints.n;++i) {
    if (hints.v[i]<0) fail(r,"RAT hints are not supported; expected positive RUP hints");
    Clause *used=lookup((uint64_t)hints.v[i]);
    if (!used || !used->active || used==c) fail(r,"unknown, deleted, or self-referencing hint");
    if (contradiction || learned_unit) continue;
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
        learned_unit=result;
        continue;
      }
      size_t k=key(-unit); local[k]=result; epoch[k]=round_id;
      if (known(unit)) contradiction=opposites(unit);
    }
    theory_collect_definitions(false);
  }
  if (!contradiction && !learned_unit) fail(r,"RUP hints do not establish a contradiction");
  if (empty) {
    cnf_false=theory_keep(contradiction);
    theory_scratch_reset(mark);
    return;
  }
  Theorem false_complement=learned_unit ? learned_unit : sat_false_unfold(contradiction,env_app);
  /* This is already precisely the global unit certificate. Preserve it
   * before finishing clause absorption instead of reconstructing it later. */
  if (singleton) {
    size_t k=key(-c->literals.v[0]);
    if (!global[k]) global[k]=theory_retain(false_complement);
    /* Future unit hints are satisfied by this global fact. Keep its native
     * form; constructing cnf=cnf&clause here would never be consumed. */
    learn_global(c);
    theory_scratch_reset(mark);
    return;
  }
  Theorem learned=sat_finish(cnf,c->symbol,false_complement);
  if (get_thm(learned)->out!=cnf && environment==cnf) {
    learned=proof_as_application(proof_trans(proof_symm(contradiction),proof_equation(learned)),
                                  boolean.And,cnf,c->symbol);
  }
  c->absorption=theory_retain(learned);
  ThmBody h=*get_thm(c->absorption);
  if (h.out!=cnf || h.f!=boolean.And || h.x!=cnf || h.y!=c->symbol) {
    fprintf(stderr,"clause %" PRIu64 ": expected %" PRIu64 "=And(%" PRIu64 ",%" PRIu64 "), got %" PRIu64 "=%" PRIu64 "(%" PRIu64 ",%" PRIu64 ")\n",c->id,cnf,cnf,c->symbol,h.out,h.f,h.x,h.y);
  }
  theory_require(h.out==cnf && h.f==boolean.And && h.x==cnf && h.y==c->symbol,"learned clause absorption");
  learn_global(c);
  theory_scratch_reset(mark);
}

static void rup(Reader *r, Clause *c, Numbers hints) {
  proof_share_begin();
  rup_body(r,c,hints);
  proof_share_end();
}

void sat_lrat_begin(Symbol formula,size_t count,const Symbol *atoms) {
  theory_require(!table && !global,"LRAT session already active");
  theory_require(count<=SIZE_MAX/2 && count<=INT64_MAX,"SAT variable capacity");
  cnf=formula; nvars=count; variables=atoms;
  negatives=alloc(nvars,sizeof(*negatives));
  variable_roots=theory_roots(variables,nvars);
  negative_roots=theory_roots(negatives,nvars);
  cnf_roots=theory_roots(&cnf,1);
  global=alloc(2*nvars,sizeof(*global)); local=alloc(2*nvars,sizeof(*local));
  epoch=alloc(2*nvars,sizeof(*epoch)); lift_epoch=alloc(2*nvars,sizeof(*lift_epoch)); lifted=alloc(2*nvars,sizeof(*lifted));
}
void sat_lrat_add(uint64_t id,const int64_t *lits,size_t count,Symbol symbol,Theorem premise,bool truth) {
  theory_require(id==table_used+1,"initial clause IDs must be consecutive");
  Numbers list={.v=alloc(count,sizeof(*lits)),.n=count};
  if(count) memcpy(list.v,lits,count*sizeof(*lits));
  Clause *c=new_clause(id,list,symbol);
  ThmBody h=*get_thm(premise);
  if(truth) {
    theory_require(h.out==boolean.True && h.f==symbol && h.x==X && h.y==Y,"global clause theorem");
    c->truth=theory_retain(premise);
  } else {
    theory_require(h.out==cnf && h.f==boolean.And && h.x==cnf && h.y==symbol,"initial clause absorption");
    c->absorption=theory_retain(premise);
  }
  ScratchMark mark=theory_scratch_mark(); learn_global(c); theory_scratch_reset(mark);
}
static void release_clause(Clause *c) {
  theory_release(c->absorption); c->absorption=0;
  theory_release(c->truth); c->truth=0;
  for (size_t i=0;c->nodes && i<c->used;++i) sat_or_cache_release(&c->nodes[i].cache);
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
Theorem sat_lrat_replay(FILE *file,const char *path) {
  uint64_t setup_end=record_proof_input_steps(), last_id=table_used;
  bool planned=plan_dependencies(file,path,last_id);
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
    last_id=step.id;
    if (planned) {
      theory_require(c && !c->active,"planned LRAT addition"); c->active=true;
      if (!c->needed) { free(step.literals.v); free(step.hints.v); ++unused_additions; continue; }
      build_clause(c,step.literals,0);
    } else c=new_clause(step.id,step.literals,0);
    rup(&lrat,c,step.hints); free(step.hints.v); ++additions;
    theory_collect_definitions(false);
    theory_report_slots("rup-clause",c->id);
  }
  if (!cnf_false) fail(&lrat,"no empty clause or global contradiction was proved");
  rup_steps=record_proof_input_steps()-setup_end;
  free(lrat.line);
  return cnf_false;

}
SatLratStats sat_lrat_stats(void) {
  return (SatLratStats){.additions=additions,.deletions=deletions,.unit_hints=unit_count,
    .unused_additions=unused_additions,
    .conflicts=conflict_count,.redundant_hints=skipped_count,.global_clause_hints=global_hint_count,
    .kernel_steps=rup_steps,.or_nodes=join_count,.or_steps=join_steps};
}
void sat_lrat_end(void) {
  while (all_clauses) { Clause *c=all_clauses; all_clauses=c->next; release_clause(c); free(c); }
  for (size_t i=0;i<2*nvars;++i) theory_release(global[i]);
  theory_roots_end(variable_roots); theory_roots_end(negative_roots); theory_roots_end(cnf_roots);
  free(table); table=NULL; table_size=table_used=0;
  free(negatives); free(global); global=NULL; free(local); free(epoch); free(lift_epoch); free(lifted);
  cnf_false=round_id=hint_id=0;
  additions=deletions=rup_steps=unused_additions=0;
  join_count=join_steps=unit_count=conflict_count=skipped_count=global_hint_count=0;
}
