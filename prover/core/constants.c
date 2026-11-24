#include <stdlib.h>
#include <string.h>
#include "prover/core/constants.h"
#include "prover/logic/bool.h"
#include "prover/core/profile.h"

Theorem proof_constant_definition(Symbol symbol) {
  TheoryNode n=theory_node(symbol);if(n.constant)return n.constant;
  if(!n.definition)return 0;
  ThmBody d=*get_thm(n.definition);
  Theorem a=proof_constant_definition(d.x);if(!a)return 0;
  Theorem b=d.x==d.y?a:proof_constant_definition(d.y);if(!b)return 0;
  Theorem result=theory_reserve(2);
  theory_require(rule_substitute2(n.definition,a,b,n.definition,result)&&
                 rule_substitute2(n.definition,a+1,b+1,n.definition,result+1),"closed definition constancy");
  theory_constant(symbol,result);return result;
}

typedef struct { Symbol symbol; bool valid; } Entry;
static Entry *entries;
static size_t capacity, known_size;
static unsigned char *known;
static uint64_t epoch;
static ScratchMark scope;
static Theorem pool;
static ProofConstantStats stats;

void proof_constants_begin(size_t size) {
  theory_require(!entries && size && size<=SIZE_MAX/sizeof(*entries) && size<=SIZE_MAX/2,
                 "constant cache scope");
  entries=calloc(size,sizeof(*entries));
  theory_require(entries!=NULL,"constant cache allocation");
  capacity=size; stats=(ProofConstantStats){0}; epoch=theory_metadata_epoch();
  scope=theory_scratch_mark(); pool=theory_scratch_reserve(2*size);
}
void proof_constants_end(void) {
  theory_require(entries!=NULL,"constant cache scope end");
  free(entries); free(known); entries=NULL; known=NULL; capacity=known_size=0;
  theory_scratch_reset(scope);
}
ProofConstantStats proof_constants_stats(void) { return stats; }

/* Recognition is separate from proving: negative results cost no kernel
 * calls. Only applications already in the ordinary substitution normal form
 * qualify, so this optimization cannot change a caller's expected output. */
static bool constant(Symbol s) {
  if (s>=known_size) {
    size_t next=known_size ? known_size : 256;
    while (next<=s) { theory_require(next<=SIZE_MAX/2,"constant index capacity"); next*=2; }
    unsigned char *more=realloc(known,next);
    theory_require(more!=NULL,"constant index allocation");
    memset(more+known_size,0,next-known_size); known=more; known_size=next;
  }
  if (known[s]) return known[s]==2;
  TheoryNode node=theory_node(s);
  bool yes=node.constant!=0;
  if (!yes && node.definition) {
    ThmBody h=*get_thm(node.definition);
    TheoryNode head=theory_node(h.f);
    /* Avoid creating a diagonal application while merely recognizing a raw
     * noncanonical unary definition. All other term() cases below either
     * return an existing symbol or look up this very definition. */
    yes=!(head.unary && !head.constant && h.x!=h.y) &&
        constant(h.x) && constant(h.y) && term(h.f,h.x,h.y)==s;
  }
  known[s]=yes ? 2 : 1;
  return yes;
}
static size_t bucket(Symbol s) {
  s=(s^(s>>30))*UINT64_C(0xbf58476d1ce4e5b9);
  s=(s^(s>>27))*UINT64_C(0x94d049bb133111eb);
  return (size_t)(s^(s>>31))%capacity;
}

static Theorem instance(Symbol s, Symbol x, Symbol y) {
  TheoryNode node=theory_node(s);
  if (node.constant) return proof_app(s,x,y);
  size_t slot=bucket(s);
  Theorem laws=pool+2*slot;
  if (!entries[slot].valid || entries[slot].symbol!=s) {
    proof_profile_enter("constant build");
    ScratchMark mark=theory_scratch_mark();
    ThmBody h=*get_thm(node.definition);
    /* Obtain caller-owned instances before overwriting the cache. Children
     * may collide with this entry or each other, including at capacity one. */
    Theorem ux=instance(h.x,X,X), uy=instance(h.x,Y,Y);
    Theorem vx=h.x==h.y ? ux : instance(h.y,X,X);
    Theorem vy=h.x==h.y ? uy : instance(h.y,Y,Y);
    theory_require(rule_substitute2(node.definition,ux,vx,node.definition,laws) &&
                   rule_substitute2(node.definition,uy,vy,node.definition,laws+1),
                   "derive compound constant laws");
    entries[slot]=(Entry){s,true}; ++stats.builds;
    theory_scratch_reset(mark);
    proof_profile_leave();
  } else ++stats.hits;
  ScratchMark mark=theory_scratch_mark();
  Theorem result=theory_scratch_reserve(3);
  subst_const(laws,x,y,result,result+1);
  return theory_scratch_return(mark,result);
}

Theorem proof_constant_substitute(Symbol s, Symbol x, Symbol y) {
  if (!entries) return 0;
  theory_require(s<theory_symbol_count() && x<theory_symbol_count() && y<theory_symbol_count(),
                 "constant substitution symbols");
  ++stats.requests;
  if (epoch!=theory_metadata_epoch()) {
    if (known_size) memset(known,0,known_size);
    epoch=theory_metadata_epoch();
  }
  if (!constant(s)) return 0;
  return instance(s,x,y);
}
