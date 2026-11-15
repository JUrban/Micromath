#include <stdlib.h>
#include <string.h>
#include "definition.h"
#include "definitions.h"

typedef struct { Symbol f,x,y,out; } Term;
typedef struct {
  const char *key;
  Symbol symbol;
  const DefinitionRecipe *recipe;
  bool present, busy, held;
} Named;
struct DefinitionState {
  TheoremMetadata *metadata;
  DefinitionBackend backend;
  Term *terms;
  size_t term_count, term_capacity;
  Named *names;
  size_t name_count, name_capacity, indexed;
  Theorem *definitions, next;
  size_t symbol_capacity;
};
void definitions_require(bool ok, const char *what) {
  if (!ok) { fprintf(stderr,"Definition: %s\n",what); exit(EXIT_FAILURE); }
}
static uint64_t mix(uint64_t n) {
  n^=n>>30; n*=UINT64_C(0xbf58476d1ce4e5b9);
  n^=n>>27; n*=UINT64_C(0x94d049bb133111eb); return n^(n>>31);
}
static size_t term_slot(DefinitionState *s, Symbol f, Symbol x, Symbol y) {
  size_t i=(mix(f)^mix(x+UINT64_C(0x9e3779b97f4a7c15))^mix(y+17))&(s->term_capacity-1);
  while (s->terms[i].out && (s->terms[i].f!=f || s->terms[i].x!=x || s->terms[i].y!=y))
    i=(i+1)&(s->term_capacity-1);
  return i;
}
static void insert_term(DefinitionState *s, Term t) {
  if (s->term_count>=s->term_capacity/2) {
    size_t old_capacity=s->term_capacity;
    Term *old=s->terms;
    s->term_capacity=old_capacity ? old_capacity*2 : 128;
    definitions_require(s->term_capacity>old_capacity && s->term_capacity<=SIZE_MAX/sizeof(Term),"term capacity");
    s->terms=calloc(s->term_capacity,sizeof(Term));
    definitions_require(s->terms!=NULL,"term index allocation");
    for (size_t i=0;i<old_capacity;++i) if (old[i].out)
      s->terms[term_slot(s,old[i].f,old[i].x,old[i].y)]=old[i];
    free(old);
  }
  size_t slot=term_slot(s,t.f,t.x,t.y);
  if (!s->terms[slot].out) { s->terms[slot]=t; ++s->term_count; }
}
static size_t name_slot(DefinitionState *s, const char *key) {
  uint64_t h=UINT64_C(14695981039346656037);
  for (const unsigned char *p=(const unsigned char *)key;*p;++p) h=(h^*p)*UINT64_C(1099511628211);
  size_t i=h&(s->name_capacity-1);
  while (s->names[i].key && strcmp(s->names[i].key,key)) i=(i+1)&(s->name_capacity-1);
  return i;
}
static Named *name_entry(DefinitionState *s, const char *key) {
  if (s->name_count>=s->name_capacity/2) {
    size_t old_capacity=s->name_capacity;
    Named *old=s->names;
    s->name_capacity=old_capacity ? old_capacity*2 : 64;
    definitions_require(s->name_capacity>old_capacity && s->name_capacity<=SIZE_MAX/sizeof(Named),"name capacity");
    s->names=calloc(s->name_capacity,sizeof(Named));
    definitions_require(s->names!=NULL,"name index allocation");
    for (size_t i=0;i<old_capacity;++i) if (old[i].key) s->names[name_slot(s,old[i].key)]=old[i];
    free(old);
  }
  Named *n=s->names+name_slot(s,key);
  if (!n->key) { n->key=key; ++s->name_count; }
  return n;
}
static void index_names(DefinitionState *s) {
  while (s->indexed<s->metadata->symbol_id_count) {
    TheoremIdentifier id=s->metadata->symbol_ids[s->indexed++];
    Named *n=name_entry(s,id.key);
    n->symbol=id.value; n->present=true;
  }
}
static void symbols(DefinitionState *s, Symbol symbol) {
  if (symbol<s->symbol_capacity) return;
  definitions_require(symbol<SIZE_MAX/sizeof(Theorem),"symbol capacity");
  size_t next=s->symbol_capacity ? s->symbol_capacity : 64;
  while (next<=symbol) {
    definitions_require(next<=SIZE_MAX/2/sizeof(Theorem),"symbol capacity"); next*=2;
  }
  Theorem *p=realloc(s->definitions,next*sizeof(*p));
  definitions_require(p!=NULL,"definition index allocation");
  for (size_t i=s->symbol_capacity;i<next;++i) p[i]=NO_DEFINITION;
  s->definitions=p; s->symbol_capacity=next;
}
static Theorem definition(DefinitionState *s, Symbol symbol) {
  if (s->backend.definition) return s->backend.definition(s->backend.data,symbol);
  return symbol<s->symbol_capacity ? s->definitions[symbol] : NO_DEFINITION;
}
bool definition_body(DefinitionState *s, Symbol symbol, ThmBody *body) {
  Theorem t=definition(s,symbol);
  if (t==NO_DEFINITION) return false;
  *body=*get_thm(t);return true;
}
DefinitionState *definitions_begin(TheoremMetadata *m, const DefinitionBackend *backend) {
  definitions_require(m && theorem_metadata_index(m),"metadata required");
  DefinitionState *s=calloc(1,sizeof(*s)); definitions_require(s!=NULL,"state allocation");
  s->metadata=m;
  if (backend) {
    definitions_require(backend->term && backend->definition && backend->hold && backend->drop,"complete backend");
    s->backend=*backend;
  } else {
    Symbol last=get_last_const(); symbols(s,last);
    Theorem count=get_thm_used_space(); s->next=count;
    for (Theorem t=0;t<count;++t) {
      ThmBody h=*get_thm(t);
      if (h.out>last || !definition_candidate(h) || s->definitions[h.out]!=NO_DEFINITION) continue;
      s->definitions[h.out]=t;
    }
    definitions_require(theorem_metadata_restore_definitions(m,s->definitions,(size_t)last+1),"saved definition handles");
    for (Theorem t=0;t<count;++t) {
      ThmBody h=*get_thm(t);
      if (h.out<=last && s->definitions[h.out]==t)
        insert_term(s,(Term){h.f,h.x,h.y,h.out});
    }
  }
  index_names(s); return s;
}
void definitions_end(DefinitionState *s) {
  if (!s) return;
  for (size_t i=0;i<s->name_capacity;++i) if (s->names[i].held && s->backend.drop)
    s->backend.drop(s->backend.data,s->names[i].symbol);
  free(s->names); free(s->terms); free(s->definitions); free(s);
}
Symbol definition_symbol(DefinitionState *s, const char *key) {
  index_names(s);
  Named *n=name_entry(s,key);
  if (!n->present || n->symbol>get_last_const()) {
    fprintf(stderr,"Definition: missing foundation symbol %s\n",key); exit(EXIT_FAILURE);
  }
  return n->symbol;
}
Symbol definition_fresh(DefinitionState *s, Symbol f, Symbol x, Symbol y) {
  definitions_require(f<=get_last_const() && x<=get_last_const() && y<=get_last_const(),"term symbols");
  if (s->backend.term) return s->backend.term(s->backend.data,f,x,y,true);
  definitions_require(s->next<UINT64_MAX,"theorem capacity");
  Theorem t=s->next++;
  Symbol out=new_node_def(f,x,y,t); definitions_require(out!=0,"kernel definition");
  symbols(s,out); s->definitions[out]=t;
  insert_term(s,(Term){f,x,y,out}); return out;
}
Symbol definition_term(DefinitionState *s, Symbol f, Symbol x, Symbol y) {
  definitions_require(f<=get_last_const() && x<=get_last_const() && y<=get_last_const(),"term symbols");
  if (f==X) return x;
  if (f==Y) return y;
  if (x==X && y==Y) return f;
  if (s->backend.term) return s->backend.term(s->backend.data,f,x,y,false);
  if (s->term_capacity) {
    Symbol found=s->terms[term_slot(s,f,x,y)].out;
    if (found) return found;
  }
  return definition_fresh(s,f,x,y);
}
Symbol definition_unary(DefinitionState *s, Symbol f, Symbol x) {
  /* Unary application uses the original symbol at the formal argument X.
   * Callers asserting this convention must use definition_term for a diagonal
   * application of a genuinely binary function. */
  definitions_require(f<=get_last_const() && x<=get_last_const(),"unary term symbols");
  return x==X ? f : definition_term(s,f,x,x);
}
Symbol definition_expression(DefinitionState *s, const DefinitionExpr *e) {
  if (!e->x) return e->symbol;
  Symbol x=definition_expression(s,e->x);
  Symbol y=e->y ? definition_expression(s,e->y) : x;
  return definition_term(s,e->symbol,x,y);
}
void definition_display_name(DefinitionState *s, Symbol out, const char *label_hint) {
  definitions_require(out>Y && out<=get_last_const() && label_hint && *label_hint,"definition display symbol");
  if (theorem_metadata_name(s->metadata,out)) return;
  /* Imported problems may already use a library's presentation label.
   * Recipes resolve their operators by stable keys, not these labels. */
  size_t size=strlen(label_hint)+48;
  char *label=malloc(size);
  definitions_require(label!=NULL,"definition display name allocation");
  snprintf(label,size,"%s",label_hint);
  for(size_t suffix=1;theorem_metadata_name_exists(s->metadata,label);++suffix)
    snprintf(label,size,"%s_%zu",label_hint,suffix);
  definitions_require(theorem_metadata_add_name(s->metadata,out,label),"definition display name");
  free(label);
}
Symbol definition_require(DefinitionState *s, const DefinitionRecipe *r) {
  definitions_require(r && r->key && *r->key && r->build && r->arity<=2 && r->bind_mask<(1u<<r->arity),"recipe");
  index_names(s);
  Named *n=name_entry(s,r->key);
  if (n->busy) { fprintf(stderr,"Definition: dependency cycle at %s\n",r->key); exit(EXIT_FAILURE); }
  definitions_require(!n->recipe || n->recipe==r,"duplicate recipe key");
  n->recipe=r;
  Symbol out=n->symbol;
  if (!n->present) {
    n->busy=true;
    out=r->build(s);
    definitions_require(out<=get_last_const(),"definition result");
    const char *name=theorem_metadata_name(s->metadata,out);
    bool alias=out<=Y || (name && r->name && strcmp(name,r->name));
    if (alias) { out=definition_fresh(s,X,out,out); name=NULL; }
    definitions_require(definition(s,out)!=NO_DEFINITION,"named result needs a definition");
    if (r->name && !name) definition_display_name(s,out,r->name);
    if (r->infix)
      definitions_require(r->name && theorem_metadata_add_infix(s->metadata,out,r->infix),"definition infix");
    SymbolSyntax syntax;
    if (theorem_metadata_syntax(s->metadata,out,&syntax))
      definitions_require(syntax.arity==r->arity && syntax.bind_mask==r->bind_mask,"existing syntax mismatch");
    else
      definitions_require(theorem_metadata_add_syntax(s->metadata,out,r->arity,r->bind_mask),"definition syntax");
    definitions_require(theorem_metadata_add_symbol_id(s->metadata,r->key,out),"definition identifier");
    n=name_entry(s,r->key); n->symbol=out; n->present=true; n->busy=false;
  }
  definitions_require(out>Y && out<=get_last_const() && definition(s,out)!=NO_DEFINITION,"loaded definition");
  if (!n->held) {
    if (s->backend.hold) s->backend.hold(s->backend.data,out);
    n->held=true;
  }
  return out;
}
void definition_challenge(DefinitionState *s, Symbol challenge) {
  definitions_require(theorem_metadata_set_role(s->metadata,"challenge",challenge),"different challenge already selected");
}
