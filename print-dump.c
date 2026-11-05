#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "print-dump.h"
#include "definitions.h"
#ifndef PRINT_DUMP_LIBRARY
#include "cli-file.h"
#endif

/* Storage, naming and definition classification: independent of binders. */
typedef struct { unsigned char *bytes; size_t bits,split; bool valid; } Number;
typedef struct {
  Symbol symbol;
  const char *name, *infix;
  Theorem definition;
  unsigned arity, bind_mask;
  bool defined, covered, extra, seen;
  Number number;
} Node;
typedef struct {
  FILE *out;
  Node *nodes;
  size_t count, capacity;
  Node **pending;
  size_t pending_count;
  unsigned level;
  Symbol p0, p1, bvar, lift, let, pair, comp, id, tail, keep;
  Symbol truth, falsity, two, add, mul, square, neg;
  bool numeral_error;
} Printer;
#define ABSENT UINT64_MAX

static Node *node(Printer *p, Symbol s) {
  for (size_t i = 0; i < p->count; ++i)
    if (p->nodes[i].symbol == s) return p->nodes + i;
  return NULL;
}
static bool add(Printer *p, Symbol s) {
  if (node(p, s)) return true;
  if (p->count == p->capacity) {
    size_t next = p->capacity ? 2 * p->capacity : 32;
    if (next < p->capacity || next > SIZE_MAX / sizeof(Node)) return false;
    Node *n = realloc(p->nodes, next * sizeof(Node));
    if (!n) return false;
    p->nodes = n; p->capacity = next;
  }
  p->nodes[p->count++] = (Node){.symbol=s, .definition=NO_DEFINITION, .arity=2, .extra=s > get_last_const()};
  return true;
}
static bool nonzero(ThmBody h) { return h.out || h.f || h.x || h.y; }
static bool role(const char *s) {
  return !strcmp(s,"true") || !strcmp(s,"false") || !strcmp(s,"challenge");
}
static bool valid_name(const char *s) {
  if (!s || (!isalpha((unsigned char)*s) && *s != '_')) return false;
  for (const char *q=s+1; *q; ++q)
    if (!isalnum((unsigned char)*q) && *q != '_') return false;
  const char *suffix=(*s == 's' || *s == 'b') ? "0123456789" :
                     (*s == 'X' || *s == 'Y') ? "01" : NULL;
  if (suffix && s[1] && strspn(s+1,suffix) == strlen(s+1)) return false;
  return true;
}
/* Unicode scalar values in their shortest UTF-8 encoding. Bytewise checks
 * are locale-independent and stop at NUL even for truncated sequences. */
static bool valid_utf8(const char *text) {
  const unsigned char *p=(const unsigned char *)text;
  while (*p) {
    unsigned char first=*p++;
    if (first < 0x80) continue;
    unsigned remaining;
    uint32_t value, minimum;
    if (first >= 0xc2 && first <= 0xdf) {
      remaining=1; value=first & 0x1f; minimum=0x80;
    } else if (first >= 0xe0 && first <= 0xef) {
      remaining=2; value=first & 0x0f; minimum=0x800;
    } else if (first >= 0xf0 && first <= 0xf4) {
      remaining=3; value=first & 7; minimum=0x10000;
    } else return false;
    while (remaining--) {
      if ((*p & 0xc0) != 0x80) return false;
      value=(value << 6) | (*p++ & 0x3f);
    }
    if (value < minimum || value > 0x10ffff || (value >= 0xd800 && value <= 0xdfff)) return false;
  }
  return true;
}
static bool token(Printer *p,FILE *out, Node *n) {
  if (p->level>=9 && !n->extra) {
    if (n->symbol==p->falsity) return fputc('0',out)!=EOF;
    if (n->symbol==p->truth) return fputc('1',out)!=EOF;
    if (n->symbol==p->two) return fputc('2',out)!=EOF;
  }
  if (n->name) return fputs(n->name,out) != EOF;
  return fprintf(out,"s%" PRIu64,n->symbol) >= 0;
}
/* Record only names that rendering actually exposes, not discarded arguments
 * or the contents of definitions that remain hidden. X and Y are built in. */
static void expose(Printer *p, Node *n) {
  if (n->name && n->symbol > Y && !n->seen) {
    n->seen=true;
    p->pending[p->pending_count++]=n;
  }
}
static bool named_token(Printer *p, Node *n) {
  expose(p,n);
  return token(p,p->out,n);
}
static bool expandable(Node *n) { return n->defined && !n->name && !n->extra; }
static Symbol named(Printer *p, const char *name) {
  Symbol found=ABSENT;
  for (size_t i=0; i<p->count; ++i) if (p->nodes[i].name && !p->nodes[i].extra &&
      !strcmp(p->nodes[i].name,name)) {
    if (found != ABSENT) return ABSENT;
    found=p->nodes[i].symbol;
  }
  return found;
}

#include "print-numerals.inc"

/* Levels 5+: identify a projection path without unfolding named definitions.
 * The path is written root first (p0(p1(X)) is X10). */
static bool variable(Printer *, Symbol, char *, size_t *);
static bool variable_body(Printer *p, ThmBody h, char *path, size_t *n) {
  if (h.f == X || h.f == Y) return variable(p,h.f == X ? h.x : h.y,path,n);
  if (p->p0 == ABSENT || (h.f != p->p0 && h.f != p->p1)) return false;
  if (!variable(p,h.x,path,n)) return false;
  path[(*n)++]=h.f == p->p0 ? '0' : '1';
  return true;
}
static bool variable(Printer *p, Symbol s, char *path, size_t *n) {
  if (s == X || s == Y) { path[(*n)++]=s == X ? 'X' : 'Y'; return true; }
  if (p->level < 5 || node(p,s)->extra) return false;
  if (p->p0 != ABSENT && (s == p->p0 || s == p->p1)) {
    path[(*n)++]='X'; path[(*n)++]=s == p->p0 ? '0' : '1'; return true;
  }
  if (!expandable(node(p,s))) return false;
  if (!variable_body(p,*get_thm(node(p,s)->definition),path,n)) return false;
  node(p,s)->covered=true;
  return true;
}

/* Entries are bound names, or (at level 8) substituted values with their
 * original scopes. Fresh binder names are independent of the stack length:
 * lifting and erasure must not reuse names still in lexical scope. */
typedef struct Binding Binding;
typedef struct { unsigned depth, fresh; const Binding *values; bool explicit_maps; } Scope;
struct Binding { unsigned index; bool assigned; Symbol value; Scope scope; const Binding *next; };
static Scope scope_push(Scope scope, Binding *entry, bool assigned, Symbol value) {
  *entry=(Binding){scope.fresh,assigned,value,scope,scope.values};
  scope.values=entry;
  ++scope.depth;
  if (!assigned) ++scope.fresh;
  return scope;
}
static Scope scope_pop(Scope scope) {
  --scope.depth;
  scope.values=scope.values->next;
  return scope;
}
typedef enum { TOP, NESTED, BINDER_BODY, HEAD, DEFINITION_HEAD } Position;
static bool symbol(Printer *, Symbol, Scope, Position);
static bool body(Printer *, ThmBody, Scope, Position);
static bool application(Printer *, ThmBody, Scope, Position);
static bool context_special(Printer *, ThmBody, Scope, Position, bool *handled);
static bool context_variable(Printer *, const char *, size_t, Scope, Position);
static bool bound_variable(Printer *, const Binding *);

static bool print_variable(Printer *p, const char *path, size_t n, Scope scope, Position pos) {
  if (p->level >= 7) return context_variable(p,path,n,scope,pos);
  return fwrite(path,1,n,p->out) == n;
}
static bool argument(Printer *p, Symbol s, Scope scope, bool binds) {
  if (p->level < 7 || !binds) return symbol(p,s,scope,NESTED);
  if (fprintf(p->out,"(b%u. ",scope.fresh) < 0) return false;
  Binding entry;
  scope=scope_push(scope,&entry,false,0);
  return symbol(p,s,scope,BINDER_BODY) && fputc(')',p->out) != EOF;
}
static bool body(Printer *p, ThmBody h, Scope scope, Position pos) {
  if (pos == DEFINITION_HEAD && (p->level < 8 || h.f != p->let))
    return application(p,h,scope,NESTED);
  if (p->level>=9) {
    /* Only numeral operands receive minus notation. Keep general negation
     * explicit until notation for extensions of integer arithmetic is settled.
     * Negative literals do not enter the natural-numeral recognition grammar. */
    const Number *negative=h.f==p->neg && h.x==h.y ? numeral(p,h.x) : NULL;
    if (negative) {
      numeral_cover(p,h.x);
      return fputc('-',p->out)!=EOF && numeral_print(p,negative);
    }
    Number value={0};
    if (numeral_body(p,h,&value)) {
      numeral_cover(p,h.x);numeral_cover(p,h.y);
      bool ok=numeral_print(p,&value);free(value.bytes);return ok;
    }
    if (p->numeral_error) return false;
  }
  if (h.f == X || h.f == Y) return symbol(p,h.f == X ? h.x : h.y,scope,pos);
  if (p->level >= 5) {
    char path[p->count+3]; size_t n=0;
    if (variable_body(p,h,path,&n)) return print_variable(p,path,n,scope,pos);
  }
  if (p->level >= 7) {
    bool handled=false;
    bool ok=context_special(p,h,scope,pos,&handled);
    if (handled) return ok;
  }
  return application(p,h,scope,pos);
}
static bool application(Printer *p, ThmBody h, Scope scope, Position pos) {
  Node *f=node(p,h.f);
  /* Explicit maps supply their own environment. Level 8 intercepts only
   * compositions whose map it can fully interpret on the known stack. */
  Scope first=p->level >= 7 && h.f != ABSENT && (h.f == p->comp || h.f == p->keep) ? (Scope){0} : scope;
  Scope second=scope;
  if (h.f != ABSENT && h.f == p->comp) second.explicit_maps=true;
  if (h.f != ABSENT && h.f == p->keep) first.explicit_maps=true;
  unsigned arity=p->level >= 6 ? f->arity : (h.x == h.y && !f->infix ? 1 : 2);
  const char *op=p->level >= 4 && arity == 2 ? f->infix : NULL;
  bool parens=arity && (pos == NESTED || pos == HEAD || op);
  if (pos == BINDER_BODY && h.f != p->pair) parens=false;
  if (parens && fputc('(',p->out) == EOF) return false;
  if (op) {
    expose(p,f);
    if (!argument(p,h.x,first,f->bind_mask & 1) || fputs(op,p->out) == EOF ||
        !argument(p,h.y,second,f->bind_mask & 2)) return false;
  } else {
    if (!symbol(p,h.f,scope,HEAD)) return false;
    if (arity && (fputc(' ',p->out) == EOF || !argument(p,h.x,first,f->bind_mask & 1))) return false;
    if (arity == 2 && (fputc(' ',p->out) == EOF || !argument(p,h.y,second,f->bind_mask & 2))) return false;
  }
  return !parens || fputc(')',p->out) != EOF;
}
static bool symbol(Printer *p, Symbol s, Scope scope, Position pos) {
  Node *n=node(p,s);
  const Number *value=p->level>=9?numeral(p,s):NULL;
  if (value) {
    if (numeral_base(p,s)) expose(p,n);
    numeral_cover(p,s);return numeral_print(p,value);
  }
  if (pos == HEAD && (n->name || !expandable(n))) {
    bool parens=p->level >= 7 && (s == X || s == Y);
    return (!parens || fputc('(',p->out) != EOF) && named_token(p,n) &&
           (!parens || fputc(')',p->out) != EOF);
  }
  if (p->level >= 5 || s == X || s == Y) {
    char path[p->count+3]; size_t length=0;
    if (variable(p,s,path,&length)) {
      bool parens=pos == HEAD && p->level >= 7;
      return (!parens || fputc('(',p->out) != EOF) && print_variable(p,path,length,scope,pos) &&
             (!parens || fputc(')',p->out) != EOF);
    }
  }
  if (p->level >= 7 && s == p->bvar) {
    if (scope.depth) return bound_variable(p,scope.values);
    return named_token(p,n);
  }
  if (expandable(n)) {
    n->covered=true;
    return body(p,*get_thm(n->definition),scope,pos == HEAD ? HEAD : pos == BINDER_BODY ? BINDER_BODY : NESTED);
  }
  if (!n->extra && pos != HEAD && (p->level >= 6 || (p->level >= 4 && n->infix)))
    return body(p,(ThmBody){.f=s,.x=X,.y=Y},scope,pos == BINDER_BODY ? BINDER_BODY : NESTED);
  return named_token(p,n);
}

/* Context presentation (levels 7 and 8). The ordinary renderer above only
 * dispatches special forms and introduces binders according to metadata. */
static bool bound_variable(Printer *p, const Binding *entry) {
  if (entry->assigned) return symbol(p,entry->value,entry->scope,NESTED);
  return fprintf(p->out,"b%u",entry->index) >= 0;
}
static bool context_arguments(Printer *p, const Binding *entry) {
  return !entry || (context_arguments(p,entry->next) &&
    fputc(' ',p->out) != EOF && bound_variable(p,entry));
}
static bool context_variable(Printer *p, const char *path, size_t n, Scope scope, Position pos) {
  bool parens=scope.depth && pos != BINDER_BODY;
  if (parens && fputc('(',p->out) == EOF) return false;
  if (fwrite(path,1,n,p->out) != n) return false;
  if (!context_arguments(p,scope.values)) return false;
  return !parens || fputc(')',p->out) != EOF;
}

/* Level 8 only: interpret a small language of context maps. The array holds
 * oldest-to-newest entries; keep saves the head while mapping the tail.
 * With entries=NULL this is a dry run for variable/let spine recognition.
 * No map may inspect or erase the unknown ambient context below the stack.
 * Named definitions other than these constructors remain opaque. */
static bool context_map(Printer *p, Symbol s, Binding *entries, unsigned *depth) {
  if (s == p->id && s != ABSENT) return true;
  if (s == p->tail && s != ABSENT) {
    if (!*depth) return false;
    --*depth;
    return true;
  }
  Node *n=node(p,s);
  if (!expandable(n)) return false;
  ThmBody h=*get_thm(n->definition);
  bool ok=false;
  if (h.f == p->id || h.f == p->tail)
    ok=context_map(p,h.f,entries,depth);
  else if (h.f == X || h.f == Y)
    ok=context_map(p,h.f == X ? h.x : h.y,entries,depth);
  else if (h.f == p->comp)
    ok=context_map(p,h.y,entries,depth) && context_map(p,h.x,entries,depth);
  else if (h.f == p->keep && *depth) {
    --*depth;
    Binding head={0};
    if (entries) head=entries[*depth];
    ok=context_map(p,h.x,entries,depth);
    if (ok) {
      if (entries) entries[*depth]=head;
      ++*depth;
    }
  }
  if (ok && entries) n->covered=true;
  return ok;
}
/* Low-level environment objects do not display their implicit environment as
 * arguments. Do not hide a map around them: ctxId ** ctxTail, for instance,
 * must not turn into the printed token ctxId. Ordinary functions use their
 * declared pointwise/binder interpretation, as at level 7. */
static bool context_body(Printer *p, Symbol s) {
  if (s == p->id || s == p->tail || s == p->keep || s == p->comp) return false;
  Node *n=node(p,s);
  if (!expandable(n)) return true;
  ThmBody h=*get_thm(n->definition);
  if (h.f == X || h.f == Y) return context_body(p,h.f == X ? h.x : h.y);
  if (!context_body(p,h.f)) return false;
  unsigned arity=node(p,h.f)->arity;
  return (!arity || context_body(p,h.x)) && (arity < 2 || context_body(p,h.y));
}
/* Recognize precisely the variable/let/lift spine on which substitution can
 * be displayed by application. Named definitions are never opened here. */
static bool variable_spine(Printer *p, Symbol s, unsigned depth) {
  char path[p->count+3]; size_t n=0;
  if (variable(p,s,path,&n)) return true;
  if (!expandable(node(p,s))) return false;
  ThmBody h=*get_thm(node(p,s)->definition);
  if (h.f == p->let) return variable_spine(p,h.y,depth+1);
  if (h.f == p->lift) return depth && variable_spine(p,h.x,depth-1);
  if (h.f == p->comp)
    return context_body(p,h.x) && context_map(p,h.y,NULL,&depth) && variable_spine(p,h.x,depth);
  if (h.f == X || h.f == Y) return variable_spine(p,h.f == X ? h.x : h.y,depth);
  return false;
}
static bool context_special(Printer *p, ThmBody h, Scope scope, Position pos, bool *handled) {
  *handled=true;
  if (p->bvar != ABSENT && h.f == p->bvar) {
    if (scope.depth) return bound_variable(p,scope.values);
    return named_token(p,node(p,h.f));
  }
  if (p->lift != ABSENT && h.f == p->lift && scope.depth) {
    return symbol(p,h.x,scope_pop(scope),pos);
  }
  if (p->level >= 8 && !scope.explicit_maps && p->comp != ABSENT && h.f == p->comp &&
      context_body(p,h.x)) {
    Binding entries[scope.depth+1];
    unsigned depth=scope.depth;
    const Binding *entry=scope.values;
    for (unsigned i=depth; i; --i,entry=entry->next) entries[i-1]=*entry;
    if (context_map(p,h.y,entries,&depth)) {
      for (unsigned i=0; i<depth; ++i) entries[i].next=i ? entries+i-1 : NULL;
      scope.depth=depth;
      scope.values=depth ? entries+depth-1 : NULL;
      return symbol(p,h.x,scope,pos);
    }
  }
  if (p->level >= 8 && p->let != ABSENT && h.f == p->let) {
    if (pos != DEFINITION_HEAD && !scope.explicit_maps && variable_spine(p,h.y,scope.depth+1)) {
      Binding value;
      Scope inner=scope_push(scope,&value,true,h.x);
      return symbol(p,h.y,inner,pos);
    }
    bool parens=pos == NESTED || pos == HEAD || pos == DEFINITION_HEAD;
    expose(p,node(p,h.f));
    if (parens && fputc('(',p->out) == EOF) return false;
    if (fprintf(p->out,"let b%u := ",scope.fresh) < 0 || !symbol(p,h.x,scope,NESTED) ||
        fputs("; ",p->out) == EOF) return false;
    Binding entry;
    scope=scope_push(scope,&entry,false,0);
    if (!symbol(p,h.y,scope,BINDER_BODY)) return false;
    return !parens || fputc(')',p->out) != EOF;
  }
  *handled=false;
  return true;
}

/* Inspection and output orchestration. These paths do not know about scope. */
static int compare_nodes(const void *a, const void *b) {
  Symbol x=((const Node *)a)->symbol, y=((const Node *)b)->symbol;
  return (x > y) - (x < y);
}
static int compare_name_ids(const void *a, const void *b) {
  Symbol x=(*(const PrintName *const *)a)->symbol, y=(*(const PrintName *const *)b)->symbol;
  return (x > y) - (x < y);
}
static int compare_names(const void *a, const void *b) {
  int order=strcmp((*(const PrintName *const *)a)->name, (*(const PrintName *const *)b)->name);
  return order ? order : compare_name_ids(a,b);
}
static void warnings(Printer *p, const PrintName *const *names, size_t count) {
  for (size_t i=0, end; i<count; i=end) {
    for (end=i+1; end<count && !strcmp(names[i]->name,names[end]->name); ++end) {}
    if (end > i+1) {
      fprintf(stderr,"Warning: multiple symbols named %s:",names[i]->name);
      for (size_t j=i; j<end; ++j) fprintf(stderr," s%" PRIu64,names[j]->symbol);
      fputc('\n',stderr);
    }
  }
  bool first=true;
  for (size_t i=0; i<p->count; ++i) if (p->nodes[i].extra) {
    if (first) fprintf(stderr,"Warning: symbols above kernel last_const (%" PRIu64 "): ",get_last_const());
    else fputs(", ",stderr);
    token(p,stderr,p->nodes+i); first=false;
  }
  if (!first) fputc('\n',stderr);
}
static bool raw(Printer *p, ThmBody h) {
  return named_token(p,node(p,h.out)) && fputs(" = ",p->out) != EOF &&
    named_token(p,node(p,h.f)) && fputc(' ',p->out) != EOF &&
    named_token(p,node(p,h.x)) && fputc(' ',p->out) != EOF && named_token(p,node(p,h.y));
}
static bool equation(Printer *p, ThmBody h, Theorem t) {
  Node *n=node(p,h.out);
  bool definition=n->defined && n->definition == t;
  if (p->level>=9 && !definition && p->truth!=ABSENT && h.out==p->truth)
    return body(p,h,(Scope){0},TOP);
  if (p->level >= 2 && fputs(definition ? "def " : "axiom ",p->out) == EOF) return false;
  if (p->level < 3) return raw(p,h);
  if (p->level >= 6 && h.out == h.f && h.x == h.y && h.x <= Y)
    return fputc('(',p->out) != EOF && named_token(p,n) &&
      fprintf(p->out," X Y) doesn't depend on %c",h.x == X ? 'Y' : 'X') >= 0;
  /* Keep a named definition's head visible, even when its ordinary uses
   * have special notation (notably let and bvar0). */
  bool lhs=p->level >= 6 && n->name && !n->extra && definition
    ? body(p,(ThmBody){.f=h.out,.x=X,.y=Y},(Scope){0},DEFINITION_HEAD)
    : symbol(p,h.out,(Scope){0},TOP);
  return lhs && fputs(" = ",p->out) != EOF && body(p,h,(Scope){0},TOP);
}
/* Buffer one equation so its newly exposed names can be declared before it.
 * Both the discovery pass and declarations use the ordinary term renderer. */
static bool emit_equation(Printer *p, ThmBody h, Theorem t) {
  FILE *out=p->out;
  char *line=NULL; size_t length=0;
  FILE *buffer=open_memstream(&line,&length);
  if (!buffer) return false;
  Node *n=node(p,h.out);
  if (p->level >= 2 && n->definition == t) n->seen=true;
  p->pending_count=0;
  p->out=buffer;
  bool ok=equation(p,h,t) && fputc('\n',buffer) != EOF;
  if (fclose(buffer)) ok=false;
  p->out=out;
  for (size_t i=0; ok && i<p->pending_count; ++i) {
    Node *constant=p->pending[i];
    ok=fputs("declare ",out) != EOF &&
      (p->level < 3 ? token(p,out,constant) : symbol(p,constant->symbol,(Scope){0},TOP)) &&
      fputc('\n',out) != EOF;
  }
  if (ok) ok=fwrite(line,1,length,out) == length;
  free(line);
  return ok;
}
bool print_dump(FILE *out, const TheoremMetadata *m, unsigned level, const char **error) {
  Printer p={.out=out,.level=level};
  const PrintName **names=NULL;
  const char *failure="invalid metadata or output stream";
  if (error) *error=NULL;
  if (!out || !m || level > 9 || (m->symbol_id_count && !m->symbol_ids) || (m->name_count && !m->names) ||
      (m->infix_count && !m->infix) || (m->syntax_count && !m->syntax)) goto done;
  if (level && m->name_count) {
    failure="symbol names must be identifiers outside the reserved s<digits>, b<digits>, X<bits>, Y<bits> patterns";
    for (size_t i=0; i<m->name_count; ++i)
      if (!valid_name(m->names[i].name)) goto done;
    failure="could not allocate name index";
    if (m->name_count > SIZE_MAX / sizeof(*names)) goto done;
    names=malloc(m->name_count * sizeof(*names));
    if (!names) goto done;
    for (size_t i=0; i<m->name_count; ++i) names[i]=m->names+i;
    qsort(names,m->name_count,sizeof(*names),compare_name_ids);
    failure="multiple name entries for the same symbol";
    for (size_t i=1; i<m->name_count; ++i)
      if (names[i-1]->symbol == names[i]->symbol) goto done;
    qsort(names,m->name_count,sizeof(*names),compare_names);
  }
  failure="could not allocate symbol table";
  if (!add(&p,X) || !add(&p,Y)) goto done;
  Theorem limit=get_thm_used_space();
  for (Theorem t=0; t<limit; ++t) {
    ThmBody h=*get_thm(t);
    if (!nonzero(h)) continue;
    if (!add(&p,h.out) || !add(&p,h.f) || !add(&p,h.x) || !add(&p,h.y)) goto done;
    Node *n=node(&p,h.out);
    definition_select(h,t,&n->definition);
    n->defined=n->definition != NO_DEFINITION;
  }
  for (size_t i=0; i<m->name_count; ++i) {
    if (!add(&p,m->names[i].symbol)) goto done;
    if (role(m->names[i].name)) {
      Symbol expected=!strcmp(m->names[i].name,"true") ? m->roles.truth :
                      !strcmp(m->names[i].name,"false") ? m->roles.falsity : m->roles.challenge;
      if (!expected || expected!=m->names[i].symbol) {
        if (level) fprintf(stderr,"warning: reserved name %s ignored for s%" PRIu64 "\n",
                           m->names[i].name,m->names[i].symbol);
        continue;
      }
    }
    if (level >= 2) node(&p,m->names[i].symbol)->name=m->names[i].name;
  }
  PrintName roles[]={{m->roles.truth,"true"},{m->roles.falsity,"false"},{m->roles.challenge,"challenge"}};
  for (unsigned i=0; i<3; ++i) if (roles[i].symbol) {
    if (!add(&p,roles[i].symbol)) goto done;
    if (level) node(&p,roles[i].symbol)->name=roles[i].name;
  }
  node(&p,X)->name="X"; node(&p,Y)->name="Y";
  for (size_t i=0; i<m->infix_count; ++i) {
    PrintInfix a=m->infix[i];
    if (!add(&p,a.symbol)) goto done;
    Node *n=node(&p,a.symbol);
    if (level < 4 || n->extra) continue;
    failure="infix symbols need a name and unique nonempty single-line operator text";
    if (!n->name || n->infix || !a.text || !*a.text || strpbrk(a.text,"\r\n")) goto done;
    failure="infix operator text must be valid UTF-8";
    if (!valid_utf8(a.text)) goto done;
    n->infix=a.text;
  }
  for (size_t i=0; i<m->syntax_count; ++i) {
    SymbolSyntax a=m->syntax[i];
    if (!add(&p,a.symbol)) goto done;
    failure="invalid symbol syntax";
    if (a.arity > 2 || a.bind_mask >= (1u << a.arity)) goto done;
    Node *n=node(&p,a.symbol);
    if (!n->extra) { n->arity=a.arity; n->bind_mask=a.bind_mask; }
  }
  qsort(p.nodes,p.count,sizeof(Node),compare_nodes);
  failure="could not allocate declaration list";
  p.pending=malloc(p.count * sizeof(*p.pending));
  if (!p.pending) goto done;
  if (level) warnings(&p,names,m->name_count);
  p.p0=named(&p,"p0"); p.p1=named(&p,"p1");
  if (p.p0 == ABSENT || p.p1 == ABSENT) p.p0=p.p1=ABSENT;
  p.bvar=named(&p,"bvar0"); p.lift=named(&p,"ctxLift"); p.let=named(&p,"let"); p.pair=named(&p,"pair");
  p.comp=named(&p,"ctxComp");
  p.id=named(&p,"ctxId"); p.tail=named(&p,"ctxTail"); p.keep=named(&p,"ctxKeep");
  failure="could not allocate numeral presentation";
  if (level>=9 && !numerals_prepare(&p,m)) goto done;
  failure="output error";
  for (Theorem t=0; t<limit; ++t) {
    ThmBody h=*get_thm(t); if (!nonzero(h)) continue;
    Node *n=node(&p,h.out);
    if (level >= 3 && expandable(n) && n->definition == t) continue;
    if (!emit_equation(&p,h,t)) goto done;
  }
  if (level >= 3) for (size_t i=0; i<p.count; ++i)
    if (expandable(p.nodes+i) && !p.nodes[i].covered)
      fprintf(stderr,"Warning: omitting unused definition s%" PRIu64 " (theorem %" PRIu64 ")\n",p.nodes[i].symbol,p.nodes[i].definition);
  if (!level && fprintf(out,"last symbol: s%" PRIu64 "\n",get_last_const()) < 0) goto done;
  if (!ferror(out)) failure=NULL;
done:
  free(names);
  free(p.pending);
  for (size_t i=0;i<p.count;++i) free(p.nodes[i].number.bytes);
  free(p.nodes);
  if (error) *error=failure;
  return failure == NULL;
}
bool print_theorems(FILE *out, const PrintName *names, size_t count) {
  TheoremMetadata m={.names=(PrintName *)names,.name_count=count};
  return print_dump(out,&m,2,NULL);
}
bool print_theorems_expanded(FILE *out, const PrintName *names, size_t count,
    const PrintInfix *infix, size_t n, const char **error) {
  TheoremMetadata m={.names=(PrintName *)names,.name_count=count,.infix=(PrintInfix *)infix,.infix_count=n};
  return print_dump(out,&m,n ? 4 : 3,error);
}

#ifndef PRINT_DUMP_LIBRARY
static void usage(FILE *out) {
  fputs("Usage: print-dump [-l N] FILE\n"
        "Read a Micromath dump (.umd); FILE may be - for stdin.\n"
        "Levels are cumulative; default: 9.\n"
        "Named constants are declared before first use, unless defined on that line.\n"
        "  0  Kernel raw: X, Y and s<id>; report last kernel symbol.\n"
        "  1  Checker raw: also name true, false, challenge; warn about extra symbols.\n"
        "  2  All names; classify equations as def or axiom.\n"
        "  3  Expand unnamed definitions, using prefix notation.\n"
        "  4  Use infix operators.\n"
        "  5  Compose projections into variables (X0, Y1, X10, ...).\n"
        "  6  Use expected arities and describe independence equations.\n"
        "  7  Show context binders, bound variables and lifting.\n"
        "  8  Interpret context erasures and let assignments/applications.\n"
        "  9  Canonical numerals (false=0, true=1), numeral minus; omit axiom true =.\n"
        "     Numeric expansion is limited to 65,536 bits; larger terms stay structural.\n"
        "  -h, --help  Show this help.\n",out);
}
int main(int argc, char **argv) {
  unsigned level=9; const char *path=NULL; bool set_level=false;
  for (int i=1; i<argc; ++i) {
    if (!strcmp(argv[i],"-h") || !strcmp(argv[i],"--help")) { usage(stdout); return 0; }
    if (!strcmp(argv[i],"-l")) {
      if (set_level || ++i == argc || strlen(argv[i]) != 1 || argv[i][0] < '0' || argv[i][0] > '9') { usage(stderr); return EXIT_FAILURE; }
      level=argv[i][0]-'0'; set_level=true;
    } else {
      if (path || (argv[i][0] == '-' && argv[i][1])) { usage(stderr); return EXIT_FAILURE; }
      path=argv[i];
    }
  }
  if (!path) { usage(stderr); return EXIT_FAILURE; }
  FILE *in=!strcmp(path,"-") ? stdin : cli_fopen(path,"rb");
  if (!in) return EXIT_FAILURE;
  TheoremMetadata m={0};
  bool ok=load_theorem_snapshot(in,&m);
  if (ok) ok=fgetc(in) == EOF && !ferror(in);
  if (in != stdin && fclose(in)) ok=false;
  const char *error=NULL;
  if (!ok) fputs("Could not load snapshot: invalid, incomplete, or unreadable data\n",stderr);
  else {
    ok=print_dump(stdout,&m,level,&error);
    if (fflush(stdout) == EOF) ok=false;
    if (!ok) fprintf(stderr,"Could not print snapshot: %s\n",error ? error : "output error");
  }
  free_theorem_metadata(&m);
  return ok ? 0 : EXIT_FAILURE;
}
#endif
