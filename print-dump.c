#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "print-internal.h"
#include "definitions.h"
#ifndef PRINT_DUMP_LIBRARY
#include "cli-file.h"
#endif

Node *print_node(Printer *p, Symbol s) {
  for (size_t i = 0; i < p->count; ++i)
    if (p->nodes[i].symbol == s) return p->nodes + i;
  return NULL;
}
static bool add(Printer *p, Symbol s) {
  if (print_node(p, s)) return true;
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
  if (s[0]=='b') {
    const char *q=!strncmp(s,"bvar0_",6)?s+6:s+1;
    if (q==s+1) { while (isdigit((unsigned char)*q)) ++q;if (q==s+1 || *q!='_') return true;++q; }
    if (*q && strspn(q,"01")==strlen(q)) return false;
  }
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
static bool token(Printer *p,FILE *out,Node *n) {
  const Number *number=p->options.numbers?print_numeral(p,n->symbol):NULL;
  if (number) { print_numeral_cover(p,n->symbol);return print_number(out,p,number); }
  number=p->options.numbers?print_negative_numeral(p,n->symbol):NULL;
  if (number) { print_numeral_cover(p,n->symbol);return fputc('-',out)!=EOF && print_number(out,p,number); }
  if (n->label) return fputs(n->label,out)!=EOF;
  return fprintf(out,"s%" PRIu64,n->symbol)>=0;
}
/* Record only names that rendering actually exposes, not discarded arguments
 * or the contents of definitions that remain hidden. X and Y are built in. */
void print_expose(Printer *p, Node *n) {
  if (p->options.terms >= PRINT_TERMS_CLASSIFIED && n->name && n->symbol > Y && !n->seen) {
    n->seen=true;
    p->pending[p->pending_count++]=n;
  }
}
bool print_named_token(Printer *p, Node *n) {
  print_expose(p,n);
  return token(p,p->out,n);
}
bool print_expandable(const Node *n) { return n->defined && !n->name && !n->extra; }
static Symbol named(Printer *p, const char *name) {
  Symbol found=ABSENT;
  for (size_t i=0; i<p->count; ++i) if (p->nodes[i].name && !p->nodes[i].extra &&
      !strcmp(p->nodes[i].name,name)) {
    if (found != ABSENT) return ABSENT;
    found=p->nodes[i].symbol;
  }
  return found;
}

/* Resolve semantic constructors independently of visible labels. Stable IDs
 * take precedence; name-only fixtures and older metadata use unique names. */
Symbol print_resolve(Printer *p,const TheoremMetadata *m,const char *key,const char *fallback) {
  Symbol found=ABSENT;
  for (size_t i=0;i<m->symbol_id_count;++i) if (!strcmp(m->symbol_ids[i].key,key)) {
    if (found!=ABSENT) return ABSENT;
    found=m->symbol_ids[i].value;
  }
  if (found!=ABSENT) return found>Y && found<=get_last_const() && print_node(p,found)?found:ABSENT;
  return named(p,fallback);
}
/* Projection recognition is independent of arities, expansion and contexts.
 * B is an internal marker for the local-variable root bvar0. */
static bool variable_body(Printer *p,ThmBody h,char *path,size_t *n) {
  if (h.f==X || h.f==Y) return print_variable_path(p,h.f==X?h.x:h.y,path,n);
  if (p->bvar!=ABSENT && h.f==p->bvar) { path[(*n)++]='B';return true; }
  if (!p->options.projections || p->p0==ABSENT || (h.f!=p->p0 && h.f!=p->p1)) return false;
  if (!print_variable_path(p,h.x,path,n)) return false;
  path[(*n)++]=h.f==p->p0?'0':'1';return true;
}
bool print_variable_path(Printer *p,Symbol s,char *path,size_t *n) {
  if (s==X || s==Y) { path[(*n)++]=s==X?'X':'Y';return true; }
  if (print_node(p,s)->extra) return false;
  if (s==p->bvar && s!=ABSENT) { path[(*n)++]='B';return true; }
  if (!p->options.projections) return false;
  if (p->p0!=ABSENT && (s==p->p0 || s==p->p1)) {
    path[(*n)++]='X';path[(*n)++]=s==p->p0?'0':'1';return true;
  }
  if (!print_expandable(print_node(p,s))) return false;
  if (!variable_body(p,*get_thm(print_node(p,s)->definition),path,n)) return false;
  print_node(p,s)->covered=true;return true;
}
bool print_variable(Printer *p,const char *path,size_t n,Scope scope,Position pos) {
  if (p->options.terms>=PRINT_TERMS_CONTEXT) return print_context_variable(p,path,n,scope,pos);
  if (path[0]=='B') {
    print_expose(p,print_node(p,p->bvar));
    if (fputs("bvar0",p->out)==EOF || (n>1 && fputc('_',p->out)==EOF)) return false;
    return fwrite(path+1,1,n-1,p->out)==n-1;
  }
  return fwrite(path,1,n,p->out)==n;
}
static bool body(Printer *,ThmBody,Scope,Position);
static bool application(Printer *,ThmBody,Scope,Position);
static bool argument(Printer *p,Symbol s,Scope scope,bool binds) {
  if (p->options.terms>=PRINT_TERMS_CONTEXT && binds) return print_context_argument(p,s,scope);
  return print_symbol(p,s,scope,NESTED);
}
/* This path knows only applications, naming and optional syntax shortcuts.
 * Stack interpretation and numeral arithmetic live in separate modules. */
static bool body(Printer *p,ThmBody h,Scope scope,Position pos) {
  if (pos==DEFINITION_HEAD && (p->options.terms<PRINT_TERMS_FULLCONTEXT || h.f!=p->let))
    return application(p,h,scope,NESTED);
  if (p->options.terms<PRINT_TERMS_EXPANDED) return application(p,h,scope,pos);
  bool handled=false;
  if (p->options.numbers) {
    bool ok=print_numeral_body(p,h,&handled);if (handled) return ok;
  }
  if (h.f==X || h.f==Y) return print_symbol(p,h.f==X?h.x:h.y,scope,pos);
  if (p->options.projections) {
    char path[p->count+3];size_t n=0;
    if (variable_body(p,h,path,&n)) return print_variable(p,path,n,scope,pos);
  }
  if (p->options.terms>=PRINT_TERMS_CONTEXT) {
    bool ok=print_context_special(p,h,scope,pos,&handled);if (handled) return ok;
  }
  return application(p,h,scope,pos);
}
static bool application(Printer *p,ThmBody h,Scope scope,Position pos) {
  Node *f=print_node(p,h.f);Scope first=scope,second=scope;
  if (p->options.terms>=PRINT_TERMS_CONTEXT) print_context_scopes(p,h,&first,&second);
  unsigned arity=p->options.terms>=PRINT_TERMS_ARITY?f->arity:
    p->options.terms>=PRINT_TERMS_EXPANDED && h.x==h.y && !f->infix?1:2;
  const char *op=arity==2?f->infix:NULL;
  if (p->options.terms==PRINT_TERMS_EXPANDED && !op && h.x==X && h.y==Y)
    return print_symbol(p,h.f,scope,HEAD);
  bool parens=arity && (pos==NESTED || pos==HEAD || op);
  if (pos==BINDER_BODY && h.f!=p->pair) parens=false;
  if (parens && fputc('(',p->out)==EOF) return false;
  if (op) {
    print_expose(p,f);
    if (!argument(p,h.x,first,f->bind_mask&1) || fputs(op,p->out)==EOF || !argument(p,h.y,second,f->bind_mask&2)) return false;
  } else {
    if (!print_symbol(p,h.f,scope,HEAD)) return false;
    if (arity && (fputc(' ',p->out)==EOF || !argument(p,h.x,first,f->bind_mask&1))) return false;
    if (arity==2 && (fputc(' ',p->out)==EOF || !argument(p,h.y,second,f->bind_mask&2))) return false;
  }
  return !parens || fputc(')',p->out)!=EOF;
}
bool print_symbol(Printer *p,Symbol s,Scope scope,Position pos) {
  Node *n=print_node(p,s);
  if (p->options.numbers && (print_numeral(p,s) || print_negative_numeral(p,s))) {
    if (print_numeral_base(p,s)) print_expose(p,n);
    return token(p,p->out,n);
  }
  if (pos==HEAD && (n->name || !print_expandable(n) || p->options.terms<PRINT_TERMS_EXPANDED)) {
    bool parens=p->options.terms>=PRINT_TERMS_CONTEXT && (s==X || s==Y);
    return (!parens || fputc('(',p->out)!=EOF) && print_named_token(p,n) && (!parens || fputc(')',p->out)!=EOF);
  }
  if (p->options.projections || p->options.terms>=PRINT_TERMS_CONTEXT || s==X || s==Y) {
    char path[p->count+3];size_t length=0;
    if (print_variable_path(p,s,path,&length)) {
      bool parens=pos==HEAD && p->options.terms>=PRINT_TERMS_CONTEXT;
      return (!parens || fputc('(',p->out)!=EOF) && print_variable(p,path,length,scope,pos) && (!parens || fputc(')',p->out)!=EOF);
    }
  }
  if (p->options.terms>=PRINT_TERMS_EXPANDED && print_expandable(n)) {
    n->covered=true;
    return body(p,*get_thm(n->definition),scope,pos==HEAD?HEAD:pos==BINDER_BODY?BINDER_BODY:NESTED);
  }
  if (!n->extra && pos!=HEAD && (p->options.terms>=PRINT_TERMS_ARITY || n->infix))
    return body(p,(ThmBody){.f=s,.x=X,.y=Y},scope,pos==BINDER_BODY?BINDER_BODY:NESTED);
  return print_named_token(p,n);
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
static bool equation(Printer *p,ThmBody h,Theorem t) {
  Node *n=print_node(p,h.out);bool definition=n->defined && n->definition==t;
  if (p->options.terms>=PRINT_TERMS_CLASSIFIED && fputs(definition?"def ":"axiom ",p->out)==EOF) return false;
  /* Keep the outer composition visible in an axiom about context maps. */
  Scope rhs={.explicit_maps=!definition && h.f==p->comp};
  /* The singleton of zero gives the set representation of one. */
  bool set_one=p->falsity!=ABSENT && h.f==p->singleton && h.x==p->falsity && h.y==p->falsity;
  if (p->options.omit_true && !definition && p->truth!=ABSENT && h.out==p->truth && !set_one)
    return body(p,h,rhs,TOP);
  if (p->options.terms>=PRINT_TERMS_ARITY && h.out==h.f && h.x==h.y && h.x<=Y)
    return fputc('(',p->out)!=EOF && print_named_token(p,n) && fprintf(p->out," X Y) doesn't depend on %c",h.x==X?'Y':'X')>=0;
  bool lhs=p->options.terms>=PRINT_TERMS_ARITY && n->name && !n->extra && definition
    ?body(p,(ThmBody){.f=h.out,.x=X,.y=Y},(Scope){0},DEFINITION_HEAD)
    :print_symbol(p,h.out,(Scope){0},TOP);
  return lhs && fputs(" = ",p->out)!=EOF && body(p,h,rhs,TOP);
}
/* Buffer one equation so its newly exposed names can be declared before it.
 * Both the discovery pass and declarations use the ordinary term renderer. */
static bool emit_equation(Printer *p, ThmBody h, Theorem t) {
  FILE *out=p->out;
  char *line=NULL; size_t length=0;
  FILE *buffer=open_memstream(&line,&length);
  if (!buffer) return false;
  Node *n=print_node(p,h.out);
  if (p->options.terms >= PRINT_TERMS_CLASSIFIED && n->definition == t) n->seen=true;
  p->pending_count=0;
  p->out=buffer;
  bool ok=equation(p,h,t) && fputc('\n',buffer) != EOF;
  if (fclose(buffer)) ok=false;
  p->out=out;
  for (size_t i=0; ok && i<p->pending_count; ++i) {
    Node *constant=p->pending[i];
    ok=fputs("declare ",out) != EOF &&
      print_symbol(p,constant->symbol,(Scope){0},TOP) &&
      fputc('\n',out) != EOF;
  }
  if (ok) ok=fwrite(line,1,length,out) == length;
  free(line);
  return ok;
}
bool print_dump(FILE *out, const TheoremMetadata *m, const PrintOptions *options, const char **error) {
  Printer p={.out=out};
  if (options) p.options=*options;
  bool kernel=options && options->names==PRINT_NAMES_NONE && options->terms==PRINT_TERMS_RAW && !options->numbers && !options->projections;
  const PrintName **names=NULL;
  const char *failure="invalid metadata or output stream";
  if (error) *error=NULL;
  if (!out || !m || !options || (unsigned)options->names>PRINT_NAMES_INFIX || (unsigned)options->terms>PRINT_TERMS_FULLCONTEXT || (options->omit_true && options->terms<PRINT_TERMS_CLASSIFIED) || (m->symbol_id_count && !m->symbol_ids) || (m->name_count && !m->names) ||
      (m->infix_count && !m->infix) || (m->syntax_count && !m->syntax)) goto done;
  if (options->names!=PRINT_NAMES_NONE && m->name_count) {
    failure="symbol names must be identifiers outside the reserved s<digits>, b<digits>, X<bits>, Y<bits>, b<digits>_<bits>, bvar0_<bits> patterns";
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
    Node *n=print_node(&p,h.out);
    definition_select(h,t,&n->definition);
    n->defined=n->definition != NO_DEFINITION;
  }
  for (size_t i=0; i<m->name_count; ++i) {
    if (!add(&p,m->names[i].symbol)) goto done;
    if (role(m->names[i].name)) {
      Symbol expected=!strcmp(m->names[i].name,"true") ? m->roles.truth :
                      !strcmp(m->names[i].name,"false") ? m->roles.falsity : m->roles.challenge;
      if (!expected || expected!=m->names[i].symbol) {
        if (!kernel) fprintf(stderr,"warning: reserved name %s ignored for s%" PRIu64 "\n",
                           m->names[i].name,m->names[i].symbol);
        continue;
      }
    }
    Node *n=print_node(&p,m->names[i].symbol);n->name=m->names[i].name;
    if (options->names>=PRINT_NAMES_ALL) n->label=n->name;
  }
  PrintName roles[]={{m->roles.truth,"true"},{m->roles.falsity,"false"},{m->roles.challenge,"challenge"}};
  for (unsigned i=0; i<3; ++i) if (roles[i].symbol) {
    if (!add(&p,roles[i].symbol)) goto done;
    Node *n=print_node(&p,roles[i].symbol);n->name=roles[i].name;
    if (options->names>=PRINT_NAMES_ROLES) n->label=n->name;
  }
  print_node(&p,X)->name=print_node(&p,X)->label="X"; print_node(&p,Y)->name=print_node(&p,Y)->label="Y";
  for (size_t i=0; i<m->infix_count; ++i) {
    PrintInfix a=m->infix[i];
    if (!add(&p,a.symbol)) goto done;
    Node *n=print_node(&p,a.symbol);
    if (options->names<PRINT_NAMES_INFIX || n->extra) continue;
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
    Node *n=print_node(&p,a.symbol);
    if (!n->extra) { n->arity=a.arity; n->bind_mask=a.bind_mask; }
  }
  qsort(p.nodes,p.count,sizeof(Node),compare_nodes);
  failure="could not allocate declaration list";
  p.pending=malloc(p.count * sizeof(*p.pending));
  if (!p.pending) goto done;
  if (!kernel) warnings(&p,names,names?m->name_count:0);
  p.truth=m->roles.truth>Y && m->roles.truth<=get_last_const()?m->roles.truth:ABSENT;
  p.falsity=m->roles.falsity>Y && m->roles.falsity<=get_last_const()?m->roles.falsity:ABSENT;
#define RESOLVE(field,key,fallback) p.field=print_resolve(&p,m,key,fallback)
  RESOLVE(p0,"bool.P0","p0");RESOLVE(p1,"bool.P1","p1");
  if (p.p0==ABSENT || p.p1==ABSENT) p.p0=p.p1=ABSENT;
  RESOLVE(bvar,"context.Bvar0","bvar0");RESOLVE(lift,"context.Lift","ctxLift");
  RESOLVE(let,"context.Let","let");RESOLVE(pair,"bool.Pair","pair");
  RESOLVE(comp,"context.Comp","ctxComp");RESOLVE(id,"context.Id","ctxId");
  RESOLVE(tail,"context.Tail","ctxTail");RESOLVE(keep,"context.Keep","ctxKeep");
  RESOLVE(singleton,"set.Singleton","singleton");
#undef RESOLVE
  failure="could not allocate numeral presentation";
  if (options->numbers && !print_numerals_prepare(&p,m)) goto done;
  failure="output error";
  for (Theorem t=0; t<limit; ++t) {
    ThmBody h=*get_thm(t); if (!kernel && !nonzero(h)) continue;
    Node *n=print_node(&p,h.out);
    if (options->terms >= PRINT_TERMS_EXPANDED && print_expandable(n) && n->definition == t) continue;
    if (!emit_equation(&p,h,t)) goto done;
  }
  if (options->terms >= PRINT_TERMS_EXPANDED) for (size_t i=0; i<p.count; ++i)
    if (print_expandable(p.nodes+i) && !p.nodes[i].covered)
      fprintf(stderr,"Warning: omitting unused definition s%" PRIu64 " (theorem %" PRIu64 ")\n",p.nodes[i].symbol,p.nodes[i].definition);
  if (kernel && fprintf(out,"last symbol: s%" PRIu64 "\n",get_last_const()) < 0) goto done;
  if (!ferror(out)) failure=NULL;
done:
  free(names);
  free(p.pending);
  for (size_t i=0;i<p.count;++i) free(p.nodes[i].number.bytes);
  free(p.nodes);
  if (error) *error=failure;
  return failure == NULL;
}
bool print_preset(const char *name,PrintOptions *o) {
  static const struct { const char *name;PrintOptions options; } presets[]={
    {"kernel",{PRINT_NAMES_NONE,PRINT_TERMS_RAW,false,false,false}},
    {"checker",{PRINT_NAMES_ROLES,PRINT_TERMS_RAW,false,false,false}},
    {"named",{PRINT_NAMES_ALL,PRINT_TERMS_CLASSIFIED,false,false,false}},
    {"sat",{PRINT_NAMES_INFIX,PRINT_TERMS_EXPANDED,false,true,true}},
    {"smt",{PRINT_NAMES_INFIX,PRINT_TERMS_EXPANDED,true,true,true}},
    {"math",{PRINT_NAMES_INFIX,PRINT_TERMS_FULLCONTEXT,true,true,true}}
  };
  for (size_t i=0;i<sizeof(presets)/sizeof(*presets);++i) if (!strcmp(name,presets[i].name)) { *o=presets[i].options;return true; }
  return false;
}
bool print_theorems(FILE *out,const PrintName *names,size_t count) {
  TheoremMetadata m={.names=(PrintName *)names,.name_count=count};PrintOptions o;
  print_preset("named",&o);return print_dump(out,&m,&o,NULL);
}
bool print_theorems_expanded(FILE *out,const PrintName *names,size_t count,const PrintInfix *infix,size_t n,const char **error) {
  TheoremMetadata m={.names=(PrintName *)names,.name_count=count,.infix=(PrintInfix *)infix,.infix_count=n};
  PrintOptions o={.names=n?PRINT_NAMES_INFIX:PRINT_NAMES_ALL,.terms=PRINT_TERMS_EXPANDED};
  return print_dump(out,&m,&o,error);
}

#ifndef PRINT_DUMP_LIBRARY
static void usage(FILE *out) {
  fputs("Usage: print-dump [OPTIONS] FILE\n"
        "Read a Micromath dump; FILE may be - for stdin.\n"
        "  --names MODE        none, roles, all, infix\n"
        "  --terms MODE        raw, classified, expanded, arity, context, fullcontext\n"
        "  --[no-]projections  X010, Y10, bvar0_010 or b2_010\n"
        "  --[no-]omit-true    Omit true =, keeping axiom; requires classified terms or above\n"
        "  --[no-]numbers      Canonical numeral notation (at most 65,536 bits)\n"
        "  -h, --help          Show this help\n"
        "Infix text is not sanitized against ambiguous or misleading notation.\n"
        "Presets (default: math)\n"
        "              --names   --terms        Proj  True   Num\n"
        "  --kernel      none      raw            -     -     -\n"
        "  --checker     roles     raw            -     -     -\n"
        "  --named       all       classified     -     -     -\n"
        "  --sat         infix     expanded      yes   yes    -\n"
        "  --smt         infix     expanded      yes   yes   yes\n"
        "  --math        infix     fullcontext   yes   yes   yes\n"
        "Explicit options override presets regardless of their position.\n",out);
}
static int option_value(const char *text,const char *const *values,size_t count) {
  for (size_t i=0;i<count;++i) if (!strcmp(text,values[i])) return (int)i;
  return -1;
}
int main(int argc,char **argv) {
  PrintOptions options,overrides={0};print_preset("math",&options);
  unsigned specified=0;const char *path=NULL;bool positional=false;
  static const char *const names[]={"none","roles","all","infix"};
  static const char *const terms[]={"raw","classified","expanded","arity","context","fullcontext"};
  for (int i=1;i<argc;++i) {
    const char *arg=argv[i],*value=NULL;size_t len=strcspn(arg,"=");
    if (!positional && (!strcmp(arg,"-h") || !strcmp(arg,"--help"))) { usage(stdout);return 0; }
    if (!positional && !strcmp(arg,"--")) { positional=true;continue; }
    if (!positional && !strncmp(arg,"--",2) && print_preset(arg+2,&options)) continue;
    if (!positional && len==7 && (!strncmp(arg,"--names",len) || !strncmp(arg,"--terms",len))) {
      if (arg[len]=='=') value=arg+len+1;
      else if (++i<argc) value=argv[i];
      if (!value) goto bad_options;
      if (!strncmp(arg,"--names",len)) {
        int n=option_value(value,names,4);if (n<0) goto bad_options;overrides.names=(PrintNames)n;specified|=1;
      } else {
        int n=option_value(value,terms,6);if (n<0) goto bad_options;overrides.terms=(PrintTerms)n;specified|=2;
      }
    } else if (!positional && (!strcmp(arg,"--numbers") || !strcmp(arg,"--no-numbers"))) { overrides.numbers=!strcmp(arg,"--numbers");specified|=4; }
    else if (!positional && (!strcmp(arg,"--projections") || !strcmp(arg,"--no-projections"))) { overrides.projections=!strcmp(arg,"--projections");specified|=8; }
    else if (!positional && (!strcmp(arg,"--omit-true") || !strcmp(arg,"--no-omit-true"))) { overrides.omit_true=!strcmp(arg,"--omit-true");specified|=16; }
    else { if (path || (!positional && arg[0]=='-' && arg[1])) goto bad_options;path=arg; }
  }
  if (specified&1) options.names=overrides.names;
  if (specified&2) options.terms=overrides.terms;
  if (specified&4) options.numbers=overrides.numbers;
  if (specified&8) options.projections=overrides.projections;
  if (specified&16) options.omit_true=overrides.omit_true;
  if (!path) goto bad_options;
  if (options.omit_true && options.terms<PRINT_TERMS_CLASSIFIED) {
    fputs("--omit-true requires --terms classified or above; use --no-omit-true with raw terms.\n",stderr);return EXIT_FAILURE;
  }
  FILE *in=!strcmp(path,"-")?stdin:cli_fopen(path,"rb");if (!in) return EXIT_FAILURE;
  TheoremMetadata m={0};bool ok=load_theorem_snapshot(in,&m);
  if (ok) ok=fgetc(in)==EOF && !ferror(in);
  if (in!=stdin && fclose(in)) ok=false;
  const char *error=NULL;
  if (!ok) fputs("Could not load snapshot: invalid, incomplete, or unreadable data\n",stderr);
  else {
    ok=print_dump(stdout,&m,&options,&error);if (fflush(stdout)==EOF) ok=false;
    if (!ok) fprintf(stderr,"Could not print snapshot: %s\n",error?error:"output error");
  }
  free_theorem_metadata(&m);return ok?0:EXIT_FAILURE;
bad_options:
  usage(stderr);return EXIT_FAILURE;
}
#endif
