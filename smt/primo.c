#define _XOPEN_SOURCE 700
#include "primo.h"
#include "cli-file.h"
#include <ctype.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

void primo_require(bool ok, const char *message) {
  if (!ok) { fprintf(stderr,"Primo: %s\n",message); exit(EXIT_FAILURE); }
}
void *primo_alloc(size_t count, size_t size) {
  primo_require(size && count <= SIZE_MAX / size,"array size overflow");
  void *p=calloc(count ? count : 1,size);
  primo_require(p != NULL,"out of memory");
  return p;
}
void *primo_grow(void *p, size_t *capacity, size_t count, size_t size) {
  if (count <= *capacity) return p;
  size_t n=*capacity ? *capacity : 16;
  while (n < count) { primo_require(n <= SIZE_MAX/2,"array size overflow"); n*=2; }
  primo_require(n <= SIZE_MAX/size,"array size overflow");
  p=realloc(p,n*size);
  primo_require(p != NULL,"out of memory");
  *capacity=n;
  return p;
}
static char *copy(const char *s) {
  size_t n=strlen(s)+1;
  char *p=primo_alloc(n,1);
  memcpy(p,s,n);
  return p;
}

/* String indexes serve source lookup and output-name collision checks.
 * Keys are owned by declarations or metadata, never by the index. */
typedef struct { const char *key; size_t value; } Entry;
typedef struct { Entry *entries; size_t count, capacity; } Index;
static Index source_names;
static uint64_t hash_string(const char *s) {
  uint64_t h=UINT64_C(14695981039346656037);
  for (; *s; ++s) h=(h^(unsigned char)*s)*UINT64_C(1099511628211);
  return h;
}
static size_t lookup(const Index *index, const char *key) {
  if (!index->capacity) return 0;
  size_t slot=hash_string(key)&(index->capacity-1);
  while (index->entries[slot].key) {
    if (!strcmp(index->entries[slot].key,key)) return index->entries[slot].value;
    slot=(slot+1)&(index->capacity-1);
  }
  return 0;
}
static void insert(Index *index, const char *key, size_t value) {
  if (!index->capacity || index->count >= index->capacity/2) {
    size_t capacity=index->capacity ? index->capacity*2 : 32;
    primo_require(capacity > index->capacity,"name index overflow");
    Entry *entries=primo_alloc(capacity,sizeof(*entries));
    for (size_t i=0; i<index->capacity; ++i) if (index->entries[i].key) {
      size_t slot=hash_string(index->entries[i].key)&(capacity-1);
      while (entries[slot].key) slot=(slot+1)&(capacity-1);
      entries[slot]=index->entries[i];
    }
    free(index->entries); index->entries=entries; index->capacity=capacity;
  }
  size_t slot=hash_string(key)&(index->capacity-1);
  while (index->entries[slot].key) {
    if (!strcmp(index->entries[slot].key,key)) return;
    slot=(slot+1)&(index->capacity-1);
  }
  index->entries[slot]=(Entry){key,value};
  ++index->count;
}

/* Tokenize the small .primo language, including SMT-style quoted identifiers
 * and semicolon comments. Strings are tokenized for skipping conflicts, but
 * are not accepted as terms or declarations. */
enum { END, OPEN, CLOSE, ATOM, STRING };
typedef struct {
  FILE *file;
  const char *path;
  int c, kind;
  size_t line, token_line, capacity;
  char *word;
  bool quoted;
} Reader;
static Reader reader;
static _Noreturn void error(size_t line, const char *format, ...) {
  fprintf(stderr,"%s:%zu: ",reader.path,line);
  va_list ap; va_start(ap,format); vfprintf(stderr,format,ap); va_end(ap);
  fputc('\n',stderr); exit(EXIT_FAILURE);
}
static void take(void) {
  if (reader.c == '\n') ++reader.line;
  reader.c=fgetc(reader.file);
  if (reader.c == EOF && ferror(reader.file)) error(reader.line,"input read error");
  if (!reader.c) error(reader.line,"NUL byte in input");
}
static void next(void) {
  for (;;) {
    while (reader.c != EOF && isspace((unsigned char)reader.c)) take();
    if (reader.c != ';') break;
    while (reader.c != EOF && reader.c != '\n') take();
  }
  reader.token_line=reader.line; reader.quoted=false;
  if (reader.c == EOF) { reader.kind=END; return; }
  if (reader.c == '(' || reader.c == ')') {
    reader.kind=reader.c == '(' ? OPEN : CLOSE; take(); return;
  }
  int delimiter=reader.c == '|' || reader.c == '"' ? reader.c : 0;
  reader.kind=delimiter == '"' ? STRING : ATOM;
  reader.quoted=delimiter == '|';
  if (delimiter) take();
  size_t n=0;
  for (;;) {
    if (delimiter) {
      if (reader.c == EOF) error(reader.token_line,"unterminated quoted token");
      if (reader.c == delimiter) {
        take();
        if (delimiter != '"' || reader.c != '"') break;
      }
    } else if (reader.c == EOF || isspace((unsigned char)reader.c) ||
               strchr("();|\"",reader.c)) break;
    reader.word=primo_grow(reader.word,&reader.capacity,n+2,1);
    reader.word[n++]=(char)reader.c;
    take();
  }
  reader.word=primo_grow(reader.word,&reader.capacity,n+1,1);
  reader.word[n]=0;
  if (!delimiter && !n) error(reader.token_line,"expected a token");
}
static bool word(const char *s) {
  return reader.kind == ATOM && !reader.quoted && !strcmp(reader.word,s);
}
static void expect_kind(int kind, const char *message) {
  if (reader.kind != kind) error(reader.token_line,"%s",message);
  next();
}

typedef struct Expr {
  char *text;
  bool quoted;
  size_t line, count, capacity;
  struct Expr **items;
} Expr;
static Expr *expression(unsigned depth) {
  if (depth > 1024) error(reader.token_line,"expression nesting exceeds 1024");
  Expr *e=primo_alloc(1,sizeof(*e)); e->line=reader.token_line;
  if (reader.kind == ATOM) {
    e->text=copy(reader.word); e->quoted=reader.quoted; next(); return e;
  }
  expect_kind(OPEN,"expected a symbol or parenthesized expression");
  while (reader.kind != CLOSE) {
    if (reader.kind == END) error(e->line,"unclosed expression");
    e->items=primo_grow(e->items,&e->capacity,e->count+1,sizeof(*e->items));
    e->items[e->count++]=expression(depth+1);
  }
  next(); return e;
}
static void free_expr(Expr *e) {
  for (size_t i=0; i<e->count; ++i) free_expr(e->items[i]);
  free(e->text); free(e->items); free(e);
}
static bool atom(const Expr *e, const char *s) {
  return e->text && !e->quoted && !strcmp(e->text,s);
}
static bool form(const Expr *e, const char *s) {
  return !e->text && e->count && atom(e->items[0],s);
}

typedef PrimoDecl Declaration;
static Declaration *declarations;
static size_t declaration_count, declaration_capacity;
static char *sort_name;
static void same_sort(const Expr *e) {
  if (!e->text || strcmp(e->text,sort_name)) error(e->line,"expected the single sort '%s'",sort_name);
}
static void declaration(Expr *e) {
  if (form(e,"declare-sort")) {
    if (sort_name || e->count != 3 || !e->items[1]->text || !atom(e->items[2],"0") || atom(e->items[1],"Bool"))
      error(e->line,"expected exactly one uninterpreted sort of arity zero");
    sort_name=copy(e->items[1]->text); return;
  }
  if (!sort_name) error(e->line,"declare the single sort before its constants and functions");
  size_t arity; const Expr *result;
  if (form(e,"declare-fun") && e->count == 4 && !e->items[2]->text) {
    arity=e->items[2]->count;
    for (size_t i=0; i<arity; ++i) same_sort(e->items[2]->items[i]);
    result=e->items[3];
  } else if (form(e,"declare-const") && e->count == 3) {
    arity=0; result=e->items[2];
  } else error(e->line,"expected declare-fun or declare-const");
  bool boolean=atom(result,"Bool");
  if (boolean) {
    if (arity) error(result->line,"only zero-argument Boolean declarations are supported");
  } else same_sort(result);
  Expr *name=e->items[1];
  if (!name->text || !*name->text) error(name->line,"expected a nonempty symbol name");
  if (!name->quoted && (atom(name,"true") || atom(name,"false") || atom(name,"not") || atom(name,"=")))
    error(name->line,"reserved input symbol '%s'",name->text);
  if (lookup(&source_names,name->text)) error(name->line,"duplicate declaration '%s'",name->text);
  declarations=primo_grow(declarations,&declaration_capacity,declaration_count+1,sizeof(*declarations));
  Declaration *d=declarations+declaration_count++;
  *d=(Declaration){.name=copy(name->text),.arity=arity,.line=name->line,.boolean=boolean};
  insert(&source_names,d->name,declaration_count);
}

static Primo problem;
static size_t term_capacity, table_capacity, *term_table;
static uint64_t mix(uint64_t h) {
  h^=h>>30; h*=UINT64_C(0xbf58476d1ce4e5b9); h^=h>>27;
  h*=UINT64_C(0x94d049bb133111eb); return h^(h>>31);
}
static size_t intern(size_t function, size_t *args) {
  size_t arity=declarations[function].arity;
  uint64_t hash=mix(function+1);
  for (size_t i=0;i<arity;++i) hash=mix(hash^mix(args[i]+1));
  if (!table_capacity || problem.term_count >= table_capacity/2) {
    size_t capacity=table_capacity ? table_capacity*2 : 64;
    primo_require(capacity>table_capacity,"term index overflow");
    size_t *table=primo_alloc(capacity,sizeof(*table));
    for (size_t i=0;i<problem.term_count;++i) {
      size_t slot=problem.terms[i].hash&(capacity-1);
      while (table[slot]) slot=(slot+1)&(capacity-1);
      table[slot]=i+1;
    }
    free(term_table); term_table=table; table_capacity=capacity;
  }
  size_t slot=hash&(table_capacity-1);
  while (term_table[slot]) {
    size_t i=term_table[slot]-1; PrimoTerm t=problem.terms[i];
    if (t.function==function && t.hash==hash && (!arity || !memcmp(args,t.args,arity*sizeof(*args)))) {
      free(args); return i;
    }
    slot=(slot+1)&(table_capacity-1);
  }
  problem.terms=primo_grow(problem.terms,&term_capacity,problem.term_count+1,sizeof(*problem.terms));
  size_t id=problem.term_count++;
  problem.terms[id]=(PrimoTerm){function,args,hash}; term_table[slot]=id+1;
  return id;
}
static size_t data_term(const Expr *e, bool boolean) {
  const Expr *head=e->text ? e : e->count ? e->items[0] : NULL;
  if (!head || !head->text) error(e->line,"expected a declared term");
  size_t id=lookup(&source_names,head->text);
  if (!id) error(e->line,"undeclared symbol '%s'",head->text);
  const Declaration *d=declarations+--id;
  if (d->boolean!=boolean) error(e->line,"'%s' has sort %s, expected %s",d->name,
    d->boolean ? "Bool" : sort_name,boolean ? "Bool" : sort_name);
  size_t arity=d->arity, count=e->text ? 0 : e->count-1;
  if (arity!=count) error(e->line,"'%s' expects %zu arguments, got %zu",head->text,arity,count);
  size_t *args=primo_alloc(arity,sizeof(*args));
  for (size_t i=0;i<arity;++i) args[i]=data_term(e->items[i+1],false);
  return intern(id,args);
}
static PrimoLiteral literal(const Expr *e) {
  bool neg=false;
  while (form(e,"not")) {
    if (e->count!=2) error(e->line,"not expects exactly one literal");
    neg=!neg; e=e->items[1];
  }
  if (atom(e,"true")) return (PrimoLiteral){neg ? PRIMO_FALSE : PRIMO_TRUE,0,0};
  if (atom(e,"false")) return (PrimoLiteral){neg ? PRIMO_TRUE : PRIMO_FALSE,0,0};
  if (!form(e,"=")) return (PrimoLiteral){neg ? PRIMO_NOT_BOOL : PRIMO_BOOL,data_term(e,true),0};
  if (e->count!=3) error(e->line,"equality expects exactly two object terms");
  size_t a=data_term(e->items[1],false), b=data_term(e->items[2],false);
  return (PrimoLiteral){neg ? PRIMO_NEQ : PRIMO_EQ,a,b};
}
Primo primo_load(const char *path, bool read_conflicts) {
  FILE *file=!strcmp(path,"-") ? stdin : cli_fopen(path,"rb");
  if (!file) exit(EXIT_FAILURE);
  problem=(Primo){.path=path};
  reader=(Reader){.file=file,.path=path,.line=1}; take(); next();
  expect_kind(OPEN,"expected (primo-conflicts ...)");
  if (!word("primo-conflicts")) error(reader.token_line,"expected primo-conflicts wrapper");
  next(); bool version=false, logic=false, signature=false, cnf=false, conflicts=false;
  size_t clause_capacity=0, conflict_capacity=0;
  while (reader.kind!=CLOSE) {
    expect_kind(OPEN,"expected a problem section");
    if (conflicts) error(reader.token_line,"conflicts must be the last section");
    if (word("version") || word("logic")) {
      bool v=word("version");
      if ((v ? version : logic) || signature) error(reader.token_line,"duplicate or misplaced version/logic");
      next(); if (!word(v ? "1" : "QF_UF")) error(reader.token_line,"only version 1 and QF_UF are supported");
      if (v) version=true; else logic=true;
      next();
    } else if (word("signature")) {
      if (!version || !logic || signature) error(reader.token_line,"expected one signature after version and logic");
      next();
      while (reader.kind!=CLOSE) { Expr *e=expression(0); declaration(e); free_expr(e); }
      if (!sort_name) error(reader.token_line,"signature must declare one sort");
      signature=true;
    } else if (word("cnf") || word("conflicts")) {
      bool conflict=word("conflicts");
      if (!signature || (conflict ? !cnf : cnf)) error(reader.token_line,"expected signature, cnf, then optional conflicts");
      next();
      if (conflict && !read_conflicts) {
        size_t depth=0;
        while (reader.kind!=CLOSE || depth) {
          if (reader.kind==END) error(reader.token_line,"unclosed conflicts section");
          if (reader.kind==OPEN) ++depth; else if (reader.kind==CLOSE) --depth;
          next();
        }
      } else while (reader.kind!=CLOSE) {
        Expr *e=expression(0);
        if (!form(e,conflict ? "conflict" : "clause")) error(e->line,"expected %s",conflict ? "conflict" : "clause");
        PrimoClause c={.count=e->count-1,.line=e->line};
        c.literals=primo_alloc(c.count,sizeof(*c.literals));
        for (size_t i=0;i<c.count;++i) {
          c.literals[i]=literal(e->items[i+1]);
          if (conflict && c.literals[i].kind>=PRIMO_BOOL)
            error(e->items[i+1]->line,"Boolean variables are supported in CNF clauses, not in congruence conflicts");
        }
        if (conflict) {
          problem.conflicts=primo_grow(problem.conflicts,&conflict_capacity,problem.conflict_count+1,sizeof(c));
          problem.conflicts[problem.conflict_count++]=c;
        } else {
          problem.clauses=primo_grow(problem.clauses,&clause_capacity,problem.clause_count+1,sizeof(c));
          problem.clauses[problem.clause_count++]=c;
        }
        free_expr(e);
      }
      if (conflict) conflicts=true; else cnf=true;
    } else error(reader.token_line,"unknown problem section");
    expect_kind(CLOSE,"expected end of section");
  }
  next(); if (reader.kind!=END) error(reader.token_line,"data after problem");
  if (!cnf) error(reader.line,"missing cnf section");
  if (file!=stdin) primo_require(!fclose(file),"close input");
  free(reader.word); free(sort_name); sort_name=NULL;
  free(source_names.entries); source_names=(Index){0};
  free(term_table); term_table=NULL; table_capacity=term_capacity=0;
  problem.decls=declarations; problem.decl_count=declaration_count;
  declarations=NULL; declaration_count=declaration_capacity=0;
  return problem;
}
void primo_free(Primo *p) {
  for (size_t i=0;i<p->decl_count;++i) free(p->decls[i].name);
  for (size_t i=0;i<p->term_count;++i) free(p->terms[i].args);
  for (size_t i=0;i<p->clause_count;++i) free(p->clauses[i].literals);
  for (size_t i=0;i<p->conflict_count;++i) free(p->conflicts[i].literals);
  free(p->decls); free(p->terms); free(p->clauses); free(p->conflicts); *p=(Primo){0};
}
static void output_char(FILE *out, unsigned char c, bool json) {
  if (json && (c=='"' || c=='\\')) fputc('\\',out);
  if (json && c<32) fprintf(out,"\\u%04x",c); else fputc(c,out);
}
void primo_print_term(FILE *out, const Primo *p, size_t id, bool json) {
  PrimoTerm t=p->terms[id]; PrimoDecl d=p->decls[t.function];
  if (d.arity) fputc('(',out);
  bool quote=strpbrk(d.name," \t\r\n();|\"") || !strcmp(d.name,"true") || !strcmp(d.name,"false") ||
    !strcmp(d.name,"not") || !strcmp(d.name,"=");
  if (quote) fputc('|',out);
  for (const unsigned char *s=(const unsigned char *)d.name;*s;++s) output_char(out,*s,json);
  if (quote) fputc('|',out);
  for (size_t i=0;i<d.arity;++i) { fputc(' ',out); primo_print_term(out,p,t.args[i],json); }
  if (d.arity) fputc(')',out);
}


static char *canonical(const char *path) {
  char *resolved=realpath(path,NULL); if(resolved) return resolved;
  char *copy=strdup(path),*slash=strrchr(copy,'/'); const char *base=path;
  if(slash) { *slash=0; base=slash+1; }
  char *dir=realpath(slash ? (*copy ? copy : "/") : ".",NULL);
  if(!dir) { free(copy); return strdup(path); }
  resolved=primo_alloc(strlen(dir)+strlen(base)+2,1); sprintf(resolved,"%s/%s",dir,base);
  free(copy); free(dir); return resolved;
}
bool primo_same_file(const char *a,const char *b) {
  struct stat x,y; if(!stat(a,&x) && !stat(b,&y) && x.st_dev==y.st_dev && x.st_ino==y.st_ino) return true;
  char *xname=canonical(a),*yname=canonical(b); bool same=!strcmp(xname,yname); free(xname);free(yname);return same;
}
