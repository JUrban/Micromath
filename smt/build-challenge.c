#include "cli-file.h"
#include "theorem-dump.h"
#include <ctype.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

/* Statement construction only: every appended theorem is a fresh kernel
 * definition. No axiom admission or proving library is used here. */
static TheoremMetadata metadata;
static Theorem next_theorem;
static Symbol And, Or, Not, Eq, Pair, P0, P1, Let, False, True;
static size_t name_capacity, syntax_capacity;

static void require(bool ok, const char *message) {
  if (!ok) { fprintf(stderr,"SMT challenge: %s\n",message); exit(EXIT_FAILURE); }
}
static void *allocate(size_t count, size_t size) {
  require(size && count <= SIZE_MAX / size,"array size overflow");
  void *p=calloc(count ? count : 1,size);
  require(p != NULL,"out of memory");
  return p;
}
static void *reserve(void *p, size_t *capacity, size_t count, size_t size) {
  if (count <= *capacity) return p;
  size_t n=*capacity ? *capacity : 16;
  while (n < count) { require(n <= SIZE_MAX/2,"array size overflow"); n*=2; }
  require(n <= SIZE_MAX/size,"array size overflow");
  p=realloc(p,n*size);
  require(p != NULL,"out of memory");
  *capacity=n;
  return p;
}
static char *copy(const char *s) {
  size_t n=strlen(s)+1;
  char *p=allocate(n,1);
  memcpy(p,s,n);
  return p;
}

/* String indexes serve source lookup and output-name collision checks.
 * Keys are owned by declarations or metadata, never by the index. */
typedef struct { const char *key; size_t value; } Entry;
typedef struct { Entry *entries; size_t count, capacity; } Index;
static Index source_names, output_names;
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
    require(capacity > index->capacity,"name index overflow");
    Entry *entries=allocate(capacity,sizeof(*entries));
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
    reader.word=reserve(reader.word,&reader.capacity,n+2,1);
    reader.word[n++]=(char)reader.c;
    take();
  }
  reader.word=reserve(reader.word,&reader.capacity,n+1,1);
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
  Expr *e=allocate(1,sizeof(*e)); e->line=reader.token_line;
  if (reader.kind == ATOM) {
    e->text=copy(reader.word); e->quoted=reader.quoted; next(); return e;
  }
  expect_kind(OPEN,"expected a symbol or parenthesized expression");
  while (reader.kind != CLOSE) {
    if (reader.kind == END) error(e->line,"unclosed expression");
    e->items=reserve(e->items,&e->capacity,e->count+1,sizeof(*e->items));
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

typedef struct { char *name; size_t arity, line; Symbol symbol; bool boolean; } Declaration;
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
  declarations=reserve(declarations,&declaration_capacity,declaration_count+1,sizeof(*declarations));
  Declaration *d=declarations+declaration_count++;
  *d=(Declaration){.name=copy(name->text),.arity=arity,.line=name->line,.boolean=boolean};
  insert(&source_names,d->name,declaration_count);
}

static bool indexed(const char *name, const char *prefix, const char *digits) {
  size_t n=strlen(prefix);
  return !strncmp(name,prefix,n) && name[n] && strspn(name+n,digits) == strlen(name+n);
}
static bool reserved_name(const char *name) {
  return !strcmp(name,"true") || !strcmp(name,"false") || !strcmp(name,"X") || !strcmp(name,"Y") || !strcmp(name,"cnf") || !strcmp(name,"challenge") ||
    indexed(name,"cl","0123456789") || indexed(name,"s","0123456789") ||
    indexed(name,"b","0123456789") || indexed(name,"X","01") || indexed(name,"Y","01");
}
static bool identifier(const char *name) {
  if (!isalpha((unsigned char)*name) && *name != '_') return false;
  for (const char *s=name+1; *s; ++s) if (!isalnum((unsigned char)*s) && *s != '_') return false;
  return true;
}
static void label(Symbol s, const char *name, unsigned arity, unsigned binds) {
  require(!lookup(&output_names,name),"duplicate output name");
  char *owned=copy(name);
  metadata.names=reserve(metadata.names,&name_capacity,metadata.name_count+1,sizeof(*metadata.names));
  metadata.names[metadata.name_count++]=(PrintName){s,owned};
  metadata.syntax=reserve(metadata.syntax,&syntax_capacity,metadata.syntax_count+1,sizeof(*metadata.syntax));
  metadata.syntax[metadata.syntax_count++]=(SymbolSyntax){s,arity,binds};
  insert(&output_names,owned,1);
}
static void label_declaration(Declaration *d) {
  const char *name=d->name;
  char *encoded=NULL;
  if (!identifier(name) || reserved_name(name) || lookup(&output_names,name)) {
    size_t n=strlen(name);
    require(n <= (SIZE_MAX-40)/2,"name size overflow");
    encoded=allocate(2*n+40,1); memcpy(encoded,"smt_",4);
    for (size_t i=0; i<n; ++i) sprintf(encoded+4+2*i,"%02x",(unsigned char)name[i]);
    size_t suffix=0;
    while (lookup(&output_names,encoded) || lookup(&source_names,encoded))
      snprintf(encoded+4+2*n,36,"_%zu",++suffix);
    fprintf(stderr,"SMT challenge: renamed '%s' to '%s'\n",name,encoded);
    name=encoded;
  }
  label(d->symbol,name,d->arity ? 2 : 1,d->arity ? 2 : 0);
  free(encoded);
}
static Symbol fresh(Symbol f, Symbol a, Symbol b) {
  require(next_theorem != UINT64_MAX,"theorem capacity");
  Symbol s=new_node_def(f,a,b,next_theorem++);
  require(s != 0,"could not define symbol");
  return s;
}
/* Exact sharing of generated subterms; named declarations and clause roots
 * bypass this cache so even aliases of X or let have their own definitions. */
typedef struct { Symbol f,a,b,out; } Term;
static Term *terms;
static size_t term_count, term_capacity;
static uint64_t hash_term(Symbol f, Symbol a, Symbol b) {
  uint64_t h=f*UINT64_C(0x9e3779b97f4a7c15);
  h=(h^a)*UINT64_C(0xbf58476d1ce4e5b9);
  h=(h^b)*UINT64_C(0x94d049bb133111eb);
  return h^(h>>32);
}
static Symbol term(Symbol f, Symbol a, Symbol b) {
  if (!term_capacity || term_count >= term_capacity/2) {
    size_t capacity=term_capacity ? term_capacity*2 : 64;
    require(capacity > term_capacity,"term index overflow");
    Term *table=allocate(capacity,sizeof(*table));
    for (size_t i=0; i<term_capacity; ++i) if (terms[i].out) {
      Term t=terms[i]; size_t slot=hash_term(t.f,t.a,t.b)&(capacity-1);
      while (table[slot].out) slot=(slot+1)&(capacity-1);
      table[slot]=t;
    }
    free(terms); terms=table; term_capacity=capacity;
  }
  size_t slot=hash_term(f,a,b)&(term_capacity-1);
  while (terms[slot].out) {
    Term t=terms[slot];
    if (t.f == f && t.a == a && t.b == b) return t.out;
    slot=(slot+1)&(term_capacity-1);
  }
  Symbol s=fresh(f,a,b);
  terms[slot]=(Term){f,a,b,s}; ++term_count; return s;
}
static void variable_tree(Symbol root, const size_t *ids, size_t count, bool functions) {
  if (!count) return;
  if (count == 1) {
    Declaration *d=declarations+ids[0];
    /* Every source name gets a distinct wrapper, including the single-leaf
     * cases a=X and f=let(X,Y). No renaming of kernel or foundation symbols. */
    d->symbol=functions ? fresh(Let,X,root) : root == X ? fresh(X,X,X) : root;
    label_declaration(d); return;
  }
  size_t left=count/2+count%2;
  Symbol a=term(P0,root,root);
  variable_tree(a,ids,left,functions);
  Symbol b=term(P1,root,root);
  variable_tree(b,ids+left,count-left,functions);
}
static void build_signature(void) {
  size_t *ids=allocate(declaration_count,sizeof(*ids));
  for (unsigned functions=0; functions<2; ++functions) {
    size_t n=0;
    for (size_t i=0; i<declaration_count; ++i)
      if ((declarations[i].arity != 0) == functions) ids[n++]=i;
    variable_tree(functions ? Y : X,ids,n,functions);
  }
  free(ids);
  require(theorem_metadata_add_property(&metadata,"smt.declarations",declaration_count),"SMT declaration metadata");
  for (size_t i=0;i<declaration_count;++i) {
    char key[64]; snprintf(key,sizeof(key),"smt.declaration.%zu",i+1);
    require(theorem_metadata_add_property(&metadata,key,declarations[i].symbol),"SMT declaration metadata");
  }
}
static Symbol balanced(Symbol op, const Symbol *items, size_t count) {
  if (count == 1) return items[0];
  size_t left=count/2+count%2;
  Symbol a=balanced(op,items,left);
  Symbol b=balanced(op,items+left,count-left);
  return term(op,a,b);
}
static Symbol data_term(const Expr *e, bool boolean) {
  const Expr *head=e->text ? e : e->count ? e->items[0] : NULL;
  if (!head || !head->text) error(e->line,"expected a declared constant or function application");
  size_t id=lookup(&source_names,head->text);
  if (!id) error(e->line,"undeclared symbol '%s'",head->text);
  const Declaration *d=declarations+id-1;
  if (d->boolean!=boolean) error(e->line,"'%s' has sort %s, expected %s",d->name,
    d->boolean ? "Bool" : sort_name,boolean ? "Bool" : sort_name);
  size_t count=e->text ? 0 : e->count-1;
  if (count != d->arity) error(e->line,"'%s' expects %zu arguments, got %zu",d->name,d->arity,count);
  if (!count) return d->symbol;
  Symbol *args=allocate(count,sizeof(*args));
  for (size_t i=0; i<count; ++i) args[i]=data_term(e->items[i+1],false);
  Symbol tuple=balanced(Pair,args,count); free(args);
  return term(d->symbol,tuple,Y);
}
static Symbol literal(const Expr *e) {
  bool negative=false;
  while (form(e,"not")) {
    if (e->count != 2) error(e->line,"not expects exactly one literal");
    negative=!negative; e=e->items[1];
  }
  if (atom(e,"true")) return negative ? False : True;
  if (atom(e,"false")) return negative ? True : False;
  Symbol value;
  if (form(e,"=")) {
    if (e->count != 3) error(e->line,"equality expects exactly two object terms");
    Symbol a=data_term(e->items[1],false);
    Symbol b=data_term(e->items[2],false);
    value=term(Eq,a,b);
  } else value=data_term(e,true);
  return negative ? term(Not,value,value) : value;
}
static Symbol named_tree(Symbol op, const Symbol *items, size_t count, Symbol empty, const char *name) {
  /* Distinct names even for empty, unit, and repeated clauses. */
  Symbol s;
  if (count > 1) {
    size_t left=count/2+count%2;
    Symbol a=balanced(op,items,left);
    Symbol b=balanced(op,items+left,count-left);
    s=fresh(op,a,b);
  } else {
    Symbol root=count ? items[0] : empty;
    s=fresh(X,root,root);
  }
  label(s,name,2,2); return s;
}
static Symbol read_problem(FILE *file, const char *path) {
  reader=(Reader){.file=file,.path=path,.line=1}; take(); next();
  expect_kind(OPEN,"expected (primo-conflicts ...)");
  if (!word("primo-conflicts")) error(reader.token_line,"expected primo-conflicts wrapper");
  next();
  bool version=false, logic=false, signature=false, cnf=false, conflicts=false;
  Symbol *clauses=NULL; size_t count=0, capacity=0;
  while (reader.kind != CLOSE) {
    expect_kind(OPEN,"expected a problem section");
    if (conflicts) error(reader.token_line,"conflicts must be the last section");
    if (word("version")) {
      if (version || signature) error(reader.token_line,"duplicate or misplaced version");
      next(); if (!word("1")) error(reader.token_line,"only version 1 is supported");
      next(); version=true;
    } else if (word("logic")) {
      if (logic || signature) error(reader.token_line,"duplicate or misplaced logic");
      next(); if (!word("QF_UF")) error(reader.token_line,"only QF_UF is supported");
      next(); logic=true;
    } else if (word("signature")) {
      if (!version || !logic || signature) error(reader.token_line,"expected one signature after version and logic");
      next();
      while (reader.kind != CLOSE) { Expr *e=expression(0); declaration(e); free_expr(e); }
      if (!sort_name) error(reader.token_line,"signature must declare one sort");
      build_signature(); signature=true;
    } else if (word("cnf")) {
      if (!signature || cnf) error(reader.token_line,"expected one cnf after signature");
      next();
      while (reader.kind != CLOSE) {
        Expr *e=expression(0);
        if (!form(e,"clause")) error(e->line,"expected (clause LITERAL ...)");
        size_t n=e->count-1; Symbol *items=allocate(n,sizeof(*items));
        for (size_t i=0; i<n; ++i) items[i]=literal(e->items[i+1]);
        clauses=reserve(clauses,&capacity,count+1,sizeof(*clauses));
        char name[64]; snprintf(name,sizeof(name),"cl%zu",count+1);
        clauses[count++]=named_tree(Or,items,n,False,name);
        free(items); free_expr(e);
      }
      cnf=true;
    } else if (word("conflicts")) {
      if (!cnf) error(reader.token_line,"conflicts must follow cnf");
      next(); size_t depth=0;
      while (reader.kind != CLOSE || depth) {
        if (reader.kind == END) error(reader.token_line,"unclosed conflicts section");
        if (reader.kind == OPEN) ++depth;
        else if (reader.kind == CLOSE) --depth;
        next();
      }
      conflicts=true;
    } else error(reader.token_line,"unknown problem section");
    expect_kind(CLOSE,"expected end of section");
  }
  next(); if (reader.kind != END) error(reader.token_line,"data after problem");
  if (!cnf) error(reader.line,"missing cnf section");
  Symbol result=named_tree(And,clauses,count,True,"cnf");
  free(clauses); free(reader.word); return result;
}
static Symbol named(const char *name) {
  Symbol s;
  if (!theorem_metadata_symbol_id(&metadata,name,&s) || s <= Y || s > get_last_const()) {
    fprintf(stderr,"SMT challenge: missing, ambiguous, or unregistered foundation symbol '%s'\n",name);
    exit(EXIT_FAILURE);
  }
  return s;
}
static void usage(FILE *out) {
  fputs("Usage: smt/build-challenge AXIOMS.umd INPUT.primo CHALLENGE.umd\n"
        "Encode object equalities and Boolean-variable clauses from primo-conflicts version 1.\n"
        "Load at least the equality fragment; trailing conflicts are optional and ignored.\n"
        "Any path may be -; at most one input may use stdin.\n",out);
}
int main(int argc, char **argv) {
  if (argc == 2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) { usage(stdout); return 0; }
  if (argc != 4) { usage(stderr); return EXIT_FAILURE; }
  require(strcmp(argv[1],"-") || strcmp(argv[2],"-"),"the two inputs cannot both use stdin");
  FILE *in=!strcmp(argv[1],"-") ? stdin : cli_fopen(argv[1],"rb");
  if (!in) return EXIT_FAILURE;
  require(load_theorem_snapshot(in,&metadata),"invalid or unreadable axiom dump");
  require(fgetc(in) == EOF && !ferror(in),"trailing or unreadable axiom data");
  if (in != stdin) require(fclose(in) == 0,"close axiom dump");
  name_capacity=metadata.name_count; syntax_capacity=metadata.syntax_count;
  for (size_t i=0; i<metadata.name_count; ++i) {
    const char *name=metadata.names[i].name;
    require(strcmp(name,"cnf") && strcmp(name,"challenge") && !indexed(name,"cl","0123456789"),
            "axiom dump already contains clause or challenge names");
    insert(&output_names,name,1);
  }
  And=named("bool.And"); Or=named("bool.Or"); Not=named("bool.Not"); Eq=named("eq.Eq");
  Pair=named("bool.Pair"); P0=named("bool.P0"); P1=named("bool.P1"); Let=named("context.Let");
  False=named("bool.False"); True=named("bool.True");
  next_theorem=get_thm_used_space(); if (!next_theorem) next_theorem=1;
  in=!strcmp(argv[2],"-") ? stdin : cli_fopen(argv[2],"rb");
  if (!in) return EXIT_FAILURE;
  Symbol cnf=read_problem(in,argv[2]);
  if (in != stdin) require(fclose(in) == 0,"close problem input");
  require(!metadata.roles.challenge,"input already has a challenge");
  Symbol challenge=fresh(Not,cnf,cnf);
  require(theorem_metadata_set_role(&metadata,"challenge",challenge) &&
    theorem_metadata_add_syntax(&metadata,challenge,2,2),"challenge role and syntax");
  FILE *out=!strcmp(argv[3],"-") ? stdout : cli_fopen(argv[3],"wb");
  if (!out) return EXIT_FAILURE;
  require(dump_theorem_snapshot_metadata(out,&metadata),"write challenge dump");
  require(fflush(out) == 0,"flush challenge output");
  if (out != stdout) require(fclose(out) == 0,"close challenge output");
  for (size_t i=0; i<declaration_count; ++i) free(declarations[i].name);
  free(declarations); free(sort_name); free(source_names.entries); free(output_names.entries); free(terms);
  free_theorem_metadata(&metadata);
  return 0;
}
