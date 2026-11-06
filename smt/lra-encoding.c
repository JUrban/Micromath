/* SMT2 statement construction, without proving code or axiom admission.
 * The source assertions remain the challenge. Tseitin clauses are separately
 * defined expressions, NOT registered true theorems. A prover must establish
 * the global clauses and derive the assertion clauses from the source. */
#include "lra-encoding.h"
#include "definitions/rationals.h"
#include "definitions/numerals.h"
#include <ctype.h>
#include <limits.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

static const char *input_path;
static _Noreturn void fail(size_t line,const char *fmt,...) {
  fprintf(stderr,"%s:%zu: ",input_path ? input_path : "LRA challenge",line);
  va_list ap;va_start(ap,fmt);vfprintf(stderr,fmt,ap);va_end(ap);
  fputc('\n',stderr);exit(EXIT_FAILURE);
}
static void *resize(void *p,size_t n,size_t size) {
  if (size && n>SIZE_MAX/size) fail(0,"allocation size overflow");
  p=realloc(p,(n?n:1)*size);if (!p) fail(0,"out of memory");return p;
}
static char *copy(const char *s) { size_t n=strlen(s)+1;char *p=resize(NULL,n,1);memcpy(p,s,n);return p; }
#define APPEND(v,n,cap,item) do { if ((n)==(cap)) { if ((cap)>SIZE_MAX/2) fail(0,"array too large"); (cap)=(cap)?(cap)*2:16; (v)=resize(v,cap,sizeof(*(v))); } (v)[(n)++]=(item); } while (0)

typedef LraExpr Expr;
static FILE *source;
static int ch;
static size_t line=1;
static void take(void) { if (ch=='\n') ++line;ch=fgetc(source);if (!ch) fail(line,"NUL byte");if (ch==EOF && ferror(source)) fail(line,"read error"); }
static void space(void) { for (;;) { while (ch!=EOF && isspace((unsigned char)ch)) take();if (ch!=';') return;while (ch!=EOF && ch!='\n') take(); } }
static Expr *parse(unsigned depth) {
  if (depth>512) fail(line,"nesting exceeds 512");
  space();Expr *e=calloc(1,sizeof(*e));if (!e) fail(line,"out of memory");e->line=line;
  if (ch=='(') {
    take();space();while (ch!=')') { if (ch==EOF) fail(e->line,"unclosed expression");Expr *a=parse(depth+1);APPEND(e->items,e->n,e->cap,a);space(); }take();return e;
  }
  if (ch==EOF || ch==')') fail(line,"expected expression");
  int delimiter=(ch=='|' || ch=='"') ? ch : 0;
  e->quoted=delimiter=='|';e->string=delimiter=='"';if (delimiter) take();
  size_t n=0,cap=0;
  for (;;) {
    if (delimiter) {
      if (ch==EOF) fail(e->line,"unclosed quoted token");
      if (ch==delimiter) { take();if (delimiter!='"' || ch!='"') break; }
      if (e->quoted && ch=='\\') fail(e->line,"backslash in quoted identifier");
    } else if (ch==EOF || isspace((unsigned char)ch) || strchr("();|\"",ch)) break;
    APPEND(e->text,n,cap,(char)ch);take();
  }
  if (!n && !delimiter) fail(line,"empty token");
  APPEND(e->text,n,cap,0);return e;
}
static void free_expr(Expr *e) { for (size_t i=0;i<e->n;++i) free_expr(e->items[i]);free(e->items);free(e->text);free(e); }
static bool atom(const Expr *e,const char *s) { return e->text && !e->quoted && !e->string && !strcmp(e->text,s); }
static bool form(const Expr *e,const char *s) { return e->n && atom(e->items[0],s); }
static void count(const Expr *e,size_t n) { if (e->n!=n) fail(e->line,"expected %zu arguments",n-1); }

typedef LraSort Sort;
#define REAL LRA_REAL
#define BOOL LRA_BOOL
/* numeric means a literal (possibly signed), so denominator-zero detection is
 * exact and cannot be bypassed by decimals or a unary minus. Computed constant
 * denominators are deliberately unsupported, rather than guessed nonzero. */
typedef LraValue Value;
typedef struct { const char *name;Sort sort;Value value;bool visible; } Decl;
static Decl *decls;static size_t decl_count,decl_cap;
typedef struct Binding { const char *name;Value value;const struct Binding *next; } Binding;
static TheoremMetadata *metadata;
static bool importing;
static bool integers;
static const char *domain="lra";
static DefinitionState *state;
static Symbol And,Or,Not,Impl,Eq,Ite,Pair,P0,P1,Round,False,True,ToRat;
static unsigned namespace;
static size_t label_serial;
static char *source_key(const char *name) {
  size_t n=strlen(name);if (n>SIZE_MAX-64) fail(0,"source name too large");
  char *key=resize(NULL,n+64,1);snprintf(key,n+64,"smt.%s.%u.input-index.%s",domain,namespace,name);return key;
}
static size_t source_index(const char *name) {
  char *key=source_key(name);uint64_t index=0;
  theorem_metadata_property(metadata,key,&index);free(key);
  if (index>decl_count) fail(0,"invalid source name index");
  return (size_t)index;
}
static Symbol unary(Symbol f,Symbol a) { return definition_unary(state,f,a); }
static Symbol binary(Symbol f,Symbol a,Symbol b) { return definition_term(state,f,a,b); }
static Symbol rational_op(Symbol (*get)(DefinitionState *),const char *infix) {
  if (integers) {
    if (get==require_rational_add) get=require_integer_add;
    else if (get==require_rational_mul) get=require_integer_mul;
    else if (get==require_rational_less) get=require_integer_less;
    else if (get==require_rational_le) get=require_integer_le;
    else fail(0,"operation outside supported integer fragment");
  }
  Symbol s=get(state);definitions_require(theorem_metadata_add_infix(metadata,s,infix),"LRA infix metadata");return s;
}
static bool indexed(const char *s,const char *prefix,const char *digits) { size_t n=strlen(prefix);return !strncmp(s,prefix,n) && s[n] && strspn(s+n,digits)==strlen(s+n); }
static bool name_used(const char *s) { Symbol unused;return theorem_metadata_symbol(metadata,s,&unused); }
static bool safe_name(const char *s) {
  if (!*s || (!isalpha((unsigned char)*s) && *s!='_')) return false;
  for (const char *p=s;*p;++p) if (!isalnum((unsigned char)*p) && *p!='_') return false;
  return strcmp(s,"X") && strcmp(s,"Y") && strcmp(s,"true") && strcmp(s,"false") && strcmp(s,"challenge") && !indexed(s,"s","0123456789") && !indexed(s,"b","0123456789") && !indexed(s,"X","01") && !indexed(s,"Y","01");
}
static void label(Symbol s,const char *wanted) {
  if (importing) return;
  char fallback[64];const char *name=wanted;
  if (!safe_name(name) || name_used(name)) {
    bool used;
    do {
      snprintf(fallback,sizeof(fallback),"%sSymbol%zu",domain,++label_serial);used=name_used(fallback);
      for (size_t i=0;i<decl_count;++i) if (!strcmp(decls[i].name,fallback)) used=true;
    } while (used);
    name=fallback;
    fprintf(stderr,"%s challenge: display name '%s' renamed to '%s'\n",integers?"LIA":"LRA",wanted,name);
  }
  definitions_require(theorem_metadata_add_name(metadata,s,name),"LRA display name");
  definitions_require(theorem_metadata_add_syntax(metadata,s,2,0),"LRA symbol syntax");
}
static void identifier(const char *category,size_t i,Symbol s) {
  if (importing) return;
  char key[128];snprintf(key,sizeof(key),"smt.%s.%u.%s.%zu",domain,namespace,category,i);
  definitions_require(theorem_metadata_add_symbol_id(metadata,key,s),"LRA identifier");
}
static void property(const char *category,size_t i,uint64_t value) {
  if (importing) return;
  char key[128];snprintf(key,sizeof(key),"smt.%s.%u.%s.%zu",domain,namespace,category,i);
  definitions_require(theorem_metadata_add_property(metadata,key,value),"LRA property");
}
static Symbol named(Symbol body,const char *name) { if (importing) return body;Symbol s=definition_fresh(state,X,body,body);label(s,name);return s; }

typedef LraBoolean Boolean;
#define LEAF LRA_LEAF
#define CONJ LRA_CONJ
#define DISJ LRA_DISJ
#define IMPLIES LRA_IMPLIES
#define EQUIV LRA_EQUIV
#define CONDITIONAL LRA_CONDITIONAL
#define FIXED_FALSE LRA_FIXED_FALSE
#define FIXED_TRUE LRA_FIXED_TRUE
static Boolean *booleans;static size_t bool_count,bool_cap;
static int *bool_index;static size_t index_size;
static void index_symbol(Symbol s) {
  if (s>=index_size) {
    size_t old=index_size;
    if (s>SIZE_MAX/2-16) fail(0,"symbol index too large");
    index_size=2*((size_t)s+16);bool_index=resize(bool_index,index_size,sizeof(*bool_index));
    memset(bool_index+old,0,(index_size-old)*sizeof(*bool_index));
  }
}
static Value boolean(Symbol s,int kind,int a,int b,int c) {
  index_symbol(s);
  int lit=bool_index[s];
  if (!lit) {
    if (bool_count>=INT_MAX) fail(0,"too many Boolean nodes");
    APPEND(booleans,bool_count,bool_cap,((Boolean){s,kind,a,b,c}));
    lit=(int)bool_count;bool_index[s]=lit;
    identifier("atom",bool_count,s);
    property("atom-kind",bool_count,kind);
    property("atom-a",bool_count,2*(uint64_t)abs(a)+(a<0));
    property("atom-b",bool_count,2*(uint64_t)abs(b)+(b<0));
    property("atom-c",bool_count,2*(uint64_t)abs(c)+(c<0));
    if (kind!=LEAF && kind!=FIXED_FALSE && kind!=FIXED_TRUE && !theorem_metadata_name(metadata,s)) {
      char name[64];snprintf(name,sizeof(name),"%sBool%d",domain,lit);label(s,name);
    }
  }
  return (Value){.s=s,.sort=BOOL,.lit=lit};
}
static Symbol literal(int lit) {
  Symbol s=booleans[(size_t)abs(lit)-1].s;
  if (lit<0) { s=unary(Not,s);index_symbol(s);if (!bool_index[s]) bool_index[s]=lit; }
  return s;
}
static Value negate(Value a) { a.lit=-a.lit;a.s=literal(a.lit);return a; }
static Value connective(int kind,Value a,Value b) {
  Symbol f=kind==CONJ?And:kind==DISJ?Or:kind==IMPLIES?Impl:Eq;
  return boolean(binary(f,a.s,b.s),kind,a.lit,b.lit,0);
}
static Value balanced(Value *a,size_t n,int kind,Symbol f) {
  if (n==1) return a[0];
  size_t m=n/2;Value left=balanced(a,m,kind,f),right=balanced(a+m,n-m,kind,f);
  if (kind>=0) return connective(kind,left,right);
  return (Value){.s=binary(f,left.s,right.s),.sort=REAL,.constant=left.constant && right.constant};
}
static void expect(Value a,Sort sort,size_t line) { if (a.sort!=sort) fail(line,"expected %s expression",sort==BOOL?"Bool":integers?"Int":"Real"); }
static Sort sort(const Expr *e) { if (atom(e,integers?"Int":"Real")) return REAL;if (atom(e,"Bool")) return BOOL;fail(e->line,"only %s and Bool sorts are supported",integers?"Int":"Real"); }
static Value numeral(const Expr *e) {
  const char *t=e->text;size_t n=strlen(t),dot=n;
  bool zero=true;
  for (size_t i=0;i<n;++i) {
    if (t[i]=='.' && dot==n) dot=i;
    else if (t[i]<'0' || t[i]>'9') fail(e->line,"invalid numeral '%s'",t);
    else if (t[i]!='0') zero=false;
  }
  if (!n || dot==0 || dot==n-1) fail(e->line,"invalid decimal");
  char *digits=copy(t);if (dot<n) memmove(digits+dot,digits+dot+1,n-dot);
  Symbol s=definition_numeral(state,digits);free(digits);
  if (dot<n) {
    if (integers) fail(e->line,"decimal numerals are not integers");
    size_t places=n-dot-1;char *den=resize(NULL,places+2,1);den[0]='1';memset(den+1,'0',places);den[places+1]=0;
    Symbol d=definition_numeral(state,den);free(den);
    Symbol div=rational_op(require_rational_div," / ");s=binary(div,s,d);
  }
  return (Value){.s=s,.sort=REAL,.constant=true,.numeric=true,.zero=zero};
}
static Value compile(const Expr *,const Binding *);
static Value compile_let(const Expr *e,const Binding *outer) {
  count(e,3);const Expr *list=e->items[1];if (list->text) fail(list->line,"expected binding list");
  Binding *bindings=resize(NULL,list->n,sizeof(*bindings));const Binding *scope=outer;
  for (size_t i=0;i<list->n;++i) {
    const Expr *b=list->items[i];count(b,2);
    if (!b->items[0]->text || b->items[0]->string) fail(b->line,"expected binding name");
    for (size_t j=0;j<i;++j) if (!strcmp(bindings[j].name,b->items[0]->text)) fail(b->line,"duplicate let binding");
    /* SMT let is simultaneous: each RHS uses the outer scope. */
    bindings[i]=(Binding){b->items[0]->text,compile(b->items[1],outer),scope};scope=bindings+i;
  }
  Value result=compile(e->items[2],scope);free(bindings);return result;
}
static Value compile(const Expr *e,const Binding *scope) {
  if (e->text) {
    if (e->string) fail(e->line,"string is not a term");
    for (const Binding *b=scope;b;b=b->next) if (!strcmp(b->name,e->text)) return b->value;
    if (atom(e,"true")) return boolean(True,FIXED_TRUE,0,0,0);
    if (atom(e,"false")) return boolean(False,FIXED_FALSE,0,0,0);
    if (!e->quoted && isdigit((unsigned char)*e->text)) return numeral(e);
    size_t index=source_index(e->text);
    if (index) {
      if (!decls[index-1].visible) fail(e->line,"symbol used before its declaration");
      return decls[index-1].value;
    }
    fail(e->line,"undeclared symbol '%s'",e->text);
  }
  if (!e->n || !e->items[0]->text || e->items[0]->quoted || e->items[0]->string) fail(e->line,"expected supported operator");
  const char *op=e->items[0]->text;
  if (!strcmp(op,"let")) return compile_let(e,scope);
  size_t n=e->n-1;Value *a=resize(NULL,n,sizeof(*a));
  for (size_t i=0;i<n;++i) a[i]=compile(e->items[i+1],scope);
  Value result={0};
#define OP(s) (!strcmp(op,s))
  if (OP("not")) { count(e,2);expect(a[0],BOOL,e->line);result=negate(a[0]); }
  else if (OP("and") || OP("or") || OP("=>") || OP("xor")) {
    for (size_t i=0;i<n;++i) expect(a[i],BOOL,e->line);
    if (n<2) fail(e->line,"'%s' requires at least two arguments",op);
    if (OP("=>")) { result=a[n-1];for (size_t i=n-1;i;--i) result=connective(IMPLIES,a[i-1],result); }
    else if (OP("xor")) { result=a[0];for (size_t i=1;i<n;++i) result=negate(connective(EQUIV,result,a[i])); }
    else result=balanced(a,n,OP("and")?CONJ:DISJ,0);
  }
  else if (OP("ite")) {
    count(e,4);expect(a[0],BOOL,e->line);expect(a[1],a[2].sort,e->line);
    Symbol p=binary(Pair,a[1].s,a[2].s),s=binary(Ite,a[0].s,p);
    result=a[1].sort==BOOL ? boolean(s,CONDITIONAL,a[0].lit,a[1].lit,a[2].lit) : (Value){.s=s,.sort=REAL};
  }
  else if (OP("=") || OP("distinct") || OP("<") || OP("<=") || OP(">") || OP(">=")) {
    if (n<2) fail(e->line,"comparison requires at least two arguments");
    bool equality=OP("=") || OP("distinct");Sort expected=equality?a[0].sort:REAL;
    for (size_t i=0;i<n;++i) expect(a[i],expected,e->line);
    Value *parts=NULL;size_t used=0,cap=0;
    for (size_t i=0;i+1<n;++i) for (size_t j=i+1;j<(OP("distinct")?n:i+2);++j) {
      Value p;
      if (equality) {
        Symbol s=binary(Eq,a[i].s,a[j].s);
        p=boolean(s,expected==BOOL?EQUIV:LEAF,a[i].lit,a[j].lit,0);
        if (OP("distinct")) p=negate(p);
      } else {
        bool less=OP("<") || OP(">");Symbol f=rational_op(less?require_rational_less:require_rational_le,less?" < ":" <= ");
        bool swap=OP(">") || OP(">=");p=boolean(binary(f,a[swap?j:i].s,a[swap?i:j].s),LEAF,0,0,0);
      }
      APPEND(parts,used,cap,p);
    }
    result=balanced(parts,used,CONJ,0);free(parts);
  }
  else if (OP("+") || OP("-") || OP("*") || OP("/")) {
    if (n<(OP("-")?1u:2u)) fail(e->line,"too few arithmetic arguments");
    for (size_t i=0;i<n;++i) expect(a[i],REAL,e->line);
    if (OP("+") || OP("*")) {
      if (OP("*")) { size_t variables=0;for (size_t i=0;i<n;++i) variables+=!a[i].constant;if (variables>1) fail(e->line,"nonlinear multiplication"); }
      Symbol f=rational_op(OP("+")?require_rational_add:require_rational_mul,OP("+")?" + ":" * ");result=balanced(a,n,-1,f);
    } else if (OP("-")) {
      Symbol mul=rational_op(require_rational_mul," * ");Symbol neg=require_integer_neg(state);Symbol minus_one=unary(neg,True);
      if (n==1) { result=a[0];result.s=binary(mul,minus_one,a[0].s); }
      else { for (size_t i=1;i<n;++i) a[i].s=binary(mul,minus_one,a[i].s);Symbol add=rational_op(require_rational_add," + ");result=balanced(a,n,-1,add); }
    } else {
      if (integers) fail(e->line,"division is outside the supported LIA fragment");
      result=a[0];Symbol div=rational_op(require_rational_div," / ");
      for (size_t i=1;i<n;++i) {
        if (!a[i].numeric) fail(e->line,"division requires a literal numeric denominator (possibly signed)");
        if (a[i].zero) fail(e->line,"division by zero is unsupported: SMT division is unspecified there");
        result.s=binary(div,result.s,a[i].s);result.numeric=false;result.zero=false;
      }
    }
  } else fail(e->line,"unsupported operator '%s'",op);
#undef OP
  free(a);return result;
}

static void variables(size_t lo,size_t hi,Symbol root) {
  if (lo==hi) return;
  if (hi-lo==1) {
    Decl *d=decls+lo;Symbol value=unary(d->sort==BOOL?Round:ToRat,root);
    value=named(value,d->name);identifier("variable",lo+1,value);
    property("variable-sort",lo+1,d->sort);
    d->value=d->sort==BOOL ? boolean(value,LEAF,0,0,0) : (Value){.s=value,.sort=REAL};return;
  }
  size_t mid=lo+(hi-lo)/2;Symbol left=unary(P0,root);variables(lo,mid,left);
  Symbol right=unary(P1,root);variables(mid,hi,right);
}
static void declarations(Expr **commands,size_t n) {
  for (size_t i=0;i<n;++i) {
    Expr *e=commands[i];if (!form(e,"declare-fun") && !form(e,"declare-const")) continue;
    bool fun=form(e,"declare-fun");count(e,fun?4:3);
    if (fun && (e->items[2]->text || e->items[2]->n)) fail(e->line,"only zero-argument declarations are supported");
    Expr *name=e->items[1];if (!name->text || name->string || !*name->text) fail(e->line,"expected declaration name");
    if (!name->quoted && (isdigit((unsigned char)*name->text) || atom(name,"true") || atom(name,"false"))) fail(e->line,"reserved declaration name");
    if (source_index(name->text)) fail(e->line,"duplicate declaration '%s'",name->text);
    APPEND(decls,decl_count,decl_cap,((Decl){.name=name->text,.sort=sort(e->items[fun?3:2])}));
    char *key=source_key(name->text);
    definitions_require(theorem_metadata_add_property(metadata,key,decl_count),"source declaration index");free(key);
  }
}

typedef LraClause Clause;
static size_t gate,clausified_count;
static Clause *clauses;static size_t clause_count,clause_cap,global_count;
static void clause(bool global,size_t n,int a,int b,int c,int d) {
  Clause cl={.literals={a,b,c,d},.n=n,.global=global,.gate=gate};
  Symbol parts[4];for (size_t i=0;i<n;++i) parts[i]=literal(cl.literals[i]);
  Symbol left=parts[0],right=n>1?parts[1]:parts[0];
  if (n>2) { left=binary(Or,parts[0],parts[1]);right=n==3?parts[2]:binary(Or,parts[2],parts[3]); }
  char name[64];snprintf(name,sizeof(name),"cl%zu",clause_count+1);
  if (n==1) cl.s=named(parts[0],name);
  else if (importing) cl.s=binary(Or,left,right);
  else { cl.s=definition_fresh(state,Or,left,right);label(cl.s,name); }
  identifier(global?"global-clause":"assertion-clause",clause_count+1,cl.s);
  property("clause-size",clause_count+1,n);
  property("clause-gate",clause_count+1,gate);
  for (size_t i=0;i<n;++i) {
    char category[64];snprintf(category,sizeof(category),"clause-literal-%zu",i);
    int lit=cl.literals[i];property(category,clause_count+1,2*(uint64_t)abs(lit)+(lit<0));
  }
  APPEND(clauses,clause_count,clause_cap,cl);global_count+=global;
}
static void clausify_one(size_t i) {
    gate=i+1;Boolean v=booleans[i];int p=(int)i+1,a=v.a,b=v.b,c=v.c;
#define C1(a) clause(true,1,a,0,0,0)
#define C2(a,b) clause(true,2,a,b,0,0)
#define C3(a,b,c) clause(true,3,a,b,c,0)
    switch (v.kind) {
      case FIXED_TRUE:C1(p);break;
      case FIXED_FALSE:C1(-p);break;
      case CONJ:C2(-p,a);C2(-p,b);C3(p,-a,-b);break;
      case IMPLIES:a=-a; /* implication is disjunction with a negated premise */
        /* fall through */
      case DISJ:C3(-p,a,b);C2(p,-a);C2(p,-b);break;
      case EQUIV:C3(-p,-a,b);C3(-p,a,-b);C3(p,-a,-b);C3(p,a,b);break;
      case CONDITIONAL:C3(-a,-p,b);C3(-a,p,-b);C3(a,-p,c);C3(a,p,-c);break;
      default:break;
    }
#undef C1
#undef C2
#undef C3
  gate=0;
}
static void clausify(void) {
  for (size_t i=clausified_count;i<bool_count;++i) clausify_one(i);
  clausified_count=bool_count;
}
static Symbol conjunction(Symbol *a,size_t n) {
  if (!n) return True;
  if (n==1) return a[0];
  size_t m=n/2;
  Symbol l=conjunction(a,m),r=conjunction(a+m,n-m);return binary(And,l,r);
}

void lra_encoding_begin(DefinitionState *s,TheoremMetadata *m) {
  if (state) fail(0,"an LRA encoding is already open");
  integers=false;domain="lra";state=s;metadata=m;
#define S(name,key) name=definition_symbol(state,key)
  S(And,"bool.And");S(Or,"bool.Or");S(Not,"bool.Not");S(Impl,"bool.Impl");S(Eq,"eq.Eq");S(Ite,"ite.Ite");S(Pair,"bool.Pair");S(P0,"bool.P0");S(P1,"bool.P1");S(Round,"ite.RoundBool");S(False,"bool.False");S(True,"bool.True");
#undef S
}
void lia_encoding_begin(DefinitionState *s,TheoremMetadata *m) {
  lra_encoding_begin(s,m);integers=true;domain="lia";
}
LraExpr *lra_read(FILE *in,const char *path) {
  input_path=path;source=in;line=1;take();space();
  Expr *root=calloc(1,sizeof(*root));if (!root) fail(0,"out of memory");
  while (ch!=EOF) { Expr *e=parse(0);APPEND(root->items,root->n,root->cap,e);space(); }
  return root;
}
void lra_expr_free(LraExpr *e) { if (e) free_expr(e); }
bool lra_atom(const LraExpr *e,const char *s) { return atom(e,s); }
bool lra_form(const LraExpr *e,const char *s) { return form(e,s); }
static void prepare_arithmetic(void) {
  /* Keep the library together before projections, input aliases and clauses.
   * The same getters reuse definitions from an already developed theory. */
  if (integers) {
    ToRat=require_to_int(state);
    require_integer_neg(state);require_integer_add(state);require_integer_sub(state);
    require_integer_mul(state);require_integer_square(state);require_integer_min(state);
    require_integer_max(state);require_integer_le(state);require_integer_less(state);
    return;
  }
  ToRat=require_to_rat(state);
  require_rational_neg(state);
  require_rational_add(state);
  require_rational_sub(state);
  require_rational_mul(state);
  require_rational_inv(state);
  require_rational_div(state);
  require_rational_pos(state);
  require_rational_min(state);
  require_rational_max(state);
  require_rational_le(state);
  require_rational_less(state);
  require_integer_square(state);
}
void lra_encoding_build(const LraExpr *root) {
  Expr **commands=root->items;size_t commands_count=root->n;
  Symbol old;char key[128];
  do { if (namespace==UINT_MAX) fail(0,"too many LRA problems");++namespace;snprintf(key,sizeof(key),"smt.%s.%u.challenge.0",domain,namespace); } while (theorem_metadata_symbol_id(metadata,key,&old));
  prepare_arithmetic();
  declarations(commands,commands_count);
  size_t mid=(decl_count+1)/2;variables(0,mid,X);variables(mid,decl_count,Y);
  Value *assertions=NULL;size_t assertion_count=0,assertion_cap=0,visible=0;bool logic=false,checked=false,exited=false;
  for (size_t i=0;i<commands_count;++i) {
    Expr *e=commands[i];if (exited) fail(e->line,"command after exit");
    if (form(e,"set-logic")) { count(e,2);if (logic || visible || assertion_count || !atom(e->items[1],integers?"QF_LIA":"QF_LRA")) fail(e->line,"expected one initial set-logic %s",integers?"QF_LIA":"QF_LRA");logic=true; }
    else if (form(e,"set-info")) { count(e,3); /* annotations do not affect the statement */ }
    else if (form(e,"declare-fun") || form(e,"declare-const")) { if (!logic || checked) fail(e->line,"declaration outside problem");decls[visible++].visible=true; }
    else if (form(e,"assert")) { count(e,2);if (!logic || checked) fail(e->line,"assertion outside problem");Value v=compile(e->items[1],NULL);expect(v,BOOL,e->line);APPEND(assertions,assertion_count,assertion_cap,v); }
    else if (form(e,"check-sat")) { count(e,1);if (!logic || checked) fail(e->line,"only one nonincremental check-sat is supported");checked=true; }
    else if (form(e,"exit")) { count(e,1);exited=true; }
    else fail(e->line,"unsupported SMT2 command");
  }
  if (!logic) fail(0,"missing set-logic");
  Symbol *parts=resize(NULL,assertion_count,sizeof(*parts));for (size_t i=0;i<assertion_count;++i) parts[i]=assertions[i].s;
  Symbol original=named(conjunction(parts,assertion_count),"assertions");free(parts);identifier("assertions",0,original);
  clausify();for (size_t i=0;i<assertion_count;++i) clause(false,1,assertions[i].lit,0,0,0);
  parts=resize(NULL,clause_count,sizeof(*parts));for (size_t i=0;i<clause_count;++i) parts[i]=clauses[i].s;
  Symbol cnf=named(conjunction(parts,clause_count),"cnf");free(parts);identifier("cnf",0,cnf);
  Symbol challenge=definition_fresh(state,Not,original,original);metadata->roles.challenge=0;definition_challenge(state,challenge);identifier("challenge",0,challenge);
  property("variables",0,decl_count);property("atoms",0,bool_count);
  property("clauses",0,clause_count);property("global-clauses",0,global_count);
  /* Presentation applies also to operations loaded from a prior theory, and
   * to dependencies such as ratLe underneath ratLess. No definitions change. */
  static const struct { const char *key,*infix; } display[]={
    {"definition.arithmetic.intAdd.v1"," + "},{"definition.arithmetic.intSub.v1"," - "},
    {"definition.arithmetic.intMul.v1"," * "},{"definition.arithmetic.intLe.v1"," <= "},
    {"definition.arithmetic.intLess.v2"," < "},
    {"definition.rational.ratAdd.v2"," + "},{"definition.rational.ratSub.v3"," - "},
    {"definition.rational.ratMul.v2"," * "},{"definition.rational.ratDiv.v3"," / "},
    {"definition.rational.ratLe.v1"," <= "},{"definition.rational.ratLess.v1"," < "}
  };
  for (size_t i=0;i<sizeof(display)/sizeof(*display);++i) {
    Symbol s;if (theorem_metadata_symbol_id(metadata,display[i].key,&s))
      definitions_require(theorem_metadata_add_infix(metadata,s,display[i].infix),"LRA infix metadata");
  }

  free(assertions);
}
size_t lra_find_variable(const char *name) { return source_index(name); }
size_t lra_variable_count(void) { return decl_count; }
LraValue lra_variable(size_t i) { if (i>=decl_count) fail(0,"variable index out of range");return decls[i].value; }
const char *lra_variable_name(size_t i) { if (i>=decl_count) fail(0,"variable index out of range");return decls[i].name; }
LraValue lra_compile(const LraExpr *e) { return compile(e,NULL); }
size_t lra_boolean_count(void) { return bool_count; }
LraBoolean lra_boolean(size_t i) { if (i>=bool_count) fail(0,"Boolean index out of range");return booleans[i]; }
LraValue lra_boolean_add(Symbol s,int kind,int a,int b,int c) { return boolean(s,kind,a,b,c); }
Symbol lra_literal(int lit) { if (!lit || lit==INT_MIN || (size_t)abs(lit)>bool_count) fail(0,"literal out of range");return literal(lit); }
size_t lra_clause_count(void) { return clause_count; }
LraClause lra_clause(size_t i) { if (i>=clause_count) fail(0,"clause index out of range");return clauses[i]; }
void lra_clausify(void) { clausify(); }
static Symbol symbol(const char *category,size_t i) {
  Symbol s;char key[128];snprintf(key,sizeof(key),"smt.%s.%u.%s.%zu",domain,namespace,category,i);
  if (!theorem_metadata_symbol_id(metadata,key,&s)) fail(0,"missing metadata %s",key);
  return s;
}
Symbol lra_assertions(void) { return symbol("assertions",0); }
Symbol lra_challenge(void) { return symbol("challenge",0); }
static uint64_t get_property(const char *category,size_t i) {
  uint64_t value;char key[128];snprintf(key,sizeof(key),"smt.%s.%u.%s.%zu",domain,namespace,category,i);
  if (!theorem_metadata_property(metadata,key,&value)) fail(0,"missing metadata %s",key);
  return value;
}
static int decode_literal(uint64_t value,size_t limit) {
  uint64_t n=value/2;if (n>limit || n>INT_MAX || value==1) fail(0,"invalid literal metadata");
  return value&1 ? -(int)n : (int)n;
}
void lra_encoding_import(void) {
  importing=true;
  if (!metadata->roles.challenge) fail(0,"missing challenge role");
  for (size_t i=0;i<metadata->symbol_id_count;++i) {
    TheoremIdentifier id=metadata->symbol_ids[i];unsigned n;int end=0;
    if (id.value==metadata->roles.challenge && sscanf(id.key,integers?"smt.lia.%u.challenge.0%n":"smt.lra.%u.challenge.0%n",&n,&end)==1 && end && !id.key[end]) {
      if (namespace) fail(0,"ambiguous LRA challenge metadata");
      namespace=n;
    }
  }
  if (!namespace) fail(0,"challenge has no LRA encoding metadata");
  uint64_t vars=get_property("variables",0),atoms=get_property("atoms",0),cls=get_property("clauses",0);
  if (vars>SIZE_MAX/sizeof(Decl) || atoms>INT_MAX || cls>SIZE_MAX/sizeof(Clause)) fail(0,"LRA metadata counts too large");
  /* Every item needs an identifier, preventing tiny malformed dumps from
   * requesting unbounded allocations through a fabricated count. */
  if (vars>metadata->symbol_id_count || atoms>metadata->symbol_id_count || cls>metadata->symbol_id_count) fail(0,"LRA metadata count exceeds identifiers");
  for (size_t i=1;i<=atoms;++i) {
    uint64_t kind=get_property("atom-kind",i);
    if (kind>FIXED_TRUE) fail(0,"invalid Boolean kind");
    int a=decode_literal(get_property("atom-a",i),i-1),b=decode_literal(get_property("atom-b",i),i-1),c=decode_literal(get_property("atom-c",i),i-1);
    if ((kind>=CONJ && kind<=CONDITIONAL && (!a || !b)) || (kind==CONDITIONAL && !c)) fail(0,"missing Boolean operands");
    Value v=boolean(symbol("atom",i),kind,a,b,c);if (v.lit!=(int)i) fail(0,"duplicate Boolean symbol");
  }
  clausified_count=bool_count;
  for (size_t i=1;i<=vars;++i) {
    uint64_t tag=get_property("variable-sort",i);if (tag>BOOL) fail(0,"invalid variable sort");
    Symbol s=symbol("variable",i);
    Value v=tag==BOOL ? boolean(s,LEAF,0,0,0) : (Value){.s=s,.sort=REAL};
    APPEND(decls,decl_count,decl_cap,((Decl){.sort=tag,.value=v,.visible=true}));
  }
  char prefix[64];snprintf(prefix,sizeof(prefix),"smt.%s.%u.input-index.",domain,namespace);size_t len=strlen(prefix);
  for (size_t i=0;i<metadata->property_count;++i) {
    TheoremProperty p=metadata->properties[i];if (strncmp(p.key,prefix,len)) continue;
    if (!p.value || p.value>decl_count || decls[p.value-1].name) fail(0,"invalid source name mapping");
    decls[p.value-1].name=p.key+len;
  }
  for (size_t i=0;i<decl_count;++i) if (!decls[i].name) fail(0,"missing source name");
  uint64_t globals=get_property("global-clauses",0);if (globals>cls) fail(0,"invalid global clause count");
  for (size_t i=1;i<=cls;++i) {
    uint64_t n=get_property("clause-size",i),g=get_property("clause-gate",i);
    if (!n || n>4 || g>atoms || ((i<=globals)!=!!g)) fail(0,"invalid clause metadata");
    Clause cl={.n=n,.global=i<=globals,.s=symbol(i<=globals?"global-clause":"assertion-clause",i),.gate=g};
    for (size_t j=0;j<n;++j) {
      char category[64];snprintf(category,sizeof(category),"clause-literal-%zu",j);
      cl.literals[j]=decode_literal(get_property(category,i),atoms);if (!cl.literals[j]) fail(0,"zero clause literal");
    }
    APPEND(clauses,clause_count,clause_cap,cl);
  }
  global_count=globals;
}
void lra_write_cnf(FILE *out) {
  fprintf(out,"c source assertions plus definitional clauses; arithmetic atoms are abstract\np cnf %zu %zu\n",bool_count,clause_count);
  for (size_t i=0;i<clause_count;++i) { for (size_t j=0;j<clauses[i].n;++j) fprintf(out,"%d ",clauses[i].literals[j]);fputs("0\n",out); }
  if (fflush(out) || ferror(out)) fail(0,"write CNF error");
}
void lra_encoding_end(void) {
  free(decls);free(booleans);free(bool_index);free(clauses);
  decls=NULL;booleans=NULL;bool_index=NULL;clauses=NULL;
  decl_count=decl_cap=bool_count=bool_cap=index_size=clause_count=clause_cap=global_count=gate=clausified_count=label_serial=0;
  namespace=0;importing=false;state=NULL;metadata=NULL;input_path=NULL;
}

int lra_literal_for_symbol(Symbol s) {
  if (s<index_size && bool_index[s]) return bool_index[s];
  return boolean(s,LEAF,0,0,0).lit;
}
void lra_boolean_define(size_t index,int kind,int a,int b,int c) {
  if (!importing || index>=bool_count || booleans[index].kind!=LEAF || (kind!=CONJ && kind!=CONDITIONAL)) fail(0,"invalid LRA bridge gate");
  booleans[index].kind=kind;booleans[index].a=a;booleans[index].b=b;booleans[index].c=c;
  if (index<clausified_count) clausify_one(index);
}
