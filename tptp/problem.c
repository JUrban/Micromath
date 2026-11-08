#define _XOPEN_SOURCE 700
#include "problem.h"
#include <ctype.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>

_Noreturn void tptp_error(const char *path, size_t line, const char *format, ...) {
  fprintf(stderr,"%s:%zu: ",path,line);
  va_list args; va_start(args,format); vfprintf(stderr,format,args); va_end(args);
  fputc('\n',stderr); exit(EXIT_FAILURE);
}
void *tptp_resize(void *old, size_t count, size_t size) {
  if (!size || count>SIZE_MAX/size) tptp_error("TPTP",0,"allocation overflow");
  void *p=realloc(old,(count ? count : 1)*size);
  if (!p) tptp_error("TPTP",0,"out of memory");
  return p;
}
void *tptp_alloc(size_t count, size_t size) {
  void *p=tptp_resize(NULL,count,size); memset(p,0,(count ? count : 1)*size); return p;
}
char *tptp_copy(const char *s) { char *p=tptp_alloc(strlen(s)+1,1); strcpy(p,s); return p; }

enum { END=256, WORD, VARIABLE, QUOTED, OBJECT, NUMBER, IMPL, REVIMPL, IFF, XOR, NEQ, NAND, NOR };
typedef struct {
  FILE *file;
  const char *path;
  int c, token;
  size_t line, token_line;
  char *word;
} Reader;
static void take(Reader *r) { if (r->c=='\n') ++r->line; r->c=fgetc(r->file); }
static void text_char(char **s, size_t *n, size_t *capacity, int c) {
  if (*n+1>=*capacity) {
    if (*capacity>SIZE_MAX/2) tptp_error("TPTP",0,"token too large");
    *capacity=*capacity ? *capacity*2 : 32; *s=tptp_resize(*s,*capacity,1);
  }
  (*s)[(*n)++]=(char)c; (*s)[*n]=0;
}
static void next(Reader *r) {
  free(r->word); r->word=NULL;
  for (;;) {
    while (r->c!=EOF && isspace((unsigned char)r->c)) take(r);
    if (r->c=='%') { while (r->c!=EOF && r->c!='\n') take(r); continue; }
    if (r->c=='/') {
      take(r); if (r->c!='*') tptp_error(r->path,r->line,"unexpected '/'");
      take(r); bool star=false, closed=false;
      while (r->c!=EOF) {
        int c=r->c; take(r);
        if (star && c=='/') { closed=true; break; } star=c=='*';
      }
      if (!closed) tptp_error(r->path,r->line,"unterminated comment");
      continue;
    }
    break;
  }
  r->token_line=r->line;
  int c=r->c;
  if (c==EOF) {
    if (ferror(r->file)) tptp_error(r->path,r->line,"read failed");
    r->token=END; return;
  }
  size_t n=0, capacity=0;
  if (c=='\'' || c=='"') {
    r->token=c=='\'' ? QUOTED : OBJECT; take(r);
    while (r->c!=c) {
      if (r->c==EOF || r->c=='\n' || r->c=='\r') tptp_error(r->path,r->line,"unterminated quoted token");
      if (r->c=='\\') {
        take(r);
        if (r->c!='\\' && r->c!=c) tptp_error(r->path,r->line,"invalid quoted escape");
      }
      if (!r->c) tptp_error(r->path,r->line,"NUL in input");
      text_char(&r->word,&n,&capacity,r->c); take(r);
    }
    take(r); if (!r->word) r->word=tptp_copy(""); return;
  }
  if (isalpha((unsigned char)c) || c=='$' || isdigit((unsigned char)c)) {
    r->token=isupper((unsigned char)c) ? VARIABLE : isdigit((unsigned char)c) ? NUMBER : WORD;
    do { text_char(&r->word,&n,&capacity,r->c); take(r); }
    while (r->c!=EOF && (isalnum((unsigned char)r->c) || r->c=='_' || r->c=='$'));
    return;
  }
  take(r); r->token=c;
  if (c=='=' && r->c=='>') { take(r); r->token=IMPL; }
  else if (c=='!' && r->c=='=') { take(r); r->token=NEQ; }
  else if (c=='~' && (r->c=='&' || r->c=='|')) { r->token=r->c=='&' ? NAND : NOR; take(r); }
  else if (c=='<') {
    if (r->c=='=') {
      take(r); r->token=REVIMPL;
      if (r->c=='>') { take(r); r->token=IFF; }
    } else if (r->c=='~') {
      take(r); if (r->c!='>') tptp_error(r->path,r->line,"expected <~>");
      take(r); r->token=XOR;
    } else tptp_error(r->path,r->line,"unexpected '<'");
  } else if (!strchr("()[],:.!?~&|=",c)) tptp_error(r->path,r->line,"unexpected character 0x%02x",c);
}
static void expect(Reader *r, int token, const char *what) {
  if (r->token!=token) tptp_error(r->path,r->token_line,"expected %s",what);
  next(r);
}
static char *name(Reader *r) {
  if (r->token!=WORD && r->token!=QUOTED && r->token!=NUMBER)
    tptp_error(r->path,r->token_line,"expected a name");
  char *s=tptp_copy(r->word); next(r); return s;
}
static TpNode *node(TpKind kind, size_t line) {
  TpNode *n=tptp_alloc(1,sizeof(*n)); n->kind=kind; n->line=line; return n;
}
static void argument(TpNode *n, TpNode *a) {
  n->args=tptp_resize(n->args,n->count+1,sizeof(*n->args)); n->args[n->count++]=a;
}
static TpNode *binary(TpKind kind, TpNode *a, TpNode *b) {
  TpNode *n=node(kind,a->line); argument(n,a); argument(n,b); return n;
}
static TpNode *negate(TpNode *a) { TpNode *n=node(TP_NOT,a->line); argument(n,a); return n; }
static void depth_check(Reader *r, unsigned depth) {
  if (depth>256) tptp_error(r->path,r->token_line,"syntax nesting exceeds 256");
}
static TpNode *term(Reader *r, unsigned depth) {
  depth_check(r,depth);
  if (r->token!=VARIABLE && r->token!=WORD && r->token!=QUOTED && r->token!=OBJECT)
    tptp_error(r->path,r->token_line,"expected an uninterpreted term (numeric terms are unsupported)");
  TpNode *n=node(r->token==VARIABLE ? TP_VAR : TP_APP,r->token_line);
  n->distinct=r->token==OBJECT; n->name=tptp_copy(r->word);
  bool builtin=r->token==WORD && r->word[0]=='$';
  if (builtin) {
    if (!strcmp(n->name,"$true")) n->kind=TP_TRUE;
    else if (!strcmp(n->name,"$false")) n->kind=TP_FALSE;
    else tptp_error(r->path,r->token_line,"unsupported defined/system symbol '%s'",n->name);
  }
  next(r);
  if (r->token=='(') {
    if (n->kind!=TP_APP || n->distinct) tptp_error(r->path,r->token_line,"invalid function head");
    next(r);
    argument(n,term(r,depth+1));
    while (r->token==',') { next(r); argument(n,term(r,depth+1)); }
    expect(r,')',"')'");
  }
  return n;
}
static TpNode *formula(Reader *, unsigned);
static TpNode *unit(Reader *r, unsigned depth) {
  depth_check(r,depth);
  if (r->token=='(') { next(r); TpNode *n=formula(r,depth+1); expect(r,')',"')'"); return n; }
  if (r->token=='~') { next(r); return negate(unit(r,depth+1)); }
  if (r->token=='!' || r->token=='?') {
    TpNode *n=node(r->token=='!' ? TP_ALL : TP_EXISTS,r->token_line);
    next(r); expect(r,'[',"'['");
    for (;;) {
      if (r->token!=VARIABLE) tptp_error(r->path,r->token_line,"expected a bound variable");
      for (size_t i=0;i<n->variable_count;++i)
        if (!strcmp(n->variables[i],r->word)) tptp_error(r->path,r->token_line,"duplicate variable in quantifier list");
      n->variables=tptp_resize(n->variables,n->variable_count+1,sizeof(*n->variables));
      n->variables[n->variable_count++]=tptp_copy(r->word); next(r);
      if (r->token!=',') break;
      next(r);
    }
    expect(r,']',"']'"); expect(r,':',"':'"); argument(n,unit(r,depth+1)); return n;
  }
  TpNode *a=term(r,depth+1);
  if (r->token=='=' || r->token==NEQ) {
    bool neg=r->token==NEQ; next(r); TpNode *b=term(r,depth+1);
    a=binary(TP_EQ,a,b); if (neg) a=negate(a);
  }
  return a;
}
static bool connective(int t) {
  return t=='&' || t=='|' || t==IMPL || t==REVIMPL || t==IFF || t==XOR || t==NAND || t==NOR;
}
static TpNode *formula(Reader *r, unsigned depth) {
  TpNode *a=unit(r,depth);
  int op=r->token;
  if (!connective(op)) return a;
  next(r); TpNode *b=unit(r,depth);
  TpKind kind=op=='&' || op==NAND ? TP_AND : op=='|' || op==NOR ? TP_OR :
    op==IFF ? TP_IFF : op==XOR ? TP_XOR : TP_IMPL;
  TpNode *n=op==REVIMPL ? binary(kind,b,a) : binary(kind,a,b);
  if (op=='&' || op=='|') while (r->token==op) { next(r); argument(n,unit(r,depth)); }
  if (connective(r->token)) tptp_error(r->path,r->token_line,"parenthesize mixed or non-associative connectives");
  return op==NAND || op==NOR ? negate(n) : n;
}
static void free_node(TpNode *n) {
  for (size_t i=0;i<n->count;++i) free_node(n->args[i]);
  for (size_t i=0;i<n->variable_count;++i) free(n->variables[i]);
  free(n->args); free(n->variables); free(n->name); free(n);
}
static void free_statement(TpStatement *s) { free_node(s->formula); free(s->name); free(s->role); free(s->path); }
void tptp_free(TpProblem *p) {
  for (size_t i=0;i<p->count;++i) free_statement(p->statements+i);
  free(p->statements); *p=(TpProblem){0};
}
static void append(TpProblem *p, TpStatement s) {
  p->statements=tptp_resize(p->statements,p->count+1,sizeof(*p->statements)); p->statements[p->count++]=s;
}
/* Source/useful-info annotations have no force in an input challenge. Skip
 * them structurally, retaining the formula's role and rejecting bad brackets. */
static void annotations(Reader *r) {
  int stack[256]; size_t depth=0;
  while (r->token!=')' || depth) {
    int t=r->token;
    if (t==END) tptp_error(r->path,r->token_line,"unterminated annotation");
    if (t=='(' || t=='[') {
      if (depth==256) tptp_error(r->path,r->token_line,"annotation nesting exceeds 256");
      stack[depth++]=t=='(' ? ')' : ']';
    } else if (t==')' || t==']') {
      if (!depth || stack[--depth]!=t) tptp_error(r->path,r->token_line,"mismatched annotation brackets");
    }
    next(r);
  }
}
static char *join(const char *dir, const char *file) {
  size_t n=strlen(dir)+strlen(file)+2;
  char *s=tptp_alloc(n,1); snprintf(s,n,"%s/%s",dir,file); return s;
}
static void read_file(TpProblem *, FILE *, const char *, const char *, const char **, size_t);
static void include(TpProblem *p, Reader *r, const char *root, const char **stack, size_t depth) {
  expect(r,'(',"'('");
  if (r->token!=QUOTED) tptp_error(r->path,r->token_line,"expected quoted include filename");
  char *file=tptp_copy(r->word); next(r);
  char **selection=NULL; size_t count=0; bool selected=false;
  if (r->token==',') {
    next(r); expect(r,'[',"'['"); selected=true;
    if (r->token!=']') for (;;) {
      selection=tptp_resize(selection,count+1,sizeof(*selection)); selection[count++]=name(r);
      if (r->token!=',') break;
      next(r);
    }
    expect(r,']',"']'");
  }
  expect(r,')',"')'"); expect(r,'.',"'.'");
  char *dir=tptp_copy(r->path), *slash=strrchr(dir,'/');
  if (slash) *slash=0; else { free(dir); dir=tptp_copy("."); }
  char *path=file[0]=='/' ? tptp_copy(file) : join(dir,file); free(dir);
  FILE *in=fopen(path,"rb");
  if (!in && file[0]!='/' && root) { free(path); path=join(root,file); in=fopen(path,"rb"); }
  if (!in) tptp_error(r->path,r->token_line,"cannot open include '%s': %s (use --include DIR)",file,strerror(errno));
  TpProblem included={0}; read_file(&included,in,path,root,stack,depth);
  if (fclose(in)) tptp_error(path,0,"close failed");
  bool *found=tptp_alloc(count,sizeof(*found));
  for (size_t i=0;i<included.count;++i) {
    bool keep=!selected;
    for (size_t j=0;j<count;++j) if (!strcmp(selection[j],included.statements[i].name)) { keep=true; found[j]=true; }
    if (keep) append(p,included.statements[i]); else free_statement(included.statements+i);
  }
  for (size_t j=0;j<count;++j) {
    if (!found[j]) tptp_error(path,0,"selected formula '%s' not found",selection[j]);
    free(selection[j]);
  }
  free(included.statements); free(selection); free(found); free(file); free(path);
}
static void read_file(TpProblem *p, FILE *file, const char *path, const char *root, const char **stack, size_t depth) {
  if (depth>=64) tptp_error(path,0,"include nesting exceeds 64");
  char *canonical=realpath(path,NULL);
  if (!canonical) canonical=tptp_copy(path);
  for (size_t i=0;i<depth;++i) if (!strcmp(canonical,stack[i])) tptp_error(path,0,"cyclic include");
  stack[depth++]=canonical;
  Reader r={.file=file,.path=path,.line=1,.c=fgetc(file)}; next(&r);
  while (r.token!=END) {
    size_t line=r.token_line;
    if (r.token!=WORD) tptp_error(path,line,"expected cnf, fof, or include");
    if (!strcmp(r.word,"include")) { next(&r); include(p,&r,root,stack,depth); continue; }
    bool cnf=!strcmp(r.word,"cnf");
    if (!cnf && strcmp(r.word,"fof")) tptp_error(path,line,"unsupported language '%s'; expected cnf or fof",r.word);
    next(&r); expect(&r,'(',"'('");
    TpStatement s={.cnf=cnf,.line=line,.path=tptp_copy(path)};
    s.name=name(&r); expect(&r,',',"','"); s.role=name(&r); expect(&r,',',"','");
    s.formula=formula(&r,0);
    if (r.token==',') { next(&r); annotations(&r); }
    expect(&r,')',"')'"); expect(&r,'.',"'.'"); append(p,s);
  }
  free(r.word); free(canonical);
}
TpProblem tptp_read(FILE *file, const char *path, const char *root) {
  TpProblem p={0}; const char *stack[64]; read_file(&p,file,path,root,stack,0); return p;
}
