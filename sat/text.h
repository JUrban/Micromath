#ifndef SAT_TEXT_H
#define SAT_TEXT_H
/* Shared strict token input for DIMACS, LRAT, and SAT models. */
#include <ctype.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "prover/core/theory.h"

typedef struct { FILE *f; char *line,*cursor; size_t capacity,number; const char *path; } Reader;
static inline void fail(Reader *r, const char *what) {
  fprintf(stderr,"%s:%zu: %s\n",r->path,r->number,what); exit(EXIT_FAILURE);
}
static inline char *word(Reader *r) {
  for (;;) {
    if (r->cursor) {
      while (isspace((unsigned char)*r->cursor)) ++r->cursor;
      if (*r->cursor) {
        char *start=r->cursor;
        while (*r->cursor && !isspace((unsigned char)*r->cursor)) ++r->cursor;
        if (*r->cursor) *r->cursor++=0;
        return start;
      }
    }
    ssize_t n=getline(&r->line,&r->capacity,r->f);
    if (n<0) { if (ferror(r->f)) fail(r,"read failure"); return NULL; }
    ++r->number;
    if (memchr(r->line,0,(size_t)n)) fail(r,"NUL in text input");
    r->cursor=r->line;
    while (isspace((unsigned char)*r->cursor)) ++r->cursor;
    if (*r->cursor=='c') r->cursor=NULL;
  }
}
static inline int64_t integer(Reader *r, const char *p) {
  if (!p) fail(r,"unexpected end of input");
  bool minus=*p=='-'; if (minus || *p=='+') ++p;
  if (!*p) fail(r,"expected integer");
  uint64_t n=0;
  for (;*p;++p) {
    if (*p<'0' || *p>'9' || n>((uint64_t)INT64_MAX-(unsigned)(*p-'0'))/10) fail(r,"invalid or overflowing integer");
    n=n*10+(unsigned)(*p-'0');
  }
  return minus ? -(int64_t)n : (int64_t)n;
}
static inline void *alloc(size_t n, size_t size) {
  theory_require(n<=SIZE_MAX/size,"SAT allocation overflow");
  void *p=calloc(n ? n : 1,size); theory_require(p!=NULL,"SAT allocation"); return p;
}
typedef struct { int64_t *v; size_t n,cap; } Numbers;
static inline Numbers numbers(Reader *r) {
  Numbers a={0};
  for (;;) {
    int64_t n=integer(r,word(r)); if (!n) return a;
    if (a.n==a.cap) {
      size_t next=a.cap ? a.cap*2 : 16;
      theory_require(next>a.cap && next<=SIZE_MAX/sizeof(*a.v),"SAT vector capacity");
      int64_t *p=realloc(a.v,next*sizeof(*p)); theory_require(p!=NULL,"SAT vector allocation");
      a.v=p; a.cap=next;
    }
    a.v[a.n++]=n;
  }
}
#endif
