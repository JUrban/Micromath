#include "ir.h"
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <stdint.h>
/* Data parser only: no Prolog execution, operators, directives or variables.
 * Interning makes repeated terms/annotations share one node. */
typedef struct {
  FILE *f;
  const char *path;
  size_t line;
  int c;
  Ir out;
} Reader;
static _Noreturn void error(Reader *r, const char *why) {
  fprintf(stderr, "%s:%zu: invalid Isinglass IR: %s\n", r->path, r->line, why);
  exit(1);
}
static void *alloc(size_t n, size_t size) {
  if (n && size > SIZE_MAX / n)
    abort();
  void *p = calloc(n ? n : 1, size);
  if (!p)
    abort();
  return p;
}
static void *resize(void *p, size_t n, size_t size) {
  if (n && size > SIZE_MAX / n)
    abort();
  p = realloc(p, (n ? n : 1) * size);
  if (!p)
    abort();
  return p;
}
static void next(Reader *r) {
  if (r->c == '\n')
    ++r->line;
  r->c = fgetc(r->f);
}
static void space(Reader *r) {
  while (isspace(r->c))
    next(r);
}
static uint64_t hash(const char *s, IrNode **a, size_t n) {
  uint64_t h = 14695981039346656037ull;
  while (*s)
    h = (h ^ (unsigned char)*s++) * 1099511628211ull;
  for (size_t i = 0; i < n; ++i)
    h = (h ^ a[i]->id) * 1099511628211ull;
  return h ^ n;
}
static IrNode *intern_owned(Ir *d, char *name, IrNode **a, size_t n) {
  if (!d->table_size || d->count >= d->table_size / 2) {
    size_t k = d->table_size ? d->table_size * 2 : 1024;
    IrNode **t = alloc(k, sizeof(*t));
    for (size_t i = 0; i < d->count; ++i) {
      IrNode *p = d->nodes[i];
      size_t j = hash(p->name, p->args, p->n) & (k - 1);
      p->next = t[j];
      t[j] = p;
    }
    free(d->table);
    d->table = t;
    d->table_size = k;
  }
  size_t j = hash(name, a, n) & (d->table_size - 1);
  for (IrNode *p = d->table[j]; p; p = p->next)
    if (p->n == n && !strcmp(p->name, name) && (!n || !memcmp(p->args, a, n * sizeof(*a)))) {
      free(name);
      free(a);
      return p;
    }
  IrNode *p = alloc(1, sizeof(*p));
  *p = (IrNode){name, n, d->count, a, d->table[j]};
  d->table[j] = p;
  if (d->count == d->capacity) {
    d->capacity = d->capacity ? d->capacity * 2 : 1024;
    d->nodes = resize(d->nodes, d->capacity, sizeof(*d->nodes));
  }
  d->nodes[d->count++] = p;
  return p;
}
IrNode *ir_node(Ir *ir, const char *name, size_t count, IrNode *const *args) {
  char *copy=alloc(strlen(name)+1,1);strcpy(copy,name);
  IrNode **children=alloc(count,sizeof(*children));
  if(count)memcpy(children,args,count*sizeof(*children));
  return intern_owned(ir,copy,children,count);
}
static char *atom(Reader *r) {
  size_t n = 0, cap = 32;
  char *s = alloc(cap, 1);
  bool quoted = r->c == '\'';
  if (quoted)
    next(r);
  for (;;) {
    int c = r->c;
    if (c == EOF) {
      if (quoted)
        error(r, "unterminated quoted atom");
      break;
    }
    if (quoted && c == '\'') {
      next(r);
      if (r->c != '\'')
        break;
      c = '\'';
    } else if (!quoted && (isspace(c) || strchr("(),[].", c)))
      break;
    else if (quoted && c == '\\') {
      next(r);
      c = r->c;
      if (c == 'n')
        c = '\n';
      else if (c == 'r')
        c = '\r';
      else if (c == 't')
        c = '\t';
      else if (c != '\\' && c != '\'')
        error(r, "unsupported atom escape");
    }
    if (!c)
      error(r, "NUL in atom");
    if (n + 2 > cap) {
      cap *= 2;
      s = resize(s, cap, 1);
    }
    s[n++] = (char)c;
    next(r);
  }
  if (!n)
    error(r, "expected atom");
  s[n] = 0;
  return s;
}
static IrNode *read_node(Reader *r, unsigned depth) {
  if (depth > 512)
    error(r, "nesting limit exceeded");
  space(r);
  bool list = r->c == '[';
  char *name = list ? strdup("[]") : atom(r);
  space(r);
  IrNode **a = NULL;
  size_t n = 0, cap = 0;
  if (list || r->c == '(') {
    int end = list ? ']' : ')';
    next(r);
    space(r);
    if (r->c != end)
      for (;;) {
        if (n == cap) {
          cap = cap ? cap * 2 : 4;
          a = resize(a, cap, sizeof(*a));
        }
        a[n++] = read_node(r, depth + 1);
        space(r);
        if (r->c != ',')
          break;
        next(r);
      }
    if (r->c != end)
      error(r, "expected closing delimiter");
    next(r);
  }
  return intern_owned(&r->out, name, a, n);
}
Ir ir_read(FILE *f, const char *path) {
  Reader r = {.f = f, .path = path, .line = 1, .c = fgetc(f)};
  size_t cap = 0;
  for (;;) {
    space(&r);
    if (r.c == EOF)
      break;
    IrNode *n = read_node(&r, 0);
    space(&r);
    if (r.c != '.')
      error(&r, "expected record terminator");
    next(&r);
    if (r.out.record_count == cap) {
      cap = cap ? 2 * cap : 32;
      r.out.records = resize(r.out.records, cap, sizeof(*r.out.records));
    }
    r.out.records[r.out.record_count++] = n;
  }
  if (ferror(f))
    error(&r, "read failed");
  return r.out;
}
void ir_free(Ir *d) {
  for (size_t i = 0; i < d->count; ++i) {
    IrNode *n = d->nodes[i];
    free(n->name);
    free(n->args);
    free(n);
  }
  free(d->nodes);
  free(d->records);
  free(d->table);
  memset(d, 0, sizeof(*d));
}
bool ir_is(const IrNode *n, const char *s, size_t k) {
  return n && n->n == k && !strcmp(n->name, s);
}
size_t ir_number(const IrNode *n) {
  if (!n || n->n || !*n->name)
    goto bad;
  size_t out = 0;
  for (const char *p = n->name; *p; ++p) {
    if (*p < '0' || *p > '9' || out > (SIZE_MAX - (*p - '0')) / 10)
      goto bad;
    out = 10 * out + (*p - '0');
  }
  return out;
bad:
  fputs("Invalid IR numeric identifier\n", stderr);
  exit(1);
}
