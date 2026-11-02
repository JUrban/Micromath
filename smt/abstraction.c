#include "abstraction.h"
#include <inttypes.h>
#include <stdlib.h>

typedef struct { PrimoAbstraction a; size_t capacity,*table,table_size; } Builder;
static size_t hash(PrimoLiteral l) {
  uint64_t h=l.a*UINT64_C(0x9e3779b97f4a7c15)^(l.kind==PRIMO_BOOL ? SIZE_MAX : l.b);
  h^=h>>30; h*=UINT64_C(0xbf58476d1ce4e5b9); return h^(h>>27);
}
static size_t atom(Builder *b,PrimoLiteral l) {
  l.kind &= ~1u;
  if(!b->table_size || b->a.atom_count>=b->table_size/2) {
    size_t next=b->table_size ? b->table_size*2 : 64;
    primo_require(next>b->table_size,"atom index capacity");
    size_t *grown=primo_alloc(next,sizeof(*grown));
    for(size_t i=0;i<b->a.atom_count;++i) {
      size_t s=hash(b->a.atoms[i])&(next-1);
      while(grown[s]) s=(s+1)&(next-1);
      grown[s]=i+1;
    }
    free(b->table); b->table=grown; b->table_size=next;
  }
  size_t s=hash(l)&(b->table_size-1);
  while(b->table[s]) {
    size_t i=b->table[s]-1; PrimoLiteral r=b->a.atoms[i];
    if(r.kind==l.kind && r.a==l.a && r.b==l.b) return i+1;
    s=(s+1)&(b->table_size-1);
  }
  primo_require(b->a.atom_count<INT64_MAX,"too many SAT atoms");
  b->a.atoms=primo_grow(b->a.atoms,&b->capacity,b->a.atom_count+1,sizeof(*b->a.atoms));
  b->a.atoms[b->a.atom_count]=l;
  b->table[s]=++b->a.atom_count; return b->a.atom_count;
}
PrimoAbstraction primo_abstract(const Primo *p) {
  Builder b={0}; bool dummy=false;
  primo_require(p->clause_count<=SIZE_MAX-p->conflict_count,"clause count overflow");
  b.a.clause_count=p->clause_count+p->conflict_count;
  b.a.clauses=primo_alloc(b.a.clause_count,sizeof(*b.a.clauses));
  size_t row=0;
  for(unsigned k=0;k<2;++k) {
    const PrimoClause *cs=k ? p->conflicts : p->clauses;
    size_t n=k ? p->conflict_count : p->clause_count;
    for(size_t i=0;i<n;++i) {
      PrimoSatClause *c=b.a.clauses+row++; c->count=cs[i].count;
      c->literals=primo_alloc(c->count,sizeof(*c->literals));
      for(size_t j=0;j<c->count;++j) {
        PrimoLiteral l=cs[i].literals[j]; l.kind^=k;
        if(l.kind>=PRIMO_EQ) {
          int64_t v=(int64_t)atom(&b,l); c->literals[j]=(l.kind&1) ? -v : v;
        } else if(l.kind==PRIMO_TRUE) { c->literals[j]=INT64_MIN; dummy=true; }
      }
    }
  }
  b.a.variable_count=b.a.atom_count ? b.a.atom_count : (size_t)dummy;
  free(b.table); return b.a;
}
bool primo_write_dimacs(FILE *out,const Primo *p,const PrimoAbstraction *a) {
  fprintf(out,"p cnf %zu %zu\n",a->variable_count,a->clause_count);
  for(size_t i=0;i<a->atom_count;++i) {
    PrimoLiteral l=a->atoms[i]; fprintf(out,"c atom %zu \"",i+1);
    if(l.kind==PRIMO_EQ) fputs("(= ",out);
    primo_print_term(out,p,l.a,true);
    if(l.kind==PRIMO_EQ) { fputc(' ',out); primo_print_term(out,p,l.b,true); fputc(')',out); }
    fputs("\"\n",out);
  }
  if(!a->atom_count && a->variable_count) fputs("c atom 1 dummy-for-tautologies\n",out);
  bool empty=false;
  for(size_t i=0;i<a->clause_count;++i) {
    PrimoSatClause c=a->clauses[i]; bool tautology=false,nonempty=false;
    fprintf(out,"c clause %zu %s %zu\n",i+1,i<p->clause_count ? "cnf" : "conflict",
      i<p->clause_count ? i+1 : i-p->clause_count+1);
    for(size_t j=0;j<c.count;++j) tautology |= c.literals[j]==INT64_MIN;
    if(tautology) fputs("1 -1 0\n",out);
    else {
      for(size_t j=0;j<c.count;++j) if(c.literals[j]) { fprintf(out,"%" PRId64 " ",c.literals[j]); nonempty=true; }
      fputs("0\n",out); empty |= !nonempty;
    }
  }
  return empty;
}
void primo_abstraction_free(PrimoAbstraction *a) {
  for(size_t i=0;i<a->clause_count;++i) free(a->clauses[i].literals);
  free(a->clauses); free(a->atoms); *a=(PrimoAbstraction){0};
}
