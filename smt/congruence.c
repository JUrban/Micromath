#include "congruence.h"
#include <stdlib.h>
#include <string.h>
#define NONE SIZE_MAX
typedef struct { size_t *data,count,capacity; } Vector;
typedef struct { size_t a,b,reason; } Merge;
typedef struct { size_t to,ref; } Edge;
typedef struct { Edge *data; size_t count,capacity; } Edges;
typedef struct { size_t a,b,ref; bool used; } Cache;
struct Congruence {
  const Primo *p;
  size_t *stamp,epoch,*parent,*size,*marked,mark_epoch,*back,*back_ref;
  size_t *bucket,*prev,*next,*heads,head_capacity;
  Vector *uses,needed,affected,path,search;
  Edges *edges;
  Merge *queue; size_t queue_count,queue_capacity;
  CCStep *steps; size_t step_count,step_capacity;
  Cache *cache; size_t cache_count,cache_capacity;
};
static void push(Vector *v,size_t x) {
  v->data=primo_grow(v->data,&v->capacity,v->count+1,sizeof(x)); v->data[v->count++]=x;
}
static size_t find(Congruence *c,size_t x) {
  while(c->parent[x]!=x) { c->parent[x]=c->parent[c->parent[x]]; x=c->parent[x]; } return x;
}
static uint64_t mix(uint64_t h) { h^=h>>30; h*=UINT64_C(0xbf58476d1ce4e5b9); h^=h>>27; h*=UINT64_C(0x94d049bb133111eb); return h^(h>>31); }
static size_t hash(Congruence *c,size_t t) {
  PrimoTerm d=c->p->terms[t]; uint64_t h=mix(d.function+1);
  for(size_t i=0;i<c->p->decls[d.function].arity;++i) h=mix(h^mix(find(c,d.args[i])+1));
  return h&(c->head_capacity-1);
}
static bool same(Congruence *c,size_t a,size_t b) {
  PrimoTerm x=c->p->terms[a],y=c->p->terms[b];
  if(x.function!=y.function) return false;
  for(size_t i=0;i<c->p->decls[x.function].arity;++i) if(find(c,x.args[i])!=find(c,y.args[i])) return false;
  return true;
}
static void enqueue(Congruence *c,size_t a,size_t b,size_t reason) {
  c->queue=primo_grow(c->queue,&c->queue_capacity,c->queue_count+1,sizeof(*c->queue));
  c->queue[c->queue_count++]=(Merge){a,b,reason};
}
static void remove_signature(Congruence *c,size_t t) {
  if(c->prev[t]==NONE) c->heads[c->bucket[t]]=c->next[t]; else c->next[c->prev[t]]=c->next[t];
  if(c->next[t]!=NONE) c->prev[c->next[t]]=c->prev[t];
}
static void insert_signature(Congruence *c,size_t t) {
  size_t slot=hash(c,t),head=c->heads[slot];
  for(size_t x=head;x!=NONE;x=c->next[x]) if(same(c,t,x)) { enqueue(c,t<x ? t : x,t<x ? x : t,NONE); break; }
  c->bucket[t]=slot; c->prev[t]=NONE; c->next[t]=head;
  if(head!=NONE) c->prev[head]=t;
  c->heads[slot]=t;
}
static size_t step(Congruence *c,CCStep s) {
  c->steps=primo_grow(c->steps,&c->step_capacity,c->step_count+1,sizeof(s));
  s.reverse=NONE; c->steps[c->step_count]=s; return c->step_count++;
}
static size_t sym(Congruence *c,size_t r) {
  CCStep s=c->steps[r]; if(s.a==s.b) return r;
  if(s.reverse!=NONE) return s.reverse;
  size_t out=step(c,(CCStep){.kind=CC_SYM,.a=s.b,.b=s.a,.first=r});
  c->steps[r].reverse=out; c->steps[out].reverse=r; return out;
}
static size_t chain(Congruence *c,const size_t *refs,size_t n) {
  if(n==1) return refs[0];
  size_t left=chain(c,refs,n/2),right=chain(c,refs+n/2,n-n/2);
  primo_require(c->steps[left].b==c->steps[right].a,"explanation chain");
  return step(c,(CCStep){.kind=CC_TRANS,.a=c->steps[left].a,.b=c->steps[right].b,.first=left,.second=right});
}
static void cache_insert(Congruence *c,size_t a,size_t b,size_t ref) {
  if(!c->cache_capacity || c->cache_count>=c->cache_capacity/2) {
    size_t capacity=c->cache_capacity ? 2*c->cache_capacity : 64;
    Cache *table=primo_alloc(capacity,sizeof(*table));
    for(size_t i=0;i<c->cache_capacity;++i) if(c->cache[i].used) {
      Cache e=c->cache[i]; size_t slot=mix(e.a^mix(e.b))&(capacity-1);
      while(table[slot].used) slot=(slot+1)&(capacity-1);
      table[slot]=e;
    }
    free(c->cache); c->cache=table; c->cache_capacity=capacity;
  }
  size_t slot=mix(a^mix(b))&(c->cache_capacity-1);
  while(c->cache[slot].used && (c->cache[slot].a!=a || c->cache[slot].b!=b)) slot=(slot+1)&(c->cache_capacity-1);
  if(!c->cache[slot].used) ++c->cache_count;
  c->cache[slot]=(Cache){a,b,ref,true};
}
static size_t explain(Congruence *c,size_t a,size_t b) {
  if(c->cache_capacity) {
    size_t slot=mix(a^mix(b))&(c->cache_capacity-1);
    while(c->cache[slot].used) {
      Cache e=c->cache[slot]; if(e.a==a && e.b==b) return e.ref;
      slot=(slot+1)&(c->cache_capacity-1);
    }
  }
  size_t ref;
  if(a==b) ref=step(c,(CCStep){.kind=CC_REFL,.a=a,.b=b});
  else {
    ++c->mark_epoch; c->search.count=0; push(&c->search,a); c->marked[a]=c->mark_epoch;
    for(size_t i=0;c->marked[b]!=c->mark_epoch;++i) {
      primo_require(i<c->search.count,"explanation needs an established equality");
      size_t x=c->search.data[i];
      for(size_t j=0;j<c->edges[x].count;++j) {
        Edge e=c->edges[x].data[j]; if(c->marked[e.to]==c->mark_epoch) continue;
        c->marked[e.to]=c->mark_epoch; c->back[e.to]=x; c->back_ref[e.to]=e.ref; push(&c->search,e.to);
      }
    }
    /* Compose in the cheaper direction, then reverse the whole chain once.
     * Reversing every edge of a long directed chain wastes kernel proofs. */
    size_t forward=0,backward=0;
    for(size_t x=b;x!=a;x=c->back[x]) {
      if(c->steps[c->back_ref[x]].b==x) ++forward; else ++backward;
    }
    bool reverse=backward>forward+1;
    c->path.count=0;
    for(size_t x=b;x!=a;x=c->back[x]) {
      size_t r=c->back_ref[x];
      if(reverse ? c->steps[r].a!=x : c->steps[r].b!=x) r=sym(c,r);
      push(&c->path,r);
    }
    if(!reverse) for(size_t i=0,j=c->path.count-1;i<j;++i,--j) {
      size_t t=c->path.data[i]; c->path.data[i]=c->path.data[j]; c->path.data[j]=t;
    }
    ref=chain(c,c->path.data,c->path.count);
    if(reverse) ref=sym(c,ref);
  }
  cache_insert(c,a,b,ref); cache_insert(c,b,a,sym(c,ref)); return ref;
}
static void explain_merge(Congruence *c,Merge m) {
  CCStep s={.kind=CC_ASSUME,.a=m.a,.b=m.b,.first=m.reason};
  if(m.reason==NONE) {
    PrimoTerm a=c->p->terms[m.a],b=c->p->terms[m.b];
    s.kind=CC_CONG; s.count=c->p->decls[a.function].arity; s.children=primo_alloc(s.count,sizeof(*s.children));
    for(size_t i=0;i<s.count;++i) s.children[i]=explain(c,a.args[i],b.args[i]);
  }
  size_t ref=step(c,s);
  size_t endpoints[]={m.a,m.b};
  for(unsigned i=0;i<2;++i) {
    Edges *edges=c->edges+endpoints[i]; edges->data=primo_grow(edges->data,&edges->capacity,edges->count+1,sizeof(Edge));
    edges->data[edges->count++]=(Edge){endpoints[1-i],ref};
  }
  cache_insert(c,m.a,m.b,ref); cache_insert(c,m.b,m.a,sym(c,ref));
}
Congruence *cc_new(const Primo *p) {
  Congruence *c=primo_alloc(1,sizeof(*c)); c->p=p;
#define ARRAY(field) c->field=primo_alloc(p->term_count,sizeof(*c->field))
  ARRAY(stamp); ARRAY(parent); ARRAY(size); ARRAY(marked); ARRAY(back); ARRAY(back_ref);
  ARRAY(bucket); ARRAY(prev); ARRAY(next); ARRAY(uses); ARRAY(edges);
#undef ARRAY
  return c;
}
CCResult cc_check(Congruence *c,const PrimoClause *clause,bool tracing) {
  CCResult result={.witness=NONE,.root=NONE};
  for(size_t i=0;i<c->step_count;++i) free(c->steps[i].children);
  c->step_count=c->queue_count=c->needed.count=c->cache_count=0;
  if(c->cache_capacity) memset(c->cache,0,c->cache_capacity*sizeof(*c->cache));
  ++c->epoch;
  for(size_t i=0;i<clause->count;++i) {
    PrimoLiteral l=clause->literals[i];
    if(l.kind==PRIMO_FALSE) { result.contradiction=true; result.witness=i; return result; }
    if(l.kind<PRIMO_EQ) continue;
    size_t ab[]={l.a,l.b};
    for(unsigned j=0;j<2;++j) if(c->stamp[ab[j]]!=c->epoch) { c->stamp[ab[j]]=c->epoch; push(&c->needed,ab[j]); }
    if(l.kind==PRIMO_EQ) enqueue(c,l.a,l.b,i);
  }
  for(size_t i=0;i<c->needed.count;++i) {
    size_t t=c->needed.data[i]; PrimoTerm d=c->p->terms[t];
    for(size_t j=0;j<c->p->decls[d.function].arity;++j) if(c->stamp[d.args[j]]!=c->epoch) {
      c->stamp[d.args[j]]=c->epoch; push(&c->needed,d.args[j]);
    }
    c->parent[t]=t; c->size[t]=1; c->uses[t].count=c->edges[t].count=0;
  }
  size_t capacity=16; while(capacity<c->needed.count*2) capacity*=2;
  if(capacity!=c->head_capacity) { free(c->heads); c->heads=primo_alloc(capacity,sizeof(*c->heads)); c->head_capacity=capacity; }
  for(size_t i=0;i<capacity;++i) c->heads[i]=NONE;
  for(size_t i=0;i<c->needed.count;++i) {
    size_t t=c->needed.data[i]; PrimoTerm d=c->p->terms[t];
    for(size_t j=0;j<c->p->decls[d.function].arity;++j) push(c->uses+d.args[j],t);
    insert_signature(c,t);
  }
  for(size_t q=0;q<c->queue_count;++q) {
    Merge m=c->queue[q]; size_t a=find(c,m.a),b=find(c,m.b); if(a==b) continue;
    if(tracing) explain_merge(c,m);
    if(c->size[a]<c->size[b]) { size_t t=a;a=b;b=t; }
    c->affected.count=0; ++c->mark_epoch;
    for(size_t i=0;i<c->uses[b].count;++i) {
      size_t t=c->uses[b].data[i]; if(c->marked[t]==c->mark_epoch) continue;
      c->marked[t]=c->mark_epoch; push(&c->affected,t); remove_signature(c,t);
    }
    c->parent[b]=a; c->size[a]+=c->size[b]; ++result.merges; result.congruences+=m.reason==NONE;
    for(size_t i=0;i<c->uses[b].count;++i) push(c->uses+a,c->uses[b].data[i]);
    c->uses[b].count=0;
    for(size_t i=0;i<c->affected.count;++i) insert_signature(c,c->affected.data[i]);
  }
  result.terms=c->needed.count;
  for(size_t i=0;i<clause->count;++i) {
    PrimoLiteral l=clause->literals[i];
    if(l.kind==PRIMO_NEQ && find(c,l.a)==find(c,l.b)) {
      result.contradiction=true; result.witness=i;
      if(tracing) result.root=explain(c,l.a,l.b);
      break;
    }
  }
  result.steps=c->steps; result.step_count=c->step_count; return result;
}
void cc_free(Congruence *c) {
  for(size_t i=0;i<c->p->term_count;++i) { free(c->uses[i].data); free(c->edges[i].data); }
  for(size_t i=0;i<c->step_count;++i) free(c->steps[i].children);
  free(c->stamp); free(c->parent); free(c->size); free(c->marked); free(c->back); free(c->back_ref);
  free(c->bucket); free(c->prev); free(c->next); free(c->heads); free(c->uses); free(c->edges);
  free(c->needed.data); free(c->affected.data); free(c->path.data); free(c->search.data);
  free(c->queue); free(c->steps); free(c->cache); free(c);
}
