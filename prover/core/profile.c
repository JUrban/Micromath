#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "prover/core/profile.h"

typedef struct { const char *name; uint64_t calls, inclusive, exclusive, ops[8]; int conditional; } Row;
typedef struct { size_t row; uint64_t started; } Frame;
#define ROWS 4096
#define DEPTH 256
static Row rows[ROWS];
static Frame stack[DEPTH];
typedef struct { uint64_t calls[ROWS], costs[ROWS]; Frame frame; uint64_t end; } Breakdown;
static Breakdown detail[DEPTH], sampled[DEPTH], root;
static uint64_t sample_step;
static size_t sample_depth;
static unsigned sample_operation;
static size_t count, depth, conditional_depth;
static uint64_t steps, conditional_steps;
static int enabled;

typedef struct { char *key; uint64_t built, loaded, reused, inclusive, own; int target; } LemmaRow;
typedef struct { size_t row; uint64_t start, children; } LemmaFrame;
static LemmaRow *lemmas;
static size_t lemma_count, lemma_capacity, lemma_depth;
static size_t *lemma_table, lemma_table_capacity;
static LemmaFrame lemma_stack[DEPTH];
static uint64_t target_symbol, named_steps;

static void require(int ok) {
  if (!ok) { fputs("Proof profile capacity/lifetime error\n",stderr); exit(EXIT_FAILURE); }
}
static size_t lemma_hash(const char *key,size_t capacity) {
  uint64_t hash=UINT64_C(14695981039346656037);
  for(const unsigned char *p=(const unsigned char *)key;*p;++p)
    hash=(hash^*p)*UINT64_C(1099511628211);
  return hash&(capacity-1);
}
static size_t lemma_row(const char *key) {
  if(!lemma_table_capacity || lemma_count>=lemma_table_capacity/2) {
    size_t n=lemma_table_capacity?lemma_table_capacity*2:128;
    require(n>lemma_table_capacity && n<=SIZE_MAX/sizeof(*lemma_table));
    size_t *more=calloc(n,sizeof(*more));require(more!=NULL);
    for(size_t i=0;i<lemma_count;++i) {
      size_t at=lemma_hash(lemmas[i].key,n);
      while(more[at])at=(at+1)&(n-1);
      more[at]=i+1;
    }
    free(lemma_table);lemma_table=more;lemma_table_capacity=n;
  }
  size_t at=lemma_hash(key,lemma_table_capacity);
  while(lemma_table[at]) {
    size_t i=lemma_table[at]-1;
    if(!strcmp(lemmas[i].key,key))return i;
    at=(at+1)&(lemma_table_capacity-1);
  }
  if(lemma_count==lemma_capacity) {
    size_t n=lemma_capacity?lemma_capacity*2:64;
    require(n>lemma_capacity && n<=SIZE_MAX/sizeof(*lemmas));
    LemmaRow *more=realloc(lemmas,n*sizeof(*lemmas));require(more!=NULL);
    lemmas=more;lemma_capacity=n;
  }
  char *copy=malloc(strlen(key)+1);require(copy!=NULL);strcpy(copy,key);
  lemma_table[at]=lemma_count+1;
  lemmas[lemma_count]=(LemmaRow){.key=copy};return lemma_count++;
}
void proof_profile_target(uint64_t symbol) { if(enabled)target_symbol=symbol; }
void proof_profile_lemma_hit(const char *key,int from_dump) {
  if(!enabled)return;
  size_t row=lemma_row(key);LemmaRow *r=lemmas+row;
  if(from_dump)++r->loaded;else ++r->reused;
}
static void lemma_begin(const char *key,uint64_t symbol,int built) {
  if(!enabled)return;
  size_t row=lemma_row(key);require(lemma_depth<DEPTH);
  lemmas[row].built+=built;lemmas[row].target|=target_symbol && symbol==target_symbol;
  lemma_stack[lemma_depth++]=(LemmaFrame){row,steps,0};
}
void proof_profile_lemma_begin(const char *key,uint64_t symbol) { lemma_begin(key,symbol,1); }
void proof_profile_lemma_prepare(const char *key) { lemma_begin(key,0,0); }
void proof_profile_lemma_end(void) {
  if(!enabled)return;
  require(lemma_depth!=0);LemmaFrame f=lemma_stack[--lemma_depth];
  uint64_t cost=steps-f.start;
  lemmas[f.row].inclusive+=cost;lemmas[f.row].own+=cost-f.children;
  if(lemma_depth)lemma_stack[lemma_depth-1].children+=cost;else named_steps+=cost;
}
/* Hex keys make the machine-readable output unambiguous even for unusual
 * metadata names. Ordinary profile labels keep their existing format. */
static void report_lemmas(FILE *out) {
  require(!lemma_depth);
  uint64_t target=0,preparation=0;
  for(size_t i=0;i<lemma_count;++i) {
    LemmaRow *r=lemmas+i;
    if(r->target)target+=r->own;else preparation+=r->own;
    fputs("LEMMA ",out);
    for(const unsigned char *p=(const unsigned char *)r->key;*p;++p)fprintf(out,"%02x",*p);
    fprintf(out," | %llu %llu %llu %llu %llu %d\n",
      (unsigned long long)r->built,(unsigned long long)r->loaded,
      (unsigned long long)r->reused,(unsigned long long)r->inclusive,
      (unsigned long long)r->own,r->target);
  }
  require(target+preparation==named_steps);
  fprintf(out,"NAMED-COST %llu %llu %llu\n",(unsigned long long)preparation,
    (unsigned long long)target,(unsigned long long)(steps-named_steps));
}
void proof_profile_begin(void) {
  require(!enabled);
  memset(rows,0,sizeof(rows)); count=1; depth=0; steps=0; enabled=1;
  conditional_depth=0; conditional_steps=0;
  sample_step=0; sample_depth=0; sample_operation=0;
  rows[0].name="outside mathematical lemmas";
}
void proof_profile_sample(uint64_t step) {
  require(enabled && !steps && !depth && step);
  sample_step=step;
  memset(&root,0,sizeof(root));
}
void proof_profile_enter(const char *name) {
  if (!enabled) return;
  size_t i=1;
  for (;i<count;++i) if (!strcmp(rows[i].name,name)) break;
  if(i>=ROWS || depth>=DEPTH) {
    fprintf(stderr,"Proof profile capacity exceeded: %zu/%u rows, %zu/%u scopes; entering %.80s\n",count,ROWS,depth,DEPTH,name);
    exit(EXIT_FAILURE);
  }
  if (i==count) {
    rows[count++].name=name;
    /* Count the union of these scopes, not their overlapping inclusive
     * totals. This includes exact kernel equalities used inside the proofs. */
    rows[i].conditional=!strncmp(name,"conditional_",12) || !strncmp(name,"logic_eq_",9) || !strncmp(name,"eq_conditional_",15) ||
      !strcmp(name,"eq_symmetry") || !strcmp(name,"eq_transitivity") ||
      !strcmp(name,"eq_pointwise_congruence");
  }
  conditional_depth+=rows[i].conditional;
  ++rows[i].calls;
  if (sample_step) memset(&detail[depth],0,sizeof(detail[depth]));
  stack[depth++]=(Frame){i,steps};
}
void proof_profile_leave(void) {
  if (!enabled) return;
  require(depth!=0);
  Frame frame=stack[--depth];
  conditional_depth-=rows[frame.row].conditional;
  rows[frame.row].inclusive+=steps-frame.started;
  if (sample_step) {
    Breakdown *parent=depth ? &detail[depth-1] : &root;
    ++parent->calls[frame.row];
    parent->costs[frame.row]+=steps-frame.started;
    if (frame.started<sample_step && sample_step<=steps) {
      sampled[depth]=detail[depth];
      sampled[depth].frame=frame; sampled[depth].end=steps;
    }
  }
}
void proof_profile_step(unsigned operation) {
  if (!enabled) return;
  require(operation<8);
  Row *row=&rows[depth ? stack[depth-1].row : 0];
  ++steps; ++row->exclusive; ++row->ops[operation];
  if (conditional_depth) ++conditional_steps;
  if (steps==sample_step) { sample_depth=depth; sample_operation=operation; }
}
static void diagnostic_name(FILE *out,const char *name) {
  unsigned k=0;
  for(;name[k] && k<80;++k){
    unsigned char c=(unsigned char)name[k];
    if(c<' ' || c>=127 || c=='\\')fprintf(out,"\\x%02x",c);
    else fputc(c,out);
  }
  if(name[k])fputs("...",out);
}
static void diagnostic_frame(FILE *out,size_t i) {
  fprintf(out,"  %zu: ",i);diagnostic_name(out,rows[stack[i].row].name);
  fprintf(out," [%llu steps so far]\n",(unsigned long long)(steps-stack[i].started));
}
void proof_profile_diagnose(FILE *out) {
  if(!enabled)return;
  if(lemma_depth){
    fputs("Active named builders (inclusive kernel calls so far):\n",out);
    for(size_t i=0;i<lemma_depth;++i){
      if(lemma_depth>12 && i==6){fprintf(out,"  ... %zu builders omitted ...\n",lemma_depth-12);i=lemma_depth-6;}
      LemmaFrame *f=&lemma_stack[i];fprintf(out,"  %zu: ",i);diagnostic_name(out,lemmas[f->row].key);
      fprintf(out," [%llu calls]\n",(unsigned long long)(steps-f->start));
    }
  }
  if(!depth)return;
  fputs("Active proof scopes (inclusive kernel calls so far):\n",out);
  for(size_t i=0;i<depth;++i){
    if(depth>16 && i==8){fprintf(out,"  ... %zu scopes omitted ...\n",depth-16);i=depth-8;}
    diagnostic_frame(out,i);
  }
}
static void report_breakdown(FILE *out, size_t level, const char *name, const Breakdown *b) {
  uint64_t children=0;
  for (size_t i=1;i<count;++i) children+=b->costs[i];
  fprintf(out,"SAMPLE %zu %s | %llu %llu %llu %llu\n",level,name,
    (unsigned long long)(b->frame.started+1),(unsigned long long)b->end,
    (unsigned long long)(b->end-b->frame.started),
    (unsigned long long)(b->end-b->frame.started-children));
  for (size_t i=1;i<count;++i) if (b->calls[i])
    fprintf(out,"CHILD %zu %s | %llu %llu%s\n",level,rows[i].name,
      (unsigned long long)b->calls[i],(unsigned long long)b->costs[i],
      level<sample_depth && sampled[level].frame.row==i ? " selected" : "");
}
void proof_profile_report(FILE *out) {
  if (!enabled) return;
  require(!depth && !conditional_depth);
  report_lemmas(out);
  rows[0].inclusive=rows[0].exclusive;
  fputs("PROFILE lemma calls inclusive exclusive define proj1 proj2 refl sub1 sub2\n",out);
  for (size_t i=0;i<count;++i) {
    Row *r=&rows[i];
    fprintf(out,"PROFILE %s | %llu %llu %llu",r->name,
      (unsigned long long)r->calls,(unsigned long long)r->inclusive,(unsigned long long)r->exclusive);
    for (unsigned op=2;op<8;++op) fprintf(out," %llu",(unsigned long long)r->ops[op]);
    fputc('\n',out);
  }
  fprintf(out,"Conditional equality: %llu kernel calls within guarded equality scopes\n",
    (unsigned long long)conditional_steps);
  if (sample_step) {
    if (sample_step>steps) fprintf(out,"Sample step %llu is beyond %llu executed instructions\n",
      (unsigned long long)sample_step,(unsigned long long)steps);
    else {
      static const char *ops[]={"end","opaque","define","proj1","proj2","refl","sub1","sub2"};
      fprintf(out,"Sample step %llu: %s (executed generation, before export)\n",
        (unsigned long long)sample_step,ops[sample_operation]);
      root.end=steps;
      report_breakdown(out,0,"complete generation",&root);
      for (size_t i=0;i<sample_depth;++i)
        report_breakdown(out,i+1,rows[sampled[i].frame.row].name,&sampled[i]);
    }
  }
  for(size_t i=0;i<lemma_count;++i)free(lemmas[i].key);
  free(lemmas);free(lemma_table);lemmas=NULL;lemma_table=NULL;
  lemma_count=lemma_capacity=lemma_table_capacity=lemma_depth=0;
  named_steps=target_symbol=0;
  enabled=0;
}
