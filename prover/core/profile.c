#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "prover/core/profile.h"

typedef struct { const char *name; uint64_t calls, inclusive, exclusive, ops[8]; int conditional; } Row;
typedef struct { size_t row; uint64_t started; } Frame;
#define ROWS 1024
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

static void require(int ok) {
  if (!ok) { fputs("Proof profile capacity/lifetime error\n",stderr); exit(EXIT_FAILURE); }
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
  require(i<ROWS && depth<DEPTH);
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
  enabled=0;
}
