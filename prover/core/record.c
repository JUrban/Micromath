#include <stdlib.h>
#include <errno.h>
#include "prover/core/record.h"
#include "prover/core/export.h"
#include "prover/core/profile.h"
#include "prover/core/theory.h"
#include "prover/core/checkpoint-io.h"
#ifdef __linux__
#include <execinfo.h>
#endif

static void failed_rule_stack(void) {
#ifdef __linux__
  void *frames[20];
  int count = backtrace(frames,20);
  backtrace_symbols_fd(frames,count,2);
#endif
}

static FILE *output;
static uint64_t steps, input_steps;
static bool raw;
static bool windowed;

static void emit(unsigned op, const uint64_t *args, size_t n, const size_t *sources) {
  if (!output) return;
  ++input_steps;
  proof_profile_step(op);
  theory_budget_step();
  if (!raw) { proof_export_record(op,args,sources); return; }
  if(windowed) {
    if(!proof_window_record(op,args,n)){fputs("Could not export proof window\n",stderr);exit(EXIT_FAILURE);}
    return;
  }
  if (!proof_stream_write(output, op, args, n)) {
    fputs("Could not export proof\n", stderr);
    exit(EXIT_FAILURE);
  }
  ++steps;
}

static bool begin(FILE *out, bool unoptimized) {
  if (output || !out || !proof_stream_header(out, true)) return false;
  output = out; steps = input_steps = 0; raw = unoptimized;
  windowed=false;
  const char *limit=unoptimized?getenv("MICROMATH_PROOF_WINDOW_STEPS"):NULL;
  if(limit) {
    char *end;errno=0;unsigned long long n=strtoull(limit,&end,10);
    if(errno || !*limit || *end || *limit=='-' || !n || n>SIZE_MAX || !proof_window_begin(out,(size_t)n)) {
      output=NULL;return false;
    }
    windowed=true;
  }
  theory_recording(true);
  if (!raw) proof_export_begin();
  theory_import_replay();
  return true;
}
bool record_proof_begin(FILE *out) { return begin(out,false); }
bool record_proof_begin_raw(FILE *out) { return begin(out,true); }
void record_proof_preserve_symbol(Symbol s) { if (output && !raw) proof_export_preserve(s); }
bool record_proof_end(void) {
  if (!output) return false;
  bool ok = raw ? (!windowed || proof_window_end()) : proof_export_write(output);
  if(windowed)steps=proof_window_steps();
  if (!raw) { steps=proof_export_steps(); proof_export_free(); }
  ok = ok && proof_stream_write(output, PROOF_END, NULL, 0) && fflush(output) == 0;
  output = NULL;
  theory_recording(false);
  return ok;
}
uint64_t record_proof_steps(void) { return windowed?proof_window_steps():steps; }
uint64_t record_proof_input_steps(void) { return input_steps; }

bool record_proof_checkpoint_write(FILE *state) {
  if(!output||!raw||!windowed)return false;
  return checkpoint_header(state,"record-1",true)&&CP_VALUE(state,input_steps,true)&&
    proof_window_checkpoint_write(state)&&fflush(output)==0;
}
bool record_proof_checkpoint_read(FILE *state,FILE *out) {
  if(output||!out)return false;
  if(!checkpoint_header(state,"record-1",false)||!CP_VALUE(state,input_steps,false)||
     !proof_window_checkpoint_read(state,out))return false;
  output=out;raw=windowed=true;steps=0;theory_recording(true);return true;
}

Symbol __real_new_node_opaque(void);
Symbol __wrap_new_node_opaque(void) {
  Symbol s = __real_new_node_opaque();
  if (s) emit(PROOF_OPAQUE, &s, 1, NULL);
  return s;
}
Symbol __real_new_node_def(Symbol, Symbol, Symbol, Theorem);
Symbol __wrap_new_node_def(Symbol f, Symbol x, Symbol y, Theorem t) {
  Symbol s = __real_new_node_def(f,x,y,t);
  if (s) { uint64_t a[] = {s,f,x,y,t}; emit(PROOF_DEFINE, a, 5, NULL); }
  return s;
}

#define WRAP_PROJECTION(name, opcode) \
bool __real_##name(Symbol, Symbol, Theorem); \
bool __wrap_##name(Symbol x, Symbol y, Theorem t) { \
  bool ok = __real_##name(x,y,t); \
  if (ok) { uint64_t a[] = {x,y,t}; emit(opcode,a,3,NULL); } \
  return ok; \
}
WRAP_PROJECTION(rule_proj1, PROOF_PROJ1)
WRAP_PROJECTION(rule_proj2, PROOF_PROJ2)

bool __real_rule_refl(Symbol, Theorem);
bool __wrap_rule_refl(Symbol s, Theorem t) {
  bool ok = __real_rule_refl(s,t);
  if (ok) { uint64_t a[] = {s,t}; emit(PROOF_REFL,a,2,NULL); }
  return ok;
}

#define WRAP_SUBSTITUTION(name, opcode) \
bool __real_##name(Theorem, Theorem, Theorem, Theorem, Theorem); \
bool __wrap_##name(Theorem m, Theorem u, Theorem v, Theorem x, Theorem t) { \
  size_t sources[4]; \
  if (output && !raw) { \
    sources[0]=proof_export_source(m); sources[1]=proof_export_source(u); \
    sources[2]=proof_export_source(v); sources[3]=proof_export_source(x); \
  } \
  bool ok = __real_##name(m,u,v,x,t); \
  if (ok) { uint64_t a[] = {m,u,v,x,t}; emit(opcode,a,5,sources); } \
  else if (getenv("MICROMATH_FAILED_RULE_INPUTS")) { \
    theory_diagnose_theorem(#name " main",m); \
    theory_diagnose_theorem(#name " first",u); \
    theory_diagnose_theorem(#name " second",v); \
    theory_diagnose_theorem(#name " result",x); \
    failed_rule_stack(); \
  } \
  return ok; \
}
WRAP_SUBSTITUTION(rule_substitute1, PROOF_SUB1)
WRAP_SUBSTITUTION(rule_substitute2, PROOF_SUB2)

/* Kernel-internal writes implement the checked rules and are not wrapped;
 * external admission attempts during recording are forbidden. */
bool __real__set_thm(Symbol, Symbol, Symbol, Symbol, Theorem);
bool __wrap__set_thm(Symbol out, Symbol f, Symbol x, Symbol y, Theorem t) {
  if (output) { fputs("Axiom admission during proof export\n", stderr); exit(EXIT_FAILURE); }
  return __real__set_thm(out,f,x,y,t);
}
