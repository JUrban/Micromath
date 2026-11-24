#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/cantor-bernstein/functions.h"
#include "prover/logic/fol.h"
#include "prover/cantor-bernstein/construction.h"
#include "prover/core/cache.h"
#include "prover/sets/context.h"
#include "prover/core/constants.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"

static unsigned checks;
static void same(Theorem t, ThmBody body) {
  theory_require(!memcmp(get_thm(t),&body,sizeof(body)),"mathematical schema statement");
  ++checks;
}
static Symbol tuple(const Symbol *v, unsigned n) {
  Symbol result=v[n-1];
  while (--n) result=term(boolean.Pair,v[n-1],result);
  return result;
}
#define TUPLE(n) static Theorem tuple##n(const Symbol *v) { return proof_refl(tuple(v,n)); }
TUPLE(1) TUPLE(2) TUPLE(3) TUPLE(4) TUPLE(5) TUPLE(6) TUPLE(7) TUPLE(8) TUPLE(9) TUPLE(10)

static Theorem transport(const Symbol *v, unsigned depth, bool invalid) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=context.Id, inverse=context.Id;
  for (unsigned i=0;i<depth;++i) {
    env=term(boolean.Pair,v[5-i],env);
    inverse=i ? ctx_comp(context.Tail,inverse) : context.Tail;
  }
  Theorem law=invalid ? proof_refl(context.Id) : ctx_normalize(inverse,env);
  Theorem result=cb_transform_compose(v[0],v[1],v[2],v[3],v[4],env,inverse,law);
  return theory_scratch_return(mark,result);
}
static Theorem quant_transport(const Symbol *v, unsigned depth, bool all, bool invalid, bool alternate) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=context.Id, inverse=context.Id;
  for (unsigned i=0;i<depth;++i) {
    env=term(boolean.Pair,v[5-i],env);
    inverse=i ? ctx_comp(context.Tail,inverse) : context.Tail;
  }
  if (alternate) inverse=ctx_comp(context.Id,inverse);
  Theorem law=invalid ? proof_refl(context.Id) : ctx_normalize(inverse,env);
  Theorem result=all ? quant_all_compose(v[0],env,inverse,law)
                     : quant_exists_compose(v[0],env,inverse,law);
  return theory_scratch_return(mark,result);
}
static Theorem set_transport(const Symbol *v, unsigned depth, bool image, bool invalid, bool alternate) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=context.Id, inverse=context.Id;
  for (unsigned i=0;i<depth;++i) {
    env=term(boolean.Pair,v[5-i],env);
    inverse=i ? ctx_comp(context.Tail,inverse) : context.Tail;
  }
  if (alternate) inverse=ctx_comp(context.Id,inverse);
  Theorem law=invalid ? proof_refl(context.Id) : ctx_normalize(inverse,env);
  Theorem result=image ? set_image_compose(v[0],v[1],env,inverse,law)
                       : set_select_compose(v[0],v[1],env,inverse,law);
  return theory_scratch_return(mark,result);
}

typedef struct { Symbol a,b; unsigned calls; } UnionSwap;
static Theorem union_swap_at(Symbol w, void *data) {
  UnionSwap *u=data; ++u->calls;
  ScratchMark mark=theory_scratch_mark();
  Theorem result=proof_trans(set_union2_membership(w,u->a,u->b),
    bool_or_commutative(set_in(w,u->a),set_in(w,u->b)));
  return theory_scratch_return(mark,proof_trans(result,proof_symm(set_union2_membership(w,u->b,u->a))));
}
static Theorem union_swap(const Symbol *v) {
  UnionSwap data={v[0],v[1],0};
  Theorem result=set_equal_membership(set_union2(v[0],v[1]),set_union2(v[1],v[0]),union_swap_at,&data);
  theory_require(data.calls==1,"extensionality uses one checked membership equivalence");
  return result;
}

/* Evaluation leaves contain arbitrary objects, never roundedness assumptions
 * about the parameters. Exercise both the ordinary and recipe paths. */
static Theorem rounded_evaluation(const Symbol *v, unsigned kind) {
  Symbol body, result, witness=v[2];
  if (kind<6) {
    Symbol ops[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,prover_iff(),prover_xor()};
    Symbol f=ops[kind], a=set_in(context.Bvar0,ctx_lift(v[0]));
    Symbol b=kind ? eq_value(context.Bvar0,ctx_lift(v[1])) : a;
    body=term(f,a,b);
    a=set_in(witness,v[0]); b=kind ? eq_value(witness,v[1]) : a;
    result=term(f,a,b);
  } else if (kind<8) {
    body=result=kind==6 ? boolean.True : boolean.False;
  } else if (kind==8) {
    result=set_in(v[0],v[1]); body=ctx_lift(result);
  } else {
    body=quant_rebase(set_in(context.Bvar0,ctx_lift(context.Bvar0)),ctx_extend(v[3]));
    result=set_in(witness,v[3]);
  }
  Theorem proof=fol_evaluate(witness,body);
  same(proof,(ThmBody){ite_round(ctx_let(witness,body)),result,X,Y});
  return proof;
}

static Theorem sample(unsigned kind, const Symbol *v) {
  switch (kind) {
    case 0: return cb_glued_edge(v[0],v[1],v[2],v[3],v[4],v[5]);
    case 1: return fun_inverse_injection(v[2],v[0]);
    case 2: return fun_injective_criteria(v[2]);
    case 3: return cb_injection_edge(v[0],v[1],v[2],v[5]);
    case 4: return cb_relation_image_monotone(v[2],v[4],v[0]);
    case 8: return quant_exists_singleton(v[0],v[1]);
    case 9: return set_union2_membership(v[0],v[1],v[2]);
    case 10: return set_select_membership(v[0],v[1],v[2]);
    case 11: case 12: case 13: return quant_transport(v,kind-10,false,false,false);
    case 14: case 15: case 16: return quant_transport(v,kind-13,true,false,false);
    case 17: return quant_transport(v,0,false,false,false);
    case 18: return quant_transport(v,1,false,false,true);
    case 19: return quant_transport(v,4,false,false,false);
    case 20: return quant_transport(v,4,true,false,false);
    case 21: case 22: case 23: return set_transport(v,kind-20,true,false,false);
    case 24: case 25: case 26: return set_transport(v,kind-23,false,false,false);
    case 27: return set_transport(v,1,true,false,true);
    case 28: return set_transport(v,2,false,false,true);
    case 29: return quant_all_and(v[0],v[1]);
    case 30: return union_swap(v);
    case 31: return fun_inverse_edge(v[0],v[1],v[2]);
    case 43: return set_difference_antitone(v[0],v[1],v[2]);
    case 44: return cb_transform_monotone(v[0],v[1],v[2],v[3],v[4],v[5]);
    case 45: return ctx_stack_projection(v[0],v[1],false);
    case 46: return ctx_stack_projection(v[0],v[1],true);
    case 48: {
      Symbol e=v[3], d=v[4], g=v[2];
      Symbol k1=eq_value(unary(boolean.P0,e),unary(boolean.P0,d));
      Symbol k2=eq_value(unary(boolean.P1,e),unary(boolean.P1,d));
      Symbol members=term(boolean.And,set_in(e,g),set_in(d,g));
      Symbol claims=term(boolean.And,term(boolean.Impl,k1,k2),term(boolean.Impl,k2,k1));
      Theorem result=cb_injection_both_unique(v[0],v[1],g,e,d);
      same(result,(ThmBody){boolean.True,boolean.Impl,cb_injection(v[0],v[1],g),term(boolean.Impl,members,claims)});
      return result;
    }
    case 49: {
      Theorem result=set_subset_eliminate(v[0],v[1],v[2]);
      same(result,(ThmBody){boolean.True,boolean.Impl,set_subset(v[1],v[2]),
        term(boolean.Impl,set_in(v[0],v[1]),set_in(v[0],v[2]))});
      return result;
    }
    case 50: {
      Symbol w=set_subset_witness(v[0],v[1]);
      Theorem result=set_subset_counterexample(v[0],v[1]);
      same(result,(ThmBody){set_subset(v[0],v[1]),
        term(boolean.Impl,set_in(w,v[0]),set_in(w,v[1])),X,Y});
      return result;
    }
    case 47: return ctx_stack_lift(v[0],v[1],v[2]);
    case 42: return cb_mixed_collision(v[0],v[1],v[2],v[3],v[4],v[5],term(boolean.Pair,v[0],v[1]));
    case 32: case 33: case 34: case 35: case 36: case 37:
    case 38: case 39: case 40: case 41: return rounded_evaluation(v,kind-32);
    default: return transport(v,kind-4,false);
  }
}

int main(int argc, char **argv) {
  theory_require(init(),"kernel initialization");
  axioms_init();
  Symbol values[2][6];
  for (unsigned i=0;i<6;++i) values[0][i]=theory_opaque("parameter");
  Symbol corners[]={X,Y,values[0][0],values[0][1],boolean.True,boolean.Pair};
  memcpy(values[1],corners,sizeof(corners));
  if (argc>1) {
    theory_require(argc==2,"negative test option");
    proof_recipes_begin_standard(64,true);
    if (!strcmp(argv[1],"bad-inverse")) {
      transport(values[0],2,false); /* populate the shared schema first */
      transport(values[0],2,true);  /* must still reject the supplied bad law */
    } else if (!strncmp(argv[1],"bad-set-",8)) {
      bool image=!strcmp(argv[1],"bad-set-image-one") || !strcmp(argv[1],"bad-set-image-two");
      unsigned depth=(!strcmp(argv[1],"bad-set-image-two") || !strcmp(argv[1],"bad-set-select-two")) ? 2 : 1;
      theory_require(image || !strcmp(argv[1],"bad-set-select-one") || !strcmp(argv[1],"bad-set-select-two"),"negative set option");
      set_transport(values[0],depth,image,false,false);
      set_transport(values[0],depth,image,true,false);
    } else {
      bool all=!strcmp(argv[1],"bad-quant-all");
      unsigned depth=!strcmp(argv[1],"bad-quant-three") ? 3 : !strcmp(argv[1],"bad-quant-two") ? 2 : 1;
      theory_require(all || !strcmp(argv[1],"bad-quant-one") || depth>=2,"negative quantifier option");
      quant_transport(values[0],depth,all,false,false);
      quant_transport(values[0],depth,all,true,false);
    }
    return 0;
  }
  FILE *snapshot=tmpfile(), *trace=tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot),"math recipe snapshot");
  theory_require(record_proof_begin_raw(trace),"math recipe trace");
  proof_cache_begin(1024); proof_constants_begin(32);
  ScratchMark outer=theory_scratch_mark();
  enum { kinds=51 };
  ThmBody expected[2][kinds];
  proof_recipes_begin_standard(64,false);
  /* Closed-definition recognition must not invent constancy for variables,
   * operations or terms containing them. Its retained proof is reusable. */
  theory_require(!proof_constant_definition(X) && !proof_constant_definition(Y) &&
                 !proof_constant_definition(boolean.Pair) &&
                 !proof_constant_definition(term(boolean.Pair,boolean.True,X)),
                 "open definitions are not constant");
  Symbol closed=term(boolean.Pair,boolean.True,boolean.False);
  Theorem constant=proof_constant_definition(closed);
  ThmBody first=*get_thm(constant),second=*get_thm(constant+1);
  same(constant,(ThmBody){closed,closed,X,X});
  same(constant+1,(ThmBody){closed,closed,Y,Y});
  theory_require(first.out==second.out,"closed definition constancy pair");
  uint64_t constant_calls=record_proof_input_steps();
  theory_require(proof_constant_definition(closed)==constant &&
                 record_proof_input_steps()==constant_calls,
                 "closed definition constancy reused without kernel calls");
  uint64_t start=record_proof_input_steps();
  for (unsigned i=0;i<2;++i) for (unsigned kind=0;kind<kinds;++kind) {
    ScratchMark mark=theory_scratch_mark();
    expected[i][kind]=*get_thm(sample(kind,values[i]));
    theory_scratch_reset(mark);
  }
  uint64_t direct=record_proof_input_steps()-start;
  proof_recipes_end();
  theory_require(theory_scratch_mark()==outer,"reference scope releases scratch");

  /* This combined suite currently prepares 107 recipes, including nested
   * helpers. Keep it on the sharing path; table exhaustion is tested below
   * with capacity one, independently of the no-new-reservations assertion. */
  enum { suite_recipe_capacity=128 };
  proof_recipes_begin_standard(suite_recipe_capacity,true);
  start=record_proof_input_steps();
  for (unsigned i=0;i<2;++i) for (unsigned kind=0;kind<kinds;++kind) {
    ScratchMark mark=theory_scratch_mark();
    same(sample(kind,values[i]),expected[i][kind]);
    theory_scratch_reset(mark);
  }
  uint64_t shared=record_proof_input_steps()-start;
  theory_require(proof_recipes_stats().builds<suite_recipe_capacity,
                 "mathematical recipe suite fits the sharing table");
  theory_require(shared<direct,"mathematical schemas reduce derivation work");
  size_t reserved=theory_reserved_count();
  uint64_t builds=proof_recipes_stats().builds;
  for (unsigned kind=0;kind<kinds;++kind) {
    ScratchMark mark=theory_scratch_mark();
    same(sample(kind,values[0]),expected[0][kind]);
    theory_scratch_reset(mark);
  }
  theory_require(builds==proof_recipes_stats().builds && reserved==theory_reserved_count(),
                 "repeated mathematics retains no new intermediate theorems");

  /* Fresh tables ensure that set transport, inverse-edge characterization,
   * and rounded evaluation instantiate their recipes instead of falling back. */
  proof_recipes_end();
  for (unsigned kind=21;kind<kinds;++kind) {
    if (kind==23 || (kind>25 && kind<31)) continue; /* general three-binding path was checked above */
    proof_recipes_begin_standard(64,true);
    for (unsigned i=0;i<2;++i) {
      ScratchMark mark=theory_scratch_mark();
      same(sample(kind,values[i]),expected[i][kind]);
      theory_scratch_reset(mark);
    }
    theory_require(proof_recipes_stats().builds<64,"isolated mathematical recipes fit the table");
    proof_recipes_end();
  }
  /* Keep packing independent of the mathematical schemas above: arities
   * nine and ten must exercise packing, not table-exhaustion fallback. */
  proof_recipes_begin_standard(64,true);

  Theorem (*derive[])(const Symbol *)={tuple1,tuple2,tuple3,tuple4,tuple5,tuple6,tuple7,tuple8,tuple9,tuple10};
  Symbol actual[]={X,Y,values[0][0],boolean.False,context.Id,boolean.Pair,
                   context.Bvar0,boolean.True,values[0][1],boolean.P0};
  for (unsigned n=1;n<=10;++n) for (unsigned rotation=0;rotation<2;++rotation) {
    Symbol arguments[10];
    for (unsigned i=0;i<n;++i) arguments[i]=actual[(i+rotation*3)%10];
    ScratchMark mark=theory_scratch_mark();
    ProofRecipe r={.name="tuple packing",.arity=n,.equation=true,.derive_many=derive[n-1]};
    Symbol expected=tuple(arguments,n);
    same(proof_recipe_apply_many(&r,arguments),(ThmBody){expected,expected,X,Y});
    theory_scratch_reset(mark);
  }
  proof_recipes_end();
  theory_require(theory_scratch_mark()==outer,"shared math scope releases scratch");
  /* Full tables retain the direct derivation as a valid fallback. */
  proof_recipes_begin_standard(1,true);
  ScratchMark mark=theory_scratch_mark();
  ProofRecipe r={.name="tuple packing",.arity=10,.equation=true,.derive_many=tuple10};
  Symbol t=tuple(actual,10);
  same(proof_recipe_apply_many(&r,actual),(ThmBody){t,t,X,Y});
  same(sample(3,values[0]),expected[0][3]);
  same(sample(9,values[0]),expected[0][9]);
  same(sample(10,values[0]),expected[0][10]);
  same(sample(11,values[0]),expected[0][11]);
  same(sample(12,values[0]),expected[0][12]);
  same(sample(13,values[0]),expected[0][13]);
  for (unsigned kind=21;kind<kinds;++kind) same(sample(kind,values[0]),expected[0][kind]);
  theory_require(proof_recipes_stats().builds==1,"mathematical recipe full-table fallback");
  theory_scratch_reset(mark);
  proof_recipes_end();
  uint64_t transport_cost[2];
  ThmBody transport_expected[6];
  for (unsigned enabled=0;enabled<2;++enabled) {
    proof_recipes_begin_standard(64,enabled!=0);
    /* Warm the existing one-binding transport and its Boolean dependencies. */
    mark=theory_scratch_mark();
    quant_transport(values[0],1,false,false,false);
    theory_scratch_reset(mark);
    start=record_proof_input_steps();
    for (unsigned i=0;i<6;++i) {
      Symbol v[6]; memcpy(v,values[i%2],sizeof(v));
      v[0]=unary(boolean.Not,v[0]); v[5]=term(boolean.Pair,v[5],v[i]);
      mark=theory_scratch_mark();
      Theorem law=quant_transport(v,3,false,false,false);
      if (!enabled) transport_expected[i]=*get_thm(law);
      else same(law,transport_expected[i]);
      theory_scratch_reset(mark);
    }
    transport_cost[enabled]=record_proof_input_steps()-start;
    proof_recipes_end();
  }
  theory_require(transport_cost[1]<transport_cost[0],"three-binding sharing reduces repeated transport");
  printf("Six three-binding transports: %llu -> %llu generation calls (including schema build).\n",
    (unsigned long long)transport_cost[0],(unsigned long long)transport_cost[1]);
  proof_constants_end(); proof_cache_end();
  theory_require(theory_scratch_mark()==0,"all math scratch released");
  ThmBody final=*get_thm(proof_refl(X));
  theory_require(record_proof_end(),"complete math trace");
  rewind(snapshot); rewind(trace);
  ThmBody last;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&last) &&
    !memcmp(&last,&final,sizeof(last)),"mathematical schemas independently replay");
  fclose(snapshot); fclose(trace);
  printf("Passed %u mathematical-schema, packing, scope and replay checks; sample calls %llu -> %llu.\n",
    checks,(unsigned long long)direct,(unsigned long long)shared);
  return 0;
}
