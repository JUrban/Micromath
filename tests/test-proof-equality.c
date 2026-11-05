#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/logic/guarded.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"

static unsigned checks;
static void same(Theorem t, ThmBody body) {
  theory_require(!memcmp(get_thm(t), &body, sizeof(body)), "equality result");
  ++checks;
}

/* The previous, longer derivation is an independent reference for the
 * normalized endpoints, including projections and unary/constant heads. */
static Theorem old_congruence(Symbol f, Theorem first, Theorem second) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody a=*get_thm(first), b=*get_thm(second);
  Theorem left=proof_app(f,a.out,b.out), right=proof_app(f,a.f,b.f);
  Theorem identity=proof_refl(get_thm(right)->out);
  Theorem t=theory_scratch_reserve(4);
  theory_require(rule_substitute1(right,first,second,identity,t),"reference congruence");
  unique_out(left,t,t+1,t+2);
  return theory_scratch_return(mark,t+1);
}

static Theorem old_rewrite(Theorem application, Theorem first, Theorem second) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(application), a=*get_thm(first), b=*get_thm(second);
  Theorem result=proof_trans(proof_equation(application),old_congruence(h.f,first,second));
  return theory_scratch_return(mark,proof_as_application(result,h.f,a.f,b.f));
}

static Theorem old_apply(Theorem implication, Theorem argument) {
  ScratchMark mark=theory_scratch_mark();
  Symbol guard=get_thm(implication)->x;
  Theorem together=bool_implications_conjoin(logic_assume(guard),argument);
  return theory_scratch_return(mark,bool_implication_transitive(together,logic_uncurry(implication)));
}

static void guarded_applications(Symbol a, Symbol b) {
  Symbol values[]={a,b,X,Y,boolean.True,boolean.False};
  uint64_t direct=0, reference=0;
  for (unsigned i=0;i<6;++i) {
    ScratchMark mark=theory_scratch_mark();
    Symbol p=values[i], q=values[(i+1)%6], arrow=term(boolean.Impl,p,q);
    Symbol guard=term(boolean.And,arrow,p);
    Theorem implication=logic_extract(guard,arrow), argument=logic_extract(guard,p);
    ThmBody expected={boolean.True,boolean.Impl,guard,q};
    uint64_t start=record_proof_input_steps();
    same(logic_apply(implication,argument),expected);
    direct+=record_proof_input_steps()-start;
    start=record_proof_input_steps();
    same(old_apply(implication,argument),expected);
    reference+=record_proof_input_steps()-start;
    theory_scratch_reset(mark);
  }
  theory_require(direct<reference,"guarded application uses fewer steps through exact equality");
}

static Theorem reference_implication(Theorem implication, Theorem premise) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(implication);
  Theorem result=proof_equation(implication);
  result=proof_trans(result,proof_congruence(boolean.Impl,proof_symm(premise),proof_refl(h.y)));
  return theory_scratch_return(mark,proof_trans(result,bool_implies_true(h.y)));
}
static void implication_applications(Symbol a, Symbol b) {
  Symbol values[]={a,b,X,Y,boolean.True,boolean.False};
  for (unsigned shared=0;shared<2;++shared) {
    if (shared) proof_recipes_begin_standard(32,true);
    for (unsigned i=0;i<6;++i) {
      ScratchMark mark=theory_scratch_mark();
      Symbol p=term(boolean.Impl,values[i],values[i]);
      Symbol q=term(boolean.Impl,values[(i+1)%6],values[(i+1)%6]);
      Theorem premise=proof_symm(bool_implies_refl(values[i]));
      Theorem truth=proof_symm(bool_implies_refl(values[(i+1)%6]));
      Theorem implication=logic_from_truth(p,truth);
      same(bool_apply_implication(implication,premise),(ThmBody){boolean.True,q,X,Y});
      same(reference_implication(implication,premise),(ThmBody){boolean.True,q,X,Y});
      theory_scratch_reset(mark);
    }
    if (shared) {
      theory_require(proof_recipes_stats().builds<32,"native implication recipe was instantiated");
      proof_recipes_end();
    }
  }
}

int main(int argc, char **argv) {
  theory_require(init(),"initialize equality test");
  axioms_init();
  Symbol a=theory_opaque("a"), b=theory_opaque("b"), f=theory_opaque("f");
  if (argc>1) {
    Theorem guarded=logic_assume(a);
    if (!strcmp(argv[1],"bad-guard"))
      proof_rewrite_arguments(guarded,proof_refl(a),guarded);
    else if (!strcmp(argv[1],"bad-argument"))
      proof_rewrite_arguments(guarded,proof_refl(b),proof_refl(a));
    else if (!strcmp(argv[1],"bad-reverse"))
      logic_rewrite_reverse(guarded,proof_refl(b));
    else theory_require(false,"unknown negative equality test");
    return 0; /* make check requires rejection */
  }
  theory_scratch_reset(0);
  FILE *snapshot=tmpfile(), *trace=tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot),"equality snapshot");
  theory_require(record_proof_begin_raw(trace),"equality recording");
  Symbol heads[]={X,Y,f,boolean.Pair,boolean.True,boolean.False,boolean.Not,
    boolean.P0,boolean.P1,context.Comp,conditional.Ite,equality_axioms.Eq,sets.In,quantifiers.Exists};
  for (unsigned cached=0;cached<2;++cached) {
    if (cached) proof_cache_begin(1);
    ScratchMark frame=theory_scratch_mark();
    Theorem equalities[]={proof_refl(X),proof_refl(Y),proof_refl(a),proof_refl(boolean.True),
      bool_and_idempotent(a),bool_or_commutative(a,b),
      proof_equation_symm(proof_instantiate(boolean.involution,a,Y))};
    size_t n=sizeof(equalities)/sizeof(*equalities);
    for (size_t i=0;i<sizeof(heads)/sizeof(*heads);++i)
      for (size_t j=0;j<n;++j) for (size_t k=0;k<n;++k) {
        ScratchMark mark=theory_scratch_mark();
        Theorem x=equalities[j], y=equalities[k];
        ThmBody xb=*get_thm(x), yb=*get_thm(y);
        same(proof_congruence(heads[i],x,y),*get_thm(old_congruence(heads[i],x,y)));
        Theorem app=proof_app(heads[i],xb.out,yb.out);
        same(proof_rewrite_arguments(app,x,y),*get_thm(old_rewrite(app,x,y)));
        same(proof_equation_symm(app),*get_thm(proof_symm(proof_equation(app))));
        same(x,xb); same(y,yb);
        theory_scratch_reset(mark);
      }

    Theorem x=equalities[4], y=equalities[5];
    ThmBody xb=*get_thm(x), yb=*get_thm(y);
    Symbol lhs=term(f,xb.out,yb.out), rhs=term(f,xb.f,yb.f);
    size_t reserved=theory_reserved_count();
    uint64_t start=record_proof_input_steps();
    Theorem retained=proof_congruence(f,x,y);
    same(retained,(ThmBody){lhs,rhs,X,Y});
    theory_require(record_proof_input_steps()-start==1,"congruence needs one substitution");
    start=record_proof_input_steps();
    same(old_congruence(f,x,y),(ThmBody){lhs,rhs,X,Y});
    theory_require(record_proof_input_steps()-start>1,"reference congruence costs more");
    for (unsigned i=0;i<20;++i) {
      ScratchMark mark=theory_scratch_mark();
      proof_congruence(f,y,x);
      theory_scratch_reset(mark);
      same(retained,(ThmBody){lhs,rhs,X,Y});
    }
    theory_require(theory_reserved_count()==reserved,"no retained equality intermediates");

    Theorem law=proof_instantiate(boolean.involution,a,Y);
    ThmBody reversed=*get_thm(proof_symm(proof_equation(law)));
    start=record_proof_input_steps();
    same(proof_symm(proof_equation(law)),reversed);
    uint64_t old=record_proof_input_steps()-start;
    start=record_proof_input_steps();
    same(proof_equation_symm(law),reversed);
    theory_require(record_proof_input_steps()-start<old,"reverse conversion skips intermediate equality");

    /* A guard remains explicit even when an unconditional equality rewrites
     * its conclusion or its antecedent. No True=a fact is introduced. */
    Theorem guarded=logic_assume(xb.out);
    same(logic_rewrite(guarded,x),(ThmBody){boolean.True,boolean.Impl,xb.out,xb.f});
    same(logic_change_guard(guarded,x),(ThmBody){boolean.True,boolean.Impl,xb.f,xb.out});
    for (size_t i=0;i<n;++i) {
      ScratchMark local=theory_scratch_mark();
      Theorem equality=equalities[i]; ThmBody h=*get_thm(equality);
      Theorem premise=logic_assume(h.f);
      ThmBody expected={boolean.True,boolean.Impl,h.f,h.out};
      uint64_t before=record_proof_input_steps();
      same(logic_rewrite(premise,proof_symm(equality)),expected);
      uint64_t old=record_proof_input_steps()-before;
      before=record_proof_input_steps();
      Theorem kept=logic_rewrite_reverse(premise,equality);
      same(kept,expected);
      theory_require(record_proof_input_steps()-before<=old,"reverse rewrite avoids orientation conversions");
      if (h.out!=h.f) theory_require(record_proof_input_steps()-before<old,"nontrivial reverse rewrite saves calls");
      proof_refl(b); same(kept,expected); same(equality,h);
      theory_scratch_reset(local);
    }
    guarded_applications(a,b);
    theory_scratch_reset(frame);
    if (cached) proof_cache_end();
    theory_require(theory_scratch_mark()==0,"equality test releases scratch");
  }
  implication_applications(a,b);
  ThmBody final=*get_thm(proof_refl(a));
  theory_require(record_proof_end(),"finish equality recording");
  rewind(snapshot); rewind(trace);
  ThmBody replayed;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&replayed) &&
    !memcmp(&final,&replayed,sizeof(final)),"independent equality replay");
  fclose(snapshot); fclose(trace);
  printf("Passed %u equality endpoint, cost, guard, scratch-lifetime and raw replay checks.\n",checks);
  return 0;
}
