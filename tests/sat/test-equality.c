#include "prover/core/setup.h"
#include <stdlib.h>
#include <string.h>
#include "equality.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"

static void expect(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==out && h.f==f && h.x==x && h.y==y,"SAT equality shape");
}
int main(void) {
  theory_require(init(),"init"); axioms_init_bool();
  Symbol a=theory_opaque("a"), b=theory_opaque("b"), c=theory_opaque("c");
  FILE *snapshot=tmpfile(), *proof=tmpfile();
  theory_require(snapshot && proof && dump_theorems(snapshot) && record_proof_begin_raw(proof),"record SAT equality test");
  proof_recipes_begin_boolean(64);
  sat_equality_prepare();
  ScratchMark mark=theory_scratch_mark();
  Symbol na=get_thm(sat_not(a))->out, nb=get_thm(sat_not(b))->out;
  Symbol ca=get_thm(sat_and(c,na))->out, mask=get_thm(sat_and(ca,nb))->out;
  Theorem fa=sat_false_weaken(sat_block(c,a,true),nb), fb=sat_block(ca,b,true);
  expect(fa,boolean.False,boolean.And,mask,a);
  expect(fb,boolean.False,boolean.And,mask,b);
  /* Coincident arguments: the supplied falsity also matches the new mask,
   * but that mask must remain explicit in the conclusion. */
  Theorem blocked=sat_block(c,a,true);
  Symbol repeated=get_thm(sat_and(ca,a))->out;
  expect(sat_false_weaken(blocked,a),boolean.False,boolean.And,repeated,a);
  Theorem clause=proof_app(boolean.Or,a,b), joined=sat_false_or(clause,fa,fb);
  expect(joined,boolean.False,boolean.And,mask,get_thm(clause)->out);
  SignedPacking cache={0};
  sat_false_or_cached(clause,fa,fb,&cache);
  uint64_t start=record_proof_input_steps();
  expect(sat_false_or_cached(clause,fa,fb,&cache),boolean.False,boolean.And,mask,get_thm(clause)->out);
  theory_require(record_proof_input_steps()-start==9,"warm fused OR node uses nine kernel calls");
  start=record_proof_input_steps();
  Theorem children=sat_false_split_both(clause,joined);
  expect(children,boolean.False,boolean.And,mask,a);
  expect(children+1,boolean.False,boolean.And,mask,b);
  theory_require(record_proof_input_steps()-start==23,"shared false split uses 23 kernel calls");
  expect(sat_false_split(clause,joined,false),boolean.False,boolean.And,mask,a);
  expect(sat_false_split(clause,joined,true),boolean.False,boolean.And,mask,b);
  /* Both returned slots survive subsequent scratch operations. */
  expect(children,boolean.False,boolean.And,mask,a);
  expect(children+1,boolean.False,boolean.And,mask,b);
  expect(sat_not(na),a,boolean.Not,na,na);
  /* Binary propagation consumes absorption and one false literal, including
   * both orientations and a negative inferred literal (no double negation). */
  for (unsigned side=0;side<2;++side) for (unsigned negative=0;negative<2;++negative) {
    Symbol unit=negative ? nb : b;
    Theorem d=proof_app(boolean.Or,side ? a : unit,side ? unit : a);
    Symbol ds=get_thm(d)->out,m=get_thm(sat_and(ca,ds))->out;
    Theorem known=sat_false_weaken(sat_block(c,a,true),ds);
    Theorem absorption=proof_equation(proof_instantiate3(boolean.associative,ca,ds,ds));
    absorption=proof_trans(absorption,proof_congruence(boolean.And,proof_refl(ca),bool_and_idempotent(ds)));
    absorption=proof_as_application(proof_symm(absorption),boolean.And,m,ds);
    SignedPacking binary_cache={0};
    expect(sat_unit_binary(d,known,absorption,side,&binary_cache),boolean.False,boolean.And,m,negative ? b : nb);
    start=record_proof_input_steps();
    expect(sat_unit_binary(d,known,absorption,side,&binary_cache),boolean.False,boolean.And,m,negative ? b : nb);
    theory_require(record_proof_input_steps()-start==(negative ? 16 : 14),"warm binary unit kernel cost");
  }
  /* Global clauses have their own template and cache their unfolded truth.
   * A | !A supplies a theorem without adding any test assumptions. */
  for (unsigned side=0;side<2;++side) {
    Theorem d=proof_app(boolean.Or,a,na),truth=proof_symm(bool_or_complement(a));
    Symbol m=side ? ca : get_thm(sat_and(c,a))->out;
    Theorem known=sat_block(c,a,side);
    SignedPacking global_cache={0};
    sat_unit_binary(d,known,truth,side,&global_cache);
    start=record_proof_input_steps();
    expect(sat_unit_binary(d,known,truth,side,&global_cache),boolean.False,boolean.And,m,side ? a : na);
    theory_require(record_proof_input_steps()-start==(side ? 20 : 18),"warm global binary unit cost");
  }
  /* Duplicate units need just two parameters, with no packed pair. */
  for (unsigned negative=0;negative<2;++negative) {
    Symbol lit=negative ? na : a;
    Theorem d=proof_app(boolean.Or,lit,lit);
    Symbol ds=get_thm(d)->out,m=get_thm(sat_and(c,ds))->out;
    Theorem absorption=proof_equation(proof_instantiate3(boolean.associative,c,ds,ds));
    absorption=proof_trans(absorption,proof_congruence(boolean.And,proof_refl(c),bool_and_idempotent(ds)));
    absorption=proof_as_application(proof_symm(absorption),boolean.And,m,ds);
    sat_unit_duplicate(d,m,absorption);
    start=record_proof_input_steps();
    expect(sat_unit_duplicate(d,m,absorption),boolean.False,boolean.And,m,negative ? a : na);
    theory_require(record_proof_input_steps()-start==(negative ? 9 : 7),"warm duplicate unit kernel cost");
  }
  /* Terminal binary conflict, globally true and CNF-absorbed. */
  {
    Theorem d=proof_app(boolean.Or,a,na),truth=proof_symm(bool_or_complement(a));
    Symbol m=get_thm(sat_and(ca,a))->out;
    Theorem false_mask=proof_equation(sat_block(c,a,true));
    Theorem left=proof_rewrite_arguments(sat_and(boolean.False,a),false_mask,proof_refl(a));
    Theorem right=proof_rewrite_arguments(sat_and(boolean.False,na),false_mask,proof_refl(na));
    Theorem identity=sat_and(m,boolean.True);
    Theorem absorption=proof_rewrite_arguments(identity,proof_refl(m),truth);
    for (unsigned global=0;global<2;++global) {
      SignedPacking terminal_cache={0};
      Theorem premise=global ? truth : absorption;
      expect(sat_conflict_binary(d,left,right,premise,&terminal_cache),boolean.False,m,X,Y);
      start=record_proof_input_steps();
      expect(sat_conflict_binary(d,left,right,premise,&terminal_cache),boolean.False,m,X,Y);
      theory_require(record_proof_input_steps()-start==(global ? 16 : 12),"warm terminal binary cost");
    }
  }
  /* Both unit polarities, with/without an explicit named-clause alias.
   * Returning to earlier masks exercises replacement of the shared constant
   * certificate. All conversions below are independently replayed. */
  Symbol literals[4]={a,na,0,0};
  for (unsigned i=0;i<2;++i) {
    Theorem definition=theory_reserve(1);
    literals[2+i]=new_node_def(X,literals[i],literals[i],definition);
    theory_require(literals[2+i]!=0,"unit alias definition");
    theory_import_node(literals[2+i],NULL,definition);
  }
  for (unsigned pass=0;pass<8;++pass) {
    unsigned i=pass%4;
    Symbol lit=literals[i],neg=get_thm(sat_not(lit))->out,m=get_thm(sat_and(c,lit))->out;
    Theorem absorption=proof_equation(proof_instantiate3(boolean.associative,c,lit,lit));
    absorption=proof_trans(absorption,proof_congruence(boolean.And,proof_refl(c),bool_and_idempotent(lit)));
    absorption=proof_as_application(proof_symm(absorption),boolean.And,m,lit);
    Symbol extended=get_thm(sat_and(m,lit))->out;
    expect(sat_absorb_weaken(absorption,lit),extended,boolean.And,extended,lit);
    unsigned warm=5+(i%2)+(i>=2 ? 5 : 0);
    start=record_proof_input_steps();
    expect(sat_unit_global(absorption),boolean.False,boolean.And,m,neg);
    theory_require(record_proof_input_steps()-start==warm+4,"unit conversion with changed mask");
    start=record_proof_input_steps();
    expect(sat_unit_global(absorption),boolean.False,boolean.And,m,neg);
    theory_require(record_proof_input_steps()-start==warm,"unit conversion reuses mask constant proof");
  }
  /* The intermediate descent conversion reuses M=M&True. Its core needs
   * six operations, or eight when !B is evaluated by double-negation. */
  for (unsigned negative=0;negative<2;++negative) {
    Symbol lit=negative ? na : a,m=get_thm(sat_and(c,lit))->out;
    Theorem falsity=sat_block(c,a,negative);
    sat_finish(m,lit,falsity);
    start=record_proof_input_steps();
    expect(sat_finish(m,lit,falsity),m,boolean.And,m,lit);
    theory_require(record_proof_input_steps()-start==(negative ? 8 : 6),"warm falsity-to-absorption conversion");
  }
  Theorem completed=sat_finish(ca,na,sat_block(c,a,true));
  expect(completed,ca,boolean.And,ca,na);
  ThmBody final=*get_thm(completed);
  theory_scratch_reset(mark); proof_recipes_end();
  theory_require(record_proof_end() && !fseek(snapshot,0,SEEK_SET) && load_theorems(snapshot) &&
    !fseek(proof,0,SEEK_SET),"reload SAT equation fixture");
  ThmBody replayed;
  theory_require(proof_stream_replay(proof,&replayed) && !memcmp(&final,&replayed,sizeof(final)),"SAT equation raw replay");
  fclose(snapshot); fclose(proof);
  puts("SAT fused distribution, binary propagation, splitting, weakening, complement normalization and closure replayed.");
}
