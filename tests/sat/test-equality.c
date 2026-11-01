#include "setup.h"
#include <stdlib.h>
#include <string.h>
#include "equality.h"
#include "proof-recipes.h"
#include "record-proof.h"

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
  Theorem clause=proof_app(boolean.Or,a,b), joined=sat_false_or(clause,fa,fb);
  expect(joined,boolean.False,boolean.And,mask,get_thm(clause)->out);
  SatOrCache cache={0};
  sat_false_or_cached(clause,fa,fb,&cache);
  uint64_t start=record_proof_input_steps();
  expect(sat_false_or_cached(clause,fa,fb,&cache),boolean.False,boolean.And,mask,get_thm(clause)->out);
  theory_require(record_proof_input_steps()-start==9,"warm fused OR node uses nine kernel calls");
  expect(sat_false_split(clause,joined,false),boolean.False,boolean.And,mask,a);
  expect(sat_false_split(clause,joined,true),boolean.False,boolean.And,mask,b);
  expect(sat_not(na),a,boolean.Not,na,na);
  Theorem completed=sat_finish(ca,na,sat_block(c,a,true));
  expect(completed,ca,boolean.And,ca,na);
  ThmBody final=*get_thm(completed);
  theory_scratch_reset(mark); proof_recipes_end();
  theory_require(record_proof_end() && !fseek(snapshot,0,SEEK_SET) && load_theorems(snapshot) &&
    !fseek(proof,0,SEEK_SET),"reload SAT equation fixture");
  ThmBody replayed;
  theory_require(proof_stream_replay(proof,&replayed) && !memcmp(&final,&replayed,sizeof(final)),"SAT equation raw replay");
  fclose(snapshot); fclose(proof);
  puts("SAT fused distribution, splitting, weakening, complement normalization and closure replayed.");
}
