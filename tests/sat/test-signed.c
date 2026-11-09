#include "sat/equality.h"
#include <string.h>
#include "prover/core/setup.h"
#include "prover/logic/signed.h"
#include "prover/logic/meet.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"

static void expect(Theorem t,Symbol m,Symbol a,bool negative) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==m && h.f==signed_filter(negative) && h.x==m && h.y==a,"signed fact shape");
}
static Theorem mask(Symbol m,Symbol a,bool negative) { return proof_app(signed_filter(negative),m,a); }
static Symbol lit(Symbol a,bool negative) { return negative ? unary(boolean.Not,a) : a; }
int main(void) {
  theory_require(init(),"init"); axioms_init_bool();
  Symbol a=theory_opaque("a"),b=theory_opaque("b"),c=theory_opaque("c");
  FILE *snapshot=tmpfile(),*proof=tmpfile();
  theory_require(snapshot && proof && dump_theorems(snapshot) && record_proof_begin_raw(proof),"signed test recording");
  proof_recipes_begin_boolean(128); sat_equality_prepare(); signed_begin();
  for(unsigned nf=0;nf<2;++nf)for(unsigned nm=0;nm<2;++nm) {
    Theorem first=mask(c,a,nf),fact=signed_block(first);
    Symbol m=get_thm(first)->out;
    Theorem second=mask(m,b,nm),inclusion=signed_parent(second);
    expect(inclusion,get_thm(second)->out,m,false);
    expect(signed_chain(inclusion,fact),get_thm(second)->out,a,nf);
    /* Coincident atoms and guards still have to retain the exact claim. */
    Theorem third=mask(get_thm(second)->out,a,!nf);
    Theorem chain=meet_chain(signed_parent(third),inclusion);
    expect(signed_chain(chain,fact),get_thm(third)->out,a,nf);
    expect(signed_chain(signed_parent(second),signed_parent(first)),get_thm(second)->out,c,false);
  }
  /* Conjunction descent uses unrounded atoms and fresh argument pairs.
   * Unlike repeated SAT propagation, these counts include pair setup. */
  MeetDescent descent=meet_prepare_descent();
  Theorem conjunction=proof_app(boolean.And,a,b);Symbol ab=get_thm(conjunction)->out;
  Symbol guards[]={c,a,b};
  for (unsigned mode=0;mode<3;++mode) {
    ScratchMark mark=theory_scratch_mark();
    Theorem parent=meet_projection(guards[mode],ab,true);Symbol guard=get_thm(parent)->out;
    uint64_t start=record_proof_input_steps();
    Theorem children=mode ? meet_descend_one(&descent,parent,conjunction,mode==2) : meet_descend_both(&descent,parent,conjunction);
    theory_require(record_proof_input_steps()-start==(mode ? 12 : 13),"conjunction descent includes cold pair setup");
    expect(children,guard,mode==2?b:a,false);
    if (!mode) expect(children+1,guard,b,false);
    theory_scratch_reset(mark);
  }
  Theorem last=0;
  for (unsigned signs=0;signs<4;++signs) {
    ScratchMark mark=theory_scratch_mark();
    Theorem clause=proof_app(signed_operator(signs),a,b); Symbol g=get_thm(clause)->out;
    Theorem ma=mask(c,a,!(signs&1)),mb=mask(get_thm(ma)->out,b,!(signs&2)); Symbol m=get_thm(mb)->out;
    Theorem left=signed_weaken(signed_block(ma),mb),right=signed_block(mb);
    expect(left,m,a,!(signs&1)); expect(right,m,b,!(signs&2));
    SignedPacking cache={0};
    signed_join(signs,clause,left,right,&cache);
    uint64_t start=record_proof_input_steps();
    Theorem joined=signed_join(signs,clause,left,right,&cache);
    expect(joined,m,g,true);
    theory_require(record_proof_input_steps()-start==8,"signed false join takes eight operations");
    Theorem children[2]; signed_split(signs,clause,joined,&cache,children);
    expect(children[0],m,a,!(signs&1)); expect(children[1],m,b,!(signs&2));
    start=record_proof_input_steps(); signed_split(signs,clause,joined,&cache,children);
    theory_require(record_proof_input_steps()-start==8,"signed assumption split takes eight operations");
    signed_packing_release(&cache);
    for (unsigned side=0;side<2;++side) {
      bool known_negative=!(signs&(side ? 1 : 2)),unit_negative=(signs&(side ? 2 : 1))!=0;
      Symbol known=side ? a : b,unit=side ? b : a;
      Theorem first=mask(c,known,known_negative),second=mask(get_thm(first)->out,unit,unit_negative);
      Symbol mm=get_thm(second)->out;
      Theorem k=signed_weaken(signed_block(first),second),u=signed_block(second);
      Theorem positive=u;
      if (unit_negative) positive=proof_as_application(proof_trans(proof_equation(u),proof_expand(signed_filter(true),mm,unit)),boolean.And,mm,lit(unit,true));
      Theorem intro=meet_from_implication(bool_or_intro(lit(a,signs&1),lit(b,signs&2),side));
      Theorem premise=meet_chain(positive,intro);
      premise=proof_rewrite_arguments(premise,proof_refl(mm),proof_symm(signed_expand(signs,a,b)));
      SignedPacking uc={0};
      signed_unit(signs,clause,k,premise,side,&uc);
      start=record_proof_input_steps();
      Theorem result=signed_unit(signs,clause,k,premise,side,&uc);
      expect(result,mm,unit,unit_negative);
      theory_require(record_proof_input_steps()-start==9,"signed unit takes nine operations");
      signed_packing_release(&uc);
    }
    last=theory_keep(joined); theory_scratch_reset(mark);
  }
  for (unsigned negative=0;negative<2;++negative) {
    Theorem first=mask(c,a,negative),second=mask(get_thm(first)->out,a,!negative);
    Symbol m=get_thm(second)->out;
    Theorem f=signed_weaken(signed_block(first),second),g=signed_block(second);
    Theorem contradiction=signed_refute(negative ? g : f,negative ? f : g);
    ThmBody zero=*get_thm(contradiction);
    theory_require(zero.out==boolean.False && zero.f==m && zero.x==X && zero.y==Y,"signed contradiction shape");
    Theorem unfolded=sat_false_unfold(contradiction,second);
    expect(signed_finish(get_thm(first)->out,a,negative,unfolded),get_thm(first)->out,a,negative);
    expect(signed_false(m),m,boolean.False,true);
    Theorem truth=proof_symm(bool_or_complement(a));
    expect(signed_truth(m,truth),m,get_thm(truth)->f,false);
  }
  for (unsigned signs=0;signs<4;++signs) for (unsigned side=0;side<2;++side) {
    Symbol v=(signs==0 || signs==3) ? lit(a,true) : a;
    Theorem clause=proof_app(signed_operator(signs),a,v),truth;
    if (signs==1) truth=proof_symm(bool_implies_refl(a));
    else truth=proof_symm(proof_trans(signed_expand(signs,a,v),bool_or_complement(lit(a,signs&1))));
    Symbol known=side ? a : v,unit=side ? v : a;
    bool nk=!(signs&(side ? 1 : 2)),nu=(signs&(side ? 2 : 1))!=0;
    Theorem app=mask(c,known,nk),fact=signed_block(app); Symbol m=get_thm(app)->out;
    SignedPacking cache={0}; signed_unit(signs,clause,fact,truth,side,&cache);
    uint64_t start=record_proof_input_steps();
    expect(signed_unit(signs,clause,fact,truth,side,&cache),m,unit,nu);
    theory_require(record_proof_input_steps()-start==9,"global signed unit takes nine operations");
    signed_packing_release(&cache);
  }
  ThmBody final=*get_thm(last);
  /* Make the selected fact the last recorded instruction. */
  Theorem end=theory_scratch_reserve(1),x=proof_refl(final.x),y=proof_refl(final.y),out=proof_refl(final.out);
  theory_require(rule_substitute1(last,x,y,out,end),"last signed test theorem");
  signed_end(); proof_recipes_end();
  theory_require(record_proof_end() && !fseek(snapshot,0,SEEK_SET) && load_theorems(snapshot) && !fseek(proof,0,SEEK_SET),"reload signed fixture");
  ThmBody replayed;
  theory_require(proof_stream_replay(proof,&replayed) && !memcmp(&final,&replayed,sizeof(final)),"signed template independent replay");
  fclose(snapshot); fclose(proof);
  puts("Signed clause joins, splitting, and both unit directions proved and replayed for every polarity.");
}
