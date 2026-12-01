#include "internal.h"
#include "mask-program.h"
#include "definitions/four-color/masks.h"
#include "definitions/set-theory.h"
#include "prover/core/lemma-store.h"
#include "prover/lists/theorems.h"
#include "definitions/lists.h"
#include "color-bits.h"

typedef struct {DefinitionState*s;unsigned direction,palette;} Program;
static Theorem chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Theorem empty_build(void*data){
  Program*r=data;Symbol op=require_color_mask_program(r->s,r->direction,r->palette);
  Theorem t=opened(op,boolean.False,boolean.False);
  ThmBody call=*get_thm(theory_node(get_thm(t)->f).definition);
  t=chain(t,opened(call.f,call.x,call.y));
  return chain(t,four_color_recursion_at_empty(r->s,get_thm(t)->f));
}
Theorem four_color_mask_program_empty(DefinitionState*s,unsigned d,unsigned p){
  Program r={s,d,p};Symbol op=require_color_mask_program(s,d,p),base=define_color_palette_program(s,p);
  (void)list_equation(s,"list-length-empty",X,Y);
  char key[96];snprintf(key,sizeof(key),"four-color.mask-program-empty.%u.%u.v1",d,p);
  return lemma_require(key,(ThmBody){unary(op,boolean.False),base,X,Y},empty_build,&r);
}
Theorem four_color_mask_program_empty_tables(DefinitionState*s){
  Theorem result=proof_refl(boolean.True);
  for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
    unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
    Theorem t=proof_equation(eq_introduce(four_color_mask_program_empty(s,d,p)));
    result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));
  }
  return result;
}

typedef struct {Program program;unsigned bit;ThmBody expected;} Native;
Theorem four_color_mask_step_rows(DefinitionState*s,Symbol template,Symbol child){
 Theorem t=opened(require_color_mask_program_step(s),template,child);
 ThmBody table=view(get_thm(t)->f,boolean.Pair);Theorem halves[2];
 for(unsigned h=0;h<2;++h){ThmBody half=view(h?table.y:table.x,boolean.Pair);Theorem rows[2];
  for(unsigned j=0;j<2;++j){ThmBody row=view(j?half.y:half.x,boolean.Pair),flags=view(row.y,boolean.Pair),choice=view(flags.y,conditional.Ite),branches=view(choice.y,boolean.Pair);
   theory_require(choice.x==boolean.False||choice.x==boolean.True,"fixed mask row self flag");
   Theorem next=choice.x==boolean.False?ite_false(branches.x,branches.y):ite_true(branches.x,branches.y);
   rows[j]=proof_congruence(boolean.Pair,proof_refl(row.x),proof_congruence(boolean.Pair,proof_refl(flags.x),next));
  }
  halves[h]=proof_congruence(boolean.Pair,rows[0],rows[1]);
 }
 return chain(t,proof_congruence(boolean.Pair,halves[0],halves[1]));
}
static Theorem bit_equation(Program*r,unsigned bit){
 DefinitionState*s=r->s;Symbol op=require_color_mask_program(s,r->direction,r->palette),
  core=require_color_mask_program_core(s),step=require_color_mask_program_step(s),cons=require_list_cons(s),a=bit?boolean.True:boolean.False;
 Theorem law=four_color_mask_program_cons(s),test=four_color_digit_equal(s,bit,1);
 FolOperator ops[]={{op,0,1},{core,0,2},{step,0,2},{cons,0,2},{require_successor(s),0,1}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem previous=opened(op,X,X);ThmBody old=view(get_thm(previous)->f,core);
 Theorem t=opened(op,term(cons,a,X),term(cons,a,X));
 t=chain(t,proof_equation(proof_template_instantiate(law,term(boolean.Pair,a,X),old.y)));
 ThmBody call=view(get_thm(t)->f,step),choice=view(call.x,conditional.Ite),branches=view(choice.y,boolean.Pair);
 Theorem select=chain(ite_rewrite(test,proof_refl(branches.x),proof_refl(branches.y)),bit?ite_true(branches.x,branches.y):ite_false(branches.x,branches.y));
 t=chain(t,proof_congruence(step,select,proof_symm(previous)));
 call=view(get_thm(t)->f,step);
 /* This evaluation only projects four fixed template rows and selects their
  * self flags. The recursive program stays folded and is never rewalked. */
 t=chain(t,four_color_mask_step_rows(s,call.x,call.y));
 fol_operators_end(folds,5);return t;
}
static Theorem native_build(void*data){
 Native*r=data;Theorem t=r->bit==2?four_color_mask_program_empty(r->program.s,r->program.direction,r->program.palette):bit_equation(&r->program,r->bit);
 Symbol lhs=term(r->expected.f,r->expected.x,r->expected.y);
 FolFold op;fol_fold_begin(&op,require_color_mask_program(r->program.s,r->program.direction,r->program.palette));
 t=chain(fol_equal(lhs,get_thm(t)->out),t);t=chain(t,fol_equal(get_thm(t)->f,r->expected.out));
 fol_fold_end(&op);
 return proof_as_application(proof_symm(t),r->expected.f,r->expected.x,r->expected.y);
}
Theorem four_color_mask_program_native(DefinitionState*s,unsigned d,unsigned p,unsigned bit,ThmBody expected){
 theory_require(bit<=2,"mask program constructor");Native request={{s,d,p},bit,expected};char key[96];
 snprintf(key,sizeof(key),"four-color.mask-program-native.%u.%u.%u.v1",d,p,bit);
 return lemma_require(key,expected,native_build,&request);
}
Theorem four_color_mask_program_bits(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);Symbol succ=require_successor(s),cons=require_list_cons(s),colors[]={boolean.False,boolean.True,0,0};
 colors[2]=unary(succ,boolean.True);colors[3]=unary(succ,colors[2]);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
  unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);Symbol op=require_color_mask_program(s,d,p);
  for(unsigned bit=0;bit<2;++bit){
   Symbol rows[4];for(unsigned c=0;c<4;++c){unsigned e=c==3?0:c+1;bool active=e&&e!=d;
    rows[c]=term(boolean.Pair,colors[(p>>(2*(e^(active&&bit?d:0))))&3],term(boolean.Pair,active?boolean.False:boolean.True,active?unary(op,X):boolean.False));}
   Symbol rhs=term(boolean.Pair,term(boolean.Pair,rows[0],rows[1]),term(boolean.Pair,rows[2],rows[3])),word=term(cons,bit?boolean.True:boolean.False,X);
   Theorem t=four_color_mask_program_native(s,d,p,bit,(ThmBody){rhs,op,word,word});
   t=proof_equation(eq_introduce(proof_equation_symm(t)));
   result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));
  }
 }
 return result;
}
