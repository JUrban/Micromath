/* Interpret the output of a compiled row. Recursion stays behind the shared
 * row laws; the only cases here are the three colors and the copy instruction. */
#include "internal.h"
#include "mask-program.h"
#include "color-bits.h"
#include "palette.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/flips.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"

typedef struct {
 DefinitionState*s;unsigned d,p;Symbol op,rename,nz,xor,len,norm,at,emit,entry;
 Symbol lhs,rhs,empty,bit,condition[3],leaf[4];Theorem digit[4],fixed[3];
} Request;
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem qchain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,h.x));}
static Theorem selected(Theorem yes,Symbol a,Symbol b){Symbol c=get_thm(yes)->y;Theorem t=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));return use(proof_equation(eq_conditional_intro(c,ite(c,a,b),a,t)),fol_rewrite(yes,logic_proposition(c)));}
static Theorem rejected(Theorem no,Symbol c,Symbol a,Symbol b){return qchain(under(get_thm(no)->x,proof_symm(ite_swap(c,b,a))),selected(no,b,a));}
static Symbol semantic(Request*r,Symbol mask,Symbol a){
 Symbol active=both(set_in(a,r->nz),unary(boolean.Not,eq_value(a,four_color_digit(r->s,r->d)))),
  bit=both(set_in(boolean.False,unary(r->len,mask)),eq_value(term(r->at,unary(r->norm,mask),boolean.False),boolean.True));
 return ite(set_in(a,r->nz),unary(r->rename,ite(both(active,bit),term(r->xor,a,four_color_digit(r->s,r->d)),a)),a);
}
static Theorem head_present_build(void*data){
 DefinitionState*s=data;Symbol n=unary(require_list_length(s),X);
 Theorem natural=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(require_natural(s),n,n)));
 const DefinitionChallenge*c=set_theory_challenge("ordinal-zero-order");
 Theorem law=require_set_theory_theorem(s,c);law=chain(law,opened(definition_require(s,&c->recipe),X,Y));
 law=proof_equation(proof_template_instantiate(law,n,Y));
 return exact(logic_close(use(law,ordinal)));
}
static Theorem head_present(DefinitionState*s){
 fol_prove_unary(require_list_length(s));Symbol n=unary(require_list_length(s),X);
 return lemma_require("four-color.mask-head-present.v1",(ThmBody){set_in(boolean.False,n),unary(boolean.Not,eq_value(n,boolean.False)),X,Y},head_present_build,s);
}
/* Reduce the semantic output at one of the three colors to the same nested
 * empty-mask/head-bit view as the compiled row. */
static Theorem semantic_digit(Request*r,unsigned c,Theorem present){
 DefinitionState*s=r->s;Symbol a=four_color_digit(s,c);
 Theorem nz=four_color_nonzero_membership(s,a),tests[3];
 for(unsigned i=0;i<3;++i)tests[i]=four_color_digit_equal(s,c,i+1);
 nz=chain(nz,proof_congruence(boolean.Or,tests[0],proof_congruence(boolean.Or,tests[1],tests[2])));
 nz=chain(nz,bool_evaluate(get_thm(nz)->f));
 Theorem active=proof_congruence(boolean.And,nz,proof_diagonal_congruence(boolean.Not,four_color_digit_equal(s,c,r->d)));
 active=chain(active,bool_evaluate(get_thm(active)->f));
 Theorem condition=proof_congruence(boolean.And,active,proof_congruence(boolean.And,present,proof_refl(r->bit)));
 Symbol target=c==r->d?boolean.False:both(unary(boolean.Not,r->empty),r->bit);
 Symbol atom=get_thm(condition)->f;Symbol atoms[]={r->empty,r->bit};
 condition=chain(condition,boolean_equation(atom,target,2,atoms));
 Theorem swap=four_color_xor_digit(s,c,r->d);
 Theorem inside=ite_rewrite(condition,swap,proof_refl(a));
 Theorem t=ite_rewrite(nz,proof_diagonal_congruence(r->rename,inside),proof_refl(a));
 Symbol value=get_thm(inside)->f;t=chain(t,ite_true(unary(r->rename,value),a));
 ThmBody choice=view(value,conditional.Ite),parts=view(choice.y,boolean.Pair);
 t=chain(t,fol_ite_argument(r->rename,choice.x,parts.x,parts.y,X,false));
 t=chain(t,ite_rewrite(proof_refl(choice.x),four_color_relabel_digit(s,r->p,c^r->d),four_color_relabel_digit(s,r->p,c)));
 Symbol unchanged=four_color_digit(s,(r->p>>(2*c))&3),changed=four_color_digit(s,(r->p>>(2*(c^r->d)))&3);
 if(c==r->d){
  t=chain(t,ite_false(changed,unchanged));
  t=chain(t,proof_symm(ite_diagonal(r->empty,unchanged)));
  t=chain(t,ite_rewrite(proof_refl(r->empty),proof_refl(unchanged),proof_symm(ite_diagonal(r->bit,unchanged))));
 }else{
  t=chain(t,ite_and_condition(unary(boolean.Not,r->empty),r->bit,changed,unchanged));
  t=chain(t,ite_swap(r->empty,ite(r->bit,changed,unchanged),unchanged));
 }
 return chain(fol_equal(semantic(r,X,a),get_thm(t)->out),t);
}
/* A row contains a literal output; zero is the copy-input instruction. */
static Theorem emit_row(Request*r,Symbol action,Symbol row,unsigned output){
 Symbol raw=get_thm(r->digit[output])->out,value=four_color_digit(r->s,output);
 Theorem t=fol_equal(term(action,row,Y),ite(eq_value(raw,boolean.False),Y,raw));
 Theorem test=proof_congruence(equality_axioms.Eq,r->digit[output],proof_refl(boolean.False));
 test=chain(test,four_color_digit_equal(r->s,output,0));
 t=chain(t,ite_rewrite(test,proof_refl(Y),r->digit[output]));
 return chain(t,output?ite_false(Y,value):ite_true(Y,value));
}
static Symbol decision(Request*r,unsigned i){if(i==3)return Y;return ite(r->condition[i],r->leaf[i],decision(r,i+1));}
static Theorem cases(Request*r,unsigned i,Symbol guard){
 Symbol target=eq_value(r->rhs,decision(r,i));
 if(i==3){
  Symbol nz=set_in(Y,r->nz);Theorem no=logic_assume(guard),expansion=four_color_nonzero_membership(r->s,Y);
  Symbol atoms[]={r->condition[0],r->condition[1],r->condition[2]};
  Theorem rule=proof_symm(boolean_equation(term(boolean.Impl,guard,unary(boolean.Not,get_thm(expansion)->f)),boolean.True,3,atoms));
  no=logic_apply(logic_from_truth(guard,proof_equation(rule)),no);
  no=fol_rewrite(no,proof_diagonal_congruence(boolean.Not,proof_symm(expansion)));
  ThmBody b=view(view(r->rhs,conditional.Ite).y,boolean.Pair);
  return fol_align_conclusion(rejected(no,nz,b.x,b.y),target);
 }
 Symbol c=r->condition[i],yesguard=both(guard,c),noguard=both(guard,unary(boolean.Not,c));
 Theorem equal=logic_and_right(logic_assume(yesguard));
 Theorem yes=fol_object_congruence(equal,semantic(r,ctx_lift(X),context.Bvar0));
 yes=qchain(yes,under(yesguard,r->fixed[i]));
 yes=qchain(yes,logic_eq_symmetry(selected(equal,r->leaf[i],decision(r,i+1))));
 Theorem no=cases(r,i+1,noguard);
 no=qchain(no,logic_eq_symmetry(rejected(logic_and_right(logic_assume(noguard)),c,r->leaf[i],decision(r,i+1))));
 return logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(c))),fol_align_conclusion(yes,target),fol_align_conclusion(no,target));
}
PROFILE_STATIC_PROOF(emit_build,(void*data),(data)){
 Request*r=data;DefinitionState*s=r->s;Theorem present=head_present(s),rows[4];
 r->digit[0]=proof_refl(boolean.False);r->digit[1]=proof_refl(boolean.True);r->digit[2]=arithmetic_successor_one(s);
 r->digit[3]=proof_diagonal_congruence(require_successor(s),r->digit[2]);
 for(unsigned i=0;i<4;++i)rows[i]=four_color_mask_program_row(s,r->d,r->p,i);
 for(unsigned i=0;i<3;++i){r->condition[i]=eq_value(Y,four_color_digit(s,i+1));r->fixed[i]=semantic_digit(r,i+1,present);r->leaf[i]=get_thm(r->fixed[i])->f;}
 FolOperator ops[]={{r->op,0,1},{r->entry,0,2},{r->emit,0,2},{r->rename,0,1},{r->xor,0,2},{r->len,0,1},{r->norm,0,1},{r->at,0,2},{require_list_tail(s),0,1}};
 FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol program=unary(r->op,X),action=ite(eq_value(boolean.P0,boolean.False),Y,boolean.P0);Theorem outputs[4];
 for(unsigned i=0;i<4;++i){
  unsigned c=i==3?0:i+1,plain=(r->p>>(2*c))&3,changed=(r->p>>(2*(c&&c!=r->d?c^r->d:c)))&3;
  ThmBody outer=view(get_thm(rows[i])->f,conditional.Ite),b=view(outer.y,boolean.Pair),inner=view(b.y,conditional.Ite),v=view(inner.y,boolean.Pair);
  Theorem bit=fol_ite_argument(action,inner.x,v.x,v.y,Y,false);
  bit=chain(bit,ite_rewrite(proof_refl(inner.x),emit_row(r,action,v.x,changed),emit_row(r,action,v.y,plain)));
  Theorem out=proof_congruence(action,rows[i],proof_refl(Y));
  out=chain(out,fol_ite_argument(action,outer.x,b.x,b.y,Y,false));
  out=chain(out,ite_rewrite(proof_refl(outer.x),emit_row(r,action,b.x,plain),bit));
  if(i==3){out=chain(out,ite_rewrite(proof_refl(outer.x),proof_refl(Y),ite_diagonal(inner.x,Y)));out=chain(out,ite_diagonal(outer.x,Y));}
  outputs[i]=out;
 }
 Theorem entry=opened(r->entry,program,Y);Symbol original[4],conditions[3],tree=get_thm(entry)->f;
 for(unsigned i=0;i<3;++i){ThmBody t=view(tree,conditional.Ite),b=view(t.y,boolean.Pair);conditions[i]=t.x;original[i]=b.x;tree=b.y;}original[3]=tree;
 Theorem t=outputs[3];Symbol rest=original[3];
 for(unsigned i=3;i--;){
  Theorem branch=fol_ite_argument(action,conditions[i],original[i],rest,Y,false);
  branch=chain(branch,ite_rewrite(proof_refl(conditions[i]),outputs[i],t));
  ThmBody b=view(view(get_thm(branch)->f,conditional.Ite).y,boolean.Pair);
  branch=chain(branch,ite_rewrite(proof_congruence(equality_axioms.Eq,proof_refl(Y),r->digit[i+1]),proof_refl(b.x),proof_refl(b.y)));
  rest=ite(conditions[i],original[i],rest);t=branch;
 }
 Theorem result=chain(opened(r->emit,program,Y),proof_congruence(action,entry,proof_refl(Y)));
 result=chain(result,t);result=chain(result,proof_symm(exact(logic_close(cases(r,0,boolean.True)))));
 result=chain(fol_equal(r->lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,r->rhs));
 fol_operators_end(folds,9);return result;
}
Theorem four_color_mask_program_emit(DefinitionState*s,unsigned d,unsigned p){
 Request r={.s=s,.d=d,.p=p,.op=require_color_mask_program(s,d,p),.rename=define_four_color_relabel(s,p),.nz=require_nonzero_colors(s),.xor=require_four_color_xor(s),.len=require_list_length(s),.norm=require_to_list(s),.at=require_graph_apply(s),.emit=require_color_program_emit(s),.entry=require_color_program_entry(s)};
 fol_prove_unary(r.op);fol_prove_unary(r.rename);fol_prove_unary(r.len);fol_prove_unary(r.norm);
 r.empty=eq_value(unary(r.len,X),boolean.False);r.bit=eq_value(term(r.at,unary(r.norm,X),boolean.False),boolean.True);
 r.lhs=term(r.emit,unary(r.op,X),Y);r.rhs=semantic(&r,X,Y);
 char key[96];snprintf(key,sizeof(key),"four-color.mask-program-emit.%u.%u.v1",d,p);
 return lemma_require(key,(ThmBody){r.lhs,r.rhs,X,Y},emit_build,&r);
}
Theorem four_color_mask_program_emits(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  Theorem t=proof_equation(eq_introduce(four_color_mask_program_emit(s,d,p)));
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));
 }return result;
}
