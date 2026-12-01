#include "internal.h"
#include "mask-laws.h"
#include "prover/core/lemma-store.h"
#include "definitions/four-color/masks.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "definitions/arithmetic.h"
#include "structural-laws.h"
#include "prover/lists/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include <string.h>

static Theorem chain(Theorem a,Theorem b) {
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t) {
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem apply(Theorem rule,Theorem fact) {
 rule=proof_equation(rule);ThmBody h=view(get_thm(rule)->f,boolean.Impl);
 fact=proof_equation(fact);fact=chain(fact,fol_equal(get_thm(fact)->f,h.x));
 return bool_apply_implication(proof_as_application(rule,boolean.Impl,h.x,h.y),fact);
}
static Theorem normal_cons(DefinitionState*s,Symbol a,Symbol b) {
 Symbol w=term(require_list_cons(s),a,b);
 Theorem valid=list_truth(s,"list-cons-valid",a,b),rule=list_truth(s,"to-list-identity",w,w);
 return exact(apply(rule,valid));
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem fact(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=four_color_finitary_challenge(name);
 Theorem t=require_four_color_finitary_theorem(s,c);Symbol symbol=definition_require(s,&c->recipe);
 t=chain(proof_equation(t),opened(symbol,X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem named(DefinitionState*s,const char*name,Symbol a,Symbol b){return exact(fact(s,name,a,b));}
static Theorem setlaw(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=set_theory_challenge(name);Theorem t=require_set_theory_theorem(s,c);
 Symbol op=definition_require(s,&c->recipe);t=chain(proof_equation(t),opened(op,X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem arithlaw(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=arithmetic_challenge(name);Theorem t=require_arithmetic_theorem(s,c);
 Symbol op=definition_require(s,&c->recipe);t=chain(proof_equation(t),opened(op,X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem use(Theorem law,Theorem premise){
 law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(premise)->x,law),fol_align_conclusion(premise,h.x));
}
static Theorem rows_open(DefinitionState*s,Symbol x,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x,rec=require_natural_recursion(s);
 Theorem d=opened(require_color_chord_rows_tail(s),x,n);ThmBody call=view(get_thm(d)->f,rec);
 Theorem normal=use(arithlaw(s,"to-nat-identity",n,Y),number);
 Symbol body=term(rec,term(boolean.Pair,ctx_lift(x),context.Bvar0),ctx_comp(call.y,ctx_keep(context.Tail)));
 return qchain(under(g,d),fol_object_congruence(normal,body));
}
static Theorem rows_zero(DefinitionState*s,Symbol x){
 Theorem number=setlaw(s,"nat-zero",X,Y);
 Theorem normal=exact(apply(arithlaw(s,"to-nat-identity",boolean.False,Y),number));
 Theorem d=opened(require_color_chord_rows_tail(s),x,boolean.False);
 ThmBody call=view(get_thm(d)->f,require_natural_recursion(s));
 Theorem args=proof_congruence(boolean.Pair,proof_refl(x),normal);
 d=chain(d,proof_congruence(call.f,args,proof_refl(call.y)));
 return chain(d,exact(setlaw(s,"nat-recursion-zero",x,call.y)));
}
static Theorem rows_next(DefinitionState*s,Symbol x,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x,succ=require_successor(s),op=require_color_chord_rows_tail(s),old=term(op,x,n);
 Theorem sn=use(setlaw(s,"nat-successor",n,Y),number);
 Theorem d=rows_open(s,x,unary(succ,n),sn);
 ThmBody call=view(view(get_thm(d)->y,equality_axioms.Eq).y,require_natural_recursion(s));
 Theorem step=use(setlaw(s,"nat-recursion-successor",term(boolean.Pair,x,n),call.y),number);
 step=qchain(step,under(g,fol_value(term(boolean.Pair,n,term(call.f,term(boolean.Pair,x,n),call.y)),call.y)));
 Theorem previous=rows_open(s,x,n,number);
 step=qchain(step,logic_eq_congruence(boolean.P1,logic_eq_symmetry(previous),logic_eq_symmetry(previous)));
 step=fol_align_conclusion(step,eq_value(term(call.f,call.x,call.y),unary(boolean.P1,old)));
 return qchain(d,step);
}
static DefinitionState *rows_state;
static Theorem rows_commute_step(Symbol n,Theorem number,Theorem previous){
 DefinitionState*s=rows_state;Symbol op=require_color_chord_rows_tail(s);
 previous=fol_align_conclusion(previous,eq_value(term(op,boolean.P1,n),unary(boolean.P1,term(op,X,n))));
 Theorem left=rows_next(s,boolean.P1,n,number);
 left=qchain(left,logic_eq_congruence(boolean.P1,previous,previous));
 Theorem right=rows_next(s,X,n,number);
 right=logic_eq_congruence(boolean.P1,right,right);
 return qchain(left,logic_eq_symmetry(right));
}
static Theorem rows_shift(DefinitionState*s){
 Symbol op=require_color_chord_rows_tail(s),nat=require_natural(s);
 (void)setlaw(s,"nat-zero",X,Y);(void)setlaw(s,"nat-successor",X,Y);
 (void)setlaw(s,"nat-recursion-zero",X,Y);(void)setlaw(s,"nat-recursion-successor",X,Y);
 (void)setlaw(s,"nat-weak-induction",Y,Y);(void)arithlaw(s,"to-nat-identity",X,Y);
 FolOperator ops[]={{op,0,2},{require_natural_recursion(s),2,2},{nat,0,1},{require_to_nat(s),0,1}};
 FolFold folds[4];fol_operators_begin(folds,4,ops);
 FolFold data;fol_fold_function_data_begin(&data,require_natural_recursion(s));
 Symbol predicate=eq_value(term(op,ctx_lift(boolean.P1),context.Bvar0),unary(boolean.P1,term(op,ctx_lift(X),context.Bvar0)));
 Theorem base=chain(rows_zero(s,boolean.P1),proof_symm(proof_diagonal_congruence(boolean.P1,rows_zero(s,X))));
 DefinitionState*previous=rows_state;rows_state=s;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(base)),rows_commute_step,require_to_nat(s));
 rows_state=previous;
 Symbol g=unary(nat,Y);Theorem number=logic_assume(g);
 Theorem commuting=fol_apply_bounded(fol_all_eliminate(logic_from_truth(g,all),Y),number,NULL);
 Theorem result=qchain(rows_next(s,X,Y,number),logic_eq_symmetry(commuting));
 fol_fold_end(&data);fol_operators_end(folds,4);return result;
}
static Theorem append_normalized(DefinitionState*s) {
 Symbol code=require_color_code_append(s),normal=require_to_list(s),cat=require_list_concat(s),
  len=require_list_length(s),e=eq_value(unary(len,X),boolean.False),xy=term(cat,X,Y),ny=unary(normal,Y);
 Theorem normalize=exact(apply(list_truth(s,"to-list-identity",xy,xy),list_truth(s,"list-concat-valid",X,Y)));
 (void)list_equation(s,"list-concat-normalized",X,Y);
 (void)list_equation(s,"list-concat-empty-left",X,Y);
 Theorem empty=list_empty_from_length(s,X,logic_assume(e));
 FolOperator ops[]={{normal,0,1},{cat,0,2},{len,0,1}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Theorem same=under(e,proof_symm(list_equation(s,"list-concat-normalized",X,Y)));
 same=qchain(same,fol_object_congruence(empty,term(cat,context.Bvar0,ctx_lift(ny))));
 same=qchain(same,under(e,chain(list_equation(s,"list-concat-empty-left",ny,Y),list_equation(s,"to-list-idempotent",Y,Y))));
 Theorem selection=eq_conditional_select(logic_eq_symmetry(same));
 Theorem t=proof_diagonal_congruence(normal,opened(code,X,Y));
 t=chain(t,fol_ite_argument(normal,e,Y,xy,X,false));
 t=chain(t,ite_rewrite(proof_refl(e),proof_refl(ny),normalize));
 t=chain(t,selection);fol_operators_end(folds,3);return t;
}
static Theorem append_cons(DefinitionState*s) {
 Symbol a=boolean.P0,b=boolean.P1,code=require_color_code_append(s),cons=require_list_cons(s),
  word=term(cons,a,b),len=require_list_length(s),succ=require_natural_successor(s);
 Theorem norm=named(s,"color-code-append-normalized",b,Y);
 Theorem cat=list_equation(s,"list-cons-concat",X,Y);
 Theorem nz=four_color_structural_law(s,"eq-successor-zero",eq_value(unary(succ,X),boolean.False),boolean.False);
 nz=proof_equation(proof_template_instantiate(nz,unary(len,b),Y));
 Theorem condition=chain(proof_congruence(equality_axioms.Eq,list_equation(s,"list-cons-length",a,b),proof_refl(boolean.False)),nz);
 Theorem t=opened(code,word,Y);ThmBody choice=view(get_thm(t)->f,conditional.Ite),branches=view(choice.y,boolean.Pair);
 t=chain(t,ite_rewrite(condition,proof_refl(branches.x),proof_refl(branches.y)));
 t=chain(t,ite_false(branches.x,branches.y));t=chain(t,cat);
 t=chain(t,proof_congruence(cons,proof_refl(a),proof_symm(norm)));
 return chain(t,list_equation(s,"list-cons-normalized",a,term(code,b,Y)));
}
static Symbol bounded(DefinitionState*s,Symbol mask,Symbol i){
 return ite(set_in(i,unary(require_list_length(s),mask)),
   term(require_graph_apply(s),unary(require_to_list(s),mask),i),boolean.False);
}
static Theorem bounded_head(DefinitionState*s,Symbol mask){
 Symbol n=unary(require_list_length(s),mask),e=eq_value(n,boolean.False),
   value=term(require_graph_apply(s),unary(require_to_list(s),mask),boolean.False);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",mask,Y));
 Theorem ordinal=logic_and_left(fol_rewrite(number,opened(require_natural(s),n,n)));
 Theorem order=exact(logic_close(use(setlaw(s,"ordinal-zero-order",n,Y),ordinal)));
 Theorem t=ite_rewrite(order,proof_refl(value),proof_refl(boolean.False));
 t=chain(t,ite_swap(e,value,boolean.False));
 return chain(t,proof_symm(opened(require_color_code_head(s),mask,mask)));
}
static Theorem ports_cons(DefinitionState*s){
 Symbol count=boolean.P0,mask=boolean.P1,rows=Y,op=require_color_mask_ports(s),
   cons=require_list_cons(s),graph=require_function_graph(s),len=require_list_length(s),
   tail=require_list_tail(s),rowop=require_color_chord_rows_tail(s),succ=require_successor(s),
   n=unary(len,count),tick=term(cons,boolean.False,count),tm=unary(tail,mask),tr=unary(boolean.P1,rows);
 (void)list_truth(s,"list-graph-cons",X,Y);(void)list_truth(s,"list-tail-bounded-value",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);(void)list_truth(s,"list-cons-length",X,Y);
 (void)fact(s,"color-chord-rows-shift",X,Y);(void)fact(s,"color-chord-rows-zero",X,Y);
 (void)setlaw(s,"nat-member",X,Y);(void)setlaw(s,"ordinal-zero-order",X,Y);
 (void)arithlaw(s,"to-nat-identity",X,Y);(void)fun_graph_congruence(s,X,Y,X);
 FolOperator ops[]={{op,0,2},{rowop,0,2},{len,0,1},{tail,0,1},{require_to_list(s),0,1},
   {require_graph_apply(s),0,2},{graph,2,2},{succ,0,1},{require_natural(s),0,1},
   {require_to_nat(s),0,1},{require_natural_successor(s),0,1},{require_color_code_head(s),0,1}};
 FolFold folds[12];fol_operators_begin(folds,12,ops);
 FolFold data;fol_fold_function_data_begin(&data,graph);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",count,Y));
 Theorem normal=use(arithlaw(s,"to-nat-identity",n,Y),number);
 Theorem ns=opened(require_natural_successor(s),n,n);
 ns=chain(ns,proof_diagonal_congruence(succ,exact(logic_close(normal))));
 Theorem size=chain(list_equation(s,"list-cons-length",boolean.False,count),ns);
 Theorem start=opened(op,tick,term(boolean.Pair,mask,rows));ThmBody call=view(get_thm(start)->f,graph);
 start=chain(start,proof_congruence(graph,size,proof_refl(call.y)));
 Theorem split=exact(logic_close(use(list_truth(s,"list-graph-cons",n,call.y),number)));
 start=chain(start,split);ThmBody pair=view(get_thm(start)->f,cons),leftgraph=view(pair.y,graph);
 Theorem head=fol_value(boolean.False,call.y);
 Symbol h0=bounded(s,mask,boolean.False),r0=unary(boolean.P0,term(rowop,rows,boolean.False));
 head=chain(head,fol_equal(get_thm(head)->f,term(boolean.Pair,h0,r0)));
 head=chain(head,proof_congruence(boolean.Pair,bounded_head(s,mask),proof_diagonal_congruence(boolean.P0,named(s,"color-chord-rows-zero",rows,Y))));
 Theorem target=opened(op,count,term(boolean.Pair,tm,tr));ThmBody rightgraph=view(get_thm(target)->f,graph);
 Symbol q=term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(n)),eq_value(leftgraph.y,rightgraph.y)),
   i=fol_witness(q,false),g=set_in(i,n),si=unary(succ,i);
 Theorem ni=use(setlaw(s,"nat-member",n,i),bool_implications_conjoin(logic_from_truth(g,logic_close(number)),logic_assume(g)));
 Theorem bits=use(list_truth(s,"list-tail-bounded-value",mask,i),ni);
 Theorem row=use(fact(s,"color-chord-rows-shift",rows,i),ni);
 Theorem values=logic_eq_congruence(boolean.Pair,bits,logic_eq_congruence(boolean.P0,row,row));
 Symbol lv=term(boolean.Pair,bounded(s,mask,si),unary(boolean.P0,term(rowop,rows,si))),
   rv=term(boolean.Pair,bounded(s,tm,i),unary(boolean.P0,term(rowop,tr,i)));
 values=fol_align_conclusion(values,eq_value(lv,rv));
 values=qchain(under(g,fol_value(i,leftgraph.y)),values);
 values=qchain(values,under(g,proof_symm(fol_value(i,rightgraph.y))));
 Theorem all=logic_close(fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(values))));
 Theorem equal=exact(apply(proof_equation(fun_graph_congruence(s,n,leftgraph.y,rightgraph.y)),all));
 equal=chain(equal,proof_symm(target));
 start=chain(start,proof_congruence(cons,head,equal));
 fol_fold_end(&data);fol_operators_end(folds,12);return start;
}
Theorem four_color_mask_constructor(DefinitionState*s,const char*name) {
 if(!strcmp(name,"color-mask-ports-cons"))return eq_introduce(ports_cons(s));
 if(!strcmp(name,"color-chord-rows-zero"))return eq_introduce(rows_zero(s,X));
 if(!strcmp(name,"color-chord-rows-shift"))return rows_shift(s);
 if(!strcmp(name,"color-code-append-normalized"))return eq_introduce(append_normalized(s));
 if(!strcmp(name,"color-code-append-cons"))return eq_introduce(append_cons(s));
 Symbol normal=require_to_list(s),cons=require_list_cons(s),image=require_function_image(s),
   valid=require_color_mask_valid(s),two=definition_symbol(s,"set.Two");
 Theorem t;
 if(!strcmp(name,"color-mask-ports-empty")){
   Symbol op=require_color_mask_ports(s),graph=require_function_graph(s);
   Theorem length=list_equation(s,"list-length-empty",X,Y);
   t=opened(op,boolean.False,Y);ThmBody call=view(get_thm(t)->f,graph);
   t=chain(t,proof_congruence(graph,length,proof_refl(call.y)));
   t=chain(t,opened(graph,boolean.False,call.y));ThmBody im=view(get_thm(t)->f,sets.Image);
   return eq_introduce(chain(t,set_image_empty(im.y)));
 }
 if(!strcmp(name,"color-mask-cons-zero")||!strcmp(name,"color-mask-cons-one")){
   bool bit=!strcmp(name,"color-mask-cons-one");Symbol value=bit?boolean.True:boolean.False;
   t=named(s,"color-mask-cons",value,X);
   Theorem member=proof_congruence(sets.In,proof_refl(value),opened(two,X,Y));
   member=chain(member,set_upair_membership(value,boolean.False,boolean.True));
   Symbol other=eq_value(value,bit?boolean.False:boolean.True);
   Theorem self=proof_equation_symm(eq_reflexive(value));
   member=chain(member,proof_congruence(boolean.Or,bit?proof_refl(other):self,bit?self:proof_refl(other)));
   member=chain(member,boolean_equation(get_thm(member)->f,boolean.True,1,&other));
   Symbol mask=unary(valid,X);
   t=chain(t,proof_congruence(boolean.And,member,proof_refl(mask)));
   return eq_introduce(chain(t,boolean_equation(both(boolean.True,mask),mask,1,&mask)));
 }
 if(!strcmp(name,"color-code-head-cons")){
   Symbol head=require_color_code_head(s),heador=require_list_head_or(s),word=term(cons,X,Y);
   (void)list_equation(s,"list-head-or-cons",term(boolean.Pair,X,Y),boolean.False);
   FolOperator ops[]={{normal,0,1},{require_graph_apply(s),0,2},{require_list_length(s),0,1}};
   FolFold folds[3];fol_operators_begin(folds,3,ops);
   t=chain(opened(head,word,word),proof_symm(opened(heador,word,boolean.False)));
   t=chain(t,list_equation(s,"list-head-or-cons",term(boolean.Pair,X,Y),boolean.False));
   fol_operators_end(folds,3);return eq_introduce(t);
 }
 if(!strcmp(name,"color-mask-empty")){
   t=opened(valid,boolean.False,boolean.False);
   Theorem n=exact(apply(list_truth(s,"to-list-identity",boolean.False,boolean.False),list_truth(s,"list-empty",X,Y)));
   Theorem range=proof_diagonal_congruence(image,n);
   range=chain(range,opened(image,boolean.False,boolean.False));
   range=chain(range,set_image_empty(unary(boolean.P1,context.Bvar0)));
   t=chain(t,proof_congruence(sets.Subset,range,proof_refl(two)));
   t=chain(t,proof_equation_symm(set_empty_subset(two)));return eq_introduce(t);
 }
 theory_require(!strcmp(name,"color-mask-cons"),"mask constructor name");
 Symbol word=term(cons,X,Y),range=unary(image,unary(normal,Y));
 Theorem values=proof_diagonal_congruence(image,normal_cons(s,X,Y));
 values=chain(values,list_cons_image(s,X,Y));
 values=chain(values,set_lattice_commutative(true,set_singleton(X),range));
 t=chain(opened(valid,word,word),proof_congruence(sets.Subset,values,proof_refl(two)));
 t=chain(t,set_insert_subset(range,X,two));
 t=chain(t,proof_congruence(boolean.And,proof_symm(opened(valid,Y,Y)),proof_refl(set_in(X,two))));
 Symbol atoms[]={unary(valid,Y),set_in(X,two)};
 t=chain(t,boolean_equation(both(atoms[0],atoms[1]),both(atoms[1],atoms[0]),2,atoms));
 return eq_introduce(t);
}

typedef struct {DefinitionState*s;unsigned kind;ThmBody expected;} MaskNative;
static Theorem mask_native_build(void*data){
 MaskNative*r=data;DefinitionState*s=r->s;Theorem t;
 static const char*const names[]={
   "color-mask-empty","color-mask-cons-zero","color-mask-cons-one",
   NULL,NULL,NULL,"color-code-head-empty","color-code-head-cons",NULL,NULL,
   "color-code-append-empty","color-code-append-cons",
   "color-mask-ports-empty","color-mask-ports-cons"};
 if(r->kind>=FC_MASK_NORMAL_EMPTY&&r->kind<=FC_MASK_NORMAL_CONCAT){
   static const char*const normal[]={"encoding-list-normal-empty",
     "encoding-list-normal-cons","encoding-list-normal-concat"};
   Symbol lhs=term(r->expected.f,r->expected.x,r->expected.y);
   t=four_color_structural_law(s,normal[r->kind-FC_MASK_NORMAL_EMPTY],lhs,r->expected.out);
 }else if(r->kind==FC_MASK_TAIL_EMPTY||r->kind==FC_MASK_TAIL_CONS){
   t=list_equation(s,r->kind==FC_MASK_TAIL_EMPTY?"list-tail-empty":"list-tail-cons",X,Y);
 }else{
   Symbol y=(r->kind==FC_MASK_APPEND_EMPTY||r->kind==FC_MASK_PORTS_EMPTY)?X:Y;
   t=named(s,names[r->kind],X,y);
 }
 Symbol lhs=term(r->expected.f,r->expected.x,r->expected.y);
 t=chain(fol_equal(lhs,get_thm(t)->out),t);
 t=chain(t,fol_equal(get_thm(t)->f,r->expected.out));
 return proof_as_application(proof_symm(t),r->expected.f,r->expected.x,r->expected.y);
}
Theorem four_color_mask_native(DefinitionState*s,unsigned kind,ThmBody expected){
 theory_require(kind<=FC_MASK_PORTS_CONS,"mask native constructor kind");
 MaskNative request={s,kind,expected};char key[80];
 snprintf(key,sizeof(key),"four-color.mask-native.%u.v1",kind);
 return lemma_require(key,expected,mask_native_build,&request);
}
