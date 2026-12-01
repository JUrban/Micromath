/* Open traces use an explicit terminal color. Their cons law is the boundary
 * between scalar scan induction and the existing cyclic color-word semantics. */
#include "internal.h"
#include "color-bits.h"
#include "color-words.h"
#include "definitions/four-color/masks.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "definitions/arithmetic.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include <string.h>

static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t){
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem use(Theorem law,Theorem fact){
 law=proof_equation(law);ThmBody d=view(get_thm(law)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,d.x));
}
static Symbol path(DefinitionState*s,Symbol w,Symbol z){return term(require_color_path_trace(s),w,z);}
static Symbol length(DefinitionState*s,Symbol w){return unary(require_list_length(s),w);}
static Symbol at(DefinitionState*s,Symbol w,Symbol i){return term(require_graph_apply(s),w,i);}
static Symbol norm(DefinitionState*s,Symbol w){return unary(require_to_list(s),w);}
static Symbol shape(DefinitionState*s){
 Symbol p=path(s,X,Y);return both(unary(require_is_list(s),p),eq_value(length(s,p),length(s,X)));
}
static Theorem shape_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_path_trace(s),graph=require_function_graph(s),p=path(s,X,Y),list=require_is_list(s);
 Theorem d=opened(op,X,Y);ThmBody body=view(get_thm(d)->f,graph);
 Theorem fn=logic_from_truth(boolean.True,proof_equation(fun_graph_function(s,body.x,body.y))),
  domain=logic_from_truth(boolean.True,proof_equation(fun_graph_domain(s,body.x,body.y))),
  number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 FolFold folded;fol_fold_begin(&folded,require_natural(s));
 number=fol_eq_rewrite_bounded(number,fol_object_congruence(logic_eq_symmetry(domain),unary(require_natural(s),context.Bvar0)),NULL);
 Theorem valid=list_from_function(s,get_thm(d)->f,fn,number);
 valid=fol_rewrite_reverse(valid,proof_diagonal_congruence(list,d));
 Theorem len=use(list_truth(s,"list-length-valid",p,Y),valid);
 len=qchain(len,under(boolean.True,proof_diagonal_congruence(require_function_domain(s),d)));
 len=qchain(len,domain);
 Theorem out=logic_close(bool_implications_conjoin(valid,len));
 out=chain(out,fol_equal(get_thm(out)->f,shape(s)));fol_fold_end(&folded);return out;
}
Theorem four_color_path_trace_shape(DefinitionState*s){
 fol_prove_unary(require_list_length(s));fol_prove_unary(require_is_list(s));
 Symbol p=shape(s);return lemma_require("four-color.path-trace-shape.v1",(ThmBody){boolean.True,p,X,Y},shape_build,s);
}
static Theorem shape_at(DefinitionState*s,Symbol w,Symbol z){return proof_equation(proof_template_instantiate(four_color_path_trace_shape(s),w,z));}
static Theorem path_length(DefinitionState*s,Symbol w,Symbol z){return exact(logic_close(logic_and_right(logic_from_truth(boolean.True,shape_at(s,w,z)))));}
static Theorem empty_build(void*data){
 DefinitionState*s=data;Symbol graph=require_function_graph(s);Theorem d=opened(require_color_path_trace(s),boolean.False,X);
 ThmBody body=view(get_thm(d)->f,graph);
 d=chain(d,proof_congruence(graph,list_equation(s,"list-length-empty",X,Y),proof_refl(body.y)));
 Theorem gd=opened(graph,boolean.False,body.y);ThmBody image=view(get_thm(gd)->f,sets.Image);
 return chain(chain(d,gd),set_image_empty(image.y));
}
Theorem four_color_path_trace_empty(DefinitionState*s){
 (void)list_equation(s,"list-length-empty",X,Y);
 return lemma_require("four-color.path-trace-empty.v1",(ThmBody){path(s,boolean.False,X),boolean.False,X,Y},empty_build,s);
}
static Theorem setlaw(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=set_theory_challenge(name);Theorem t=proof_equation(require_set_theory_theorem(s,c));
 t=chain(t,opened(definition_require(s,&c->recipe),X,Y));return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem arith(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=arithmetic_challenge(name);Theorem t=proof_equation(require_arithmetic_theorem(s,c));
 t=chain(t,opened(definition_require(s,&c->recipe),X,Y));return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem nat_next(DefinitionState*s,Symbol n,Theorem number){
 Theorem fixed=use(arith(s,"to-nat-identity",n,Y),number);
 return qchain(under(get_thm(number)->x,opened(require_natural_successor(s),n,n)),
   fol_object_congruence(fixed,unary(require_successor(s),context.Bvar0)));
}
static Theorem ordinal(DefinitionState*s,Symbol n,Theorem number){return logic_and_left(fol_rewrite(number,opened(require_natural(s),n,n)));}
static Theorem normalize_list(DefinitionState*s,Symbol w,Theorem valid){return use(list_truth(s,"to-list-identity",w,Y),valid);}
static Theorem selected(Symbol c,Symbol a,Symbol b,bool yes){
 Symbol gate=yes?c:unary(boolean.Not,c);Theorem t;
 if(yes)t=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 else {t=ite_rewrite(proof_refl(gate),proof_symm(ite_swap(c,b,a)),proof_refl(b));t=chain(chain(t,ite_same_then(gate,b,a,b)),ite_diagonal(gate,b));}
 return conditional_predicate_with_round(conditional_selection(gate,ite(c,a,b),yes?a:b,t),logic_proposition(gate));
}
static Theorem path_value(DefinitionState*s,Symbol w,Symbol z,Symbol i,Theorem member){
 Theorem d=opened(require_color_path_trace(s),w,z);ThmBody call=view(get_thm(d)->f,require_function_graph(s));
 Symbol g=get_thm(member)->x,op=require_graph_apply(s);
 Theorem t=use(fun_graph_value(s,call.x,call.y,i),member);
 t=qchain(t,under(g,fol_value(i,call.y)));
 Theorem left=chain(proof_congruence(op,d,proof_refl(i)),opened(op,get_thm(d)->f,i));
 return qchain(under(g,left),t);
}
typedef struct{DefinitionState*s;Symbol a,l,z,w,tail,left,right,n,head;Theorem size,tail_valid,tail_length,normal;} PathCons;
static Theorem cons_tail(PathCons*c,Symbol i,Theorem member){
 DefinitionState*s=c->s;Symbol g=get_thm(member)->x,si=unary(require_natural_successor(s),i);
 Theorem first=under(g,proof_congruence(require_graph_apply(s),c->normal,proof_refl(si)));
 Theorem ni=use(setlaw(s,"nat-member",c->n,i),bool_implications_conjoin(logic_from_truth(g,list_truth(s,"list-length-natural",c->l,Y)),member));
 first=qchain(first,fol_object_congruence(nat_next(s,i,ni),term(require_graph_apply(s),ctx_lift(c->w),context.Bvar0)));
 return qchain(first,use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,c->a,c->l),i),member));
}
/* At the terminal index the value is z; all other lookups have a supplied
 * checked domain fact. The out-of-domain graph value is never inspected. */
static Theorem boundary_value(PathCons*c,Symbol i,Symbol g,Theorem member_if_not_terminal){
 DefinitionState*s=c->s;Symbol p=eq_value(i,c->n),si=unary(require_natural_successor(s),i),
  old=at(s,norm(s,c->w),si),value=at(s,norm(s,c->l),i),branches[2];Theorem out[2];
 branches[0]=p;branches[1]=unary(boolean.Not,p);
 for(unsigned side=0;side<2;++side){
   Symbol h=both(g,branches[side]);Theorem fact=logic_extract(h,branches[side]),
     left=bool_implication_transitive(fact,selected(p,c->z,old,!side)),
     right=bool_implication_transitive(fact,selected(p,c->z,value,!side));
   if(side)left=qchain(left,cons_tail(c,i,fol_align_conclusion(member_if_not_terminal,set_in(i,c->n))));
   out[side]=qchain(left,logic_eq_symmetry(right));
 }
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(p))),out[0],out[1]);
}
/* Convert the end test to the tail's index without unfolding ordinal sets. */
static Theorem end_test(PathCons*c,Symbol i,Theorem number){
 DefinitionState*s=c->s;Symbol g=get_thm(number)->x,succ=require_successor(s);
 Theorem t=fol_object_congruence(nat_next(s,i,number),eq_value(context.Bvar0,ctx_lift(length(s,c->w))));
 t=qchain(t,under(g,proof_congruence(equality_axioms.Eq,proof_refl(unary(succ,i)),c->size)));
 return qchain(t,under(g,set_theory_successor_equality(s,i,c->n)));
}
static Theorem path_cons_values(Symbol k,Symbol guard,void*data){
 PathCons*c=data;DefinitionState*s=c->s;Symbol succ=require_successor(s),ns=require_natural_successor(s),xor=require_four_color_xor(s),ap=require_graph_apply(s);
 Theorem member=fol_rewrite(logic_extract(guard,set_in(k,length(s,c->left))),
   proof_congruence(sets.In,proof_refl(k),path_length(s,c->w,c->z)));
 Theorem number=use(setlaw(s,"nat-member",length(s,c->w),k),bool_implications_conjoin(
   logic_from_truth(guard,list_truth(s,"list-length-natural",c->w,Y)),member));
 Theorem cases=use(setlaw(s,"nat-cases",k,Y),number);ThmBody choices=view(get_thm(cases)->y,boolean.Or);Theorem answers[2];
 for(unsigned side=0;side<2;++side){
  Symbol g=both(guard,side?choices.y:choices.x),j=boolean.False,i=boolean.False;
  Theorem index,ni,in_tail=0,nj=0;
  if(!side){index=logic_extract(g,choices.x);ni=logic_from_truth(g,setlaw(s,"nat-zero",X,Y));}
  else {
    j=fol_witness(choices.y,true);Theorem parts=fol_exists_eliminate(logic_extract(g,choices.y));
    nj=logic_and_left(parts);index=logic_and_right(parts);i=unary(ns,j);
    Theorem shift=nat_next(s,j,nj);index=qchain(index,logic_eq_symmetry(shift));
    ni=use(setlaw(s,"nat-successor",j,Y),nj);
    ni=fol_eq_rewrite_bounded(ni,fol_object_congruence(logic_eq_symmetry(shift),unary(require_natural(s),context.Bvar0)),NULL);
    Theorem bound=fol_eq_rewrite_bounded(logic_weaken(g,member),fol_object_congruence(logic_and_right(parts),set_in(context.Bvar0,ctx_lift(length(s,c->w)))),NULL);
    bound=fol_rewrite(bound,proof_congruence(sets.In,proof_refl(unary(succ,j)),c->size));
    Theorem nn=logic_from_truth(g,list_truth(s,"list-length-natural",c->l,Y));
    Theorem order=use(setlaw(s,"ordinal-successor-comparison",j,c->n),bool_implications_conjoin(ordinal(s,j,nj),ordinal(s,c->n,nn)));
    in_tail=fol_eq_rewrite_bounded(bound,order,NULL);
  }
  Theorem input=fol_eq_rewrite_bounded(logic_weaken(g,member),fol_object_congruence(index,set_in(context.Bvar0,ctx_lift(length(s,c->w)))),NULL);
  Theorem left=qchain(fol_object_congruence(index,term(ap,ctx_lift(c->left),context.Bvar0)),path_value(s,c->w,c->z,i,input));
  Symbol current=side?at(s,norm(s,c->l),j):c->a,si=unary(ns,i),oldnext=at(s,norm(s,c->w),si),p=eq_value(i,c->n);
  Theorem first=side?cons_tail(c,j,in_tail):under(g,chain(proof_congruence(ap,c->normal,proof_refl(boolean.False)),list_equation(s,"list-cons-head",c->a,c->l)));
  left=qchain(left,fol_object_congruence(first,term(xor,context.Bvar0,ctx_lift(ite(eq_value(si,length(s,c->w)),c->z,oldnext)))));
  Theorem test=fol_object_congruence(end_test(c,i,ni),ite(context.Bvar0,ctx_lift(c->z),ctx_lift(oldnext)));
  left=qchain(left,fol_object_congruence(test,term(xor,ctx_lift(current),context.Bvar0)));
  Symbol h=both(g,unary(boolean.Not,p));Theorem nonterminal;
  if(!side){
    Theorem nz=fol_rewrite(logic_extract(h,unary(boolean.Not,p)),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(boolean.False,c->n)));
    Theorem nn=logic_from_truth(h,list_truth(s,"list-length-natural",c->l,Y));
    Theorem order=use(setlaw(s,"ordinal-zero-order",c->n,Y),ordinal(s,c->n,nn));
    nonterminal=fol_eq_rewrite_bounded(nz,logic_eq_symmetry(order),NULL);
  }else{
    nonterminal=use(list_truth(s,"list-cyclic-index",c->l,j),logic_weaken(h,in_tail));
    Theorem chosen=bool_implication_transitive(logic_extract(h,unary(boolean.Not,p)),selected(p,boolean.False,i,false));
    nonterminal=fol_eq_rewrite_bounded(nonterminal,fol_object_congruence(chosen,set_in(context.Bvar0,ctx_lift(c->n))),NULL);
  }
  left=qchain(left,fol_object_congruence(boundary_value(c,i,g,nonterminal),term(xor,ctx_lift(current),context.Bvar0)));
  Theorem right;
  if(!side){
    Theorem change=ite_rewrite(eq_symmetric_values(boolean.False,c->n),proof_refl(c->z),proof_refl(at(s,norm(s,c->l),boolean.False)));
    change=chain(change,proof_symm(opened(require_list_head_or(s),c->l,c->z)));
    left=qchain(left,under(g,proof_congruence(xor,proof_refl(c->a),change)));
    right=under(g,list_equation(s,"list-cons-head",c->head,c->tail));
  }else{
    left=qchain(left,logic_eq_symmetry(path_value(s,c->l,c->z,j,in_tail)));
    Theorem tailbound=fol_rewrite_reverse(in_tail,proof_congruence(sets.In,proof_refl(j),c->tail_length));
    right=fol_object_congruence(nat_next(s,j,nj),term(ap,ctx_lift(c->right),context.Bvar0));
    right=qchain(right,use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,c->head,c->tail),j),tailbound));
    right=qchain(right,fol_object_congruence(normalize_list(s,c->tail,logic_weaken(g,c->tail_valid)),term(ap,context.Bvar0,ctx_lift(j))));
  }
  right=qchain(fol_object_congruence(index,term(ap,ctx_lift(c->right),context.Bvar0)),right);
  answers[side]=qchain(left,logic_eq_symmetry(right));
 }
 return logic_or_cases(cases,answers[0],answers[1]);
}
static Symbol cons_rhs(DefinitionState*s){
 Symbol head=term(require_four_color_xor(s),boolean.P0,term(require_list_head_or(s),boolean.P1,Y));
 return term(require_list_cons(s),head,path(s,boolean.P1,Y));
}
static Theorem cons_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_path_trace(s),cons=require_list_cons(s),len=require_list_length(s),ns=require_natural_successor(s);
 PathCons c={.s=s,.a=boolean.P0,.l=boolean.P1,.z=Y};c.w=term(cons,c.a,c.l);c.n=length(s,c.l);
 c.tail=path(s,c.l,c.z);c.left=path(s,c.w,c.z);c.right=cons_rhs(s);c.head=view(c.right,cons).x;
 const char*lists[]={"list-cons-valid","list-cons-length","list-cons-head","list-cons-tail-value","list-length-natural","to-list-identity","list-cyclic-index"};
 for(size_t i=0;i<sizeof lists/sizeof*lists;++i)(void)list_truth(s,lists[i],X,Y);
 const char*setsNeeded[]={"nat-zero","nat-member","nat-cases","nat-successor","ordinal-successor-comparison","ordinal-zero-order"};
 for(size_t i=0;i<sizeof setsNeeded/sizeof*setsNeeded;++i)(void)setlaw(s,setsNeeded[i],X,Y);
 (void)set_theory_successor_equality(s,X,Y);(void)four_color_path_trace_shape(s);(void)arith(s,"to-nat-identity",X,Y);
 (void)fun_graph_value(s,X,Y,X);(void)fun_extensionality(X,Y);
 FolOperator ops[]={{op,0,2},{cons,0,2},{len,0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},
  {require_list_head_or(s),0,2},{require_four_color_xor(s),0,2},{require_natural(s),0,1},{require_successor(s),0,1},{ns,0,1},{require_to_nat(s),0,1}};
 FolFold folds[11];fol_operators_begin(folds,11,ops);
 c.normal=exact(logic_close(normalize_list(s,c.w,logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",c.a,c.l)))));
 Theorem next=exact(logic_close(nat_next(s,c.n,logic_from_truth(boolean.True,list_truth(s,"list-length-natural",c.l,Y)))));
 c.size=chain(list_equation(s,"list-cons-length",c.a,c.l),next);
 Theorem va=logic_and_left(logic_from_truth(boolean.True,shape_at(s,c.w,c.z)));
 c.tail_valid=logic_and_left(logic_from_truth(boolean.True,shape_at(s,c.l,c.z)));c.tail_length=path_length(s,c.l,c.z);
 Theorem vb=logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",c.head,c.tail));
 Theorem leftlen=chain(path_length(s,c.w,c.z),c.size),rightlen=chain(list_equation(s,"list-cons-length",c.head,c.tail),proof_diagonal_congruence(ns,c.tail_length));rightlen=chain(rightlen,next);
 Theorem result=list_extensionality(s,c.left,c.right,va,vb,under(boolean.True,chain(leftlen,proof_symm(rightlen))),path_cons_values,&c);
 result=exact(logic_close(result));fol_operators_end(folds,11);return result;
}
Theorem four_color_path_trace_cons(DefinitionState*s){
 Symbol w=term(require_list_cons(s),boolean.P0,boolean.P1);
 return lemma_require("four-color.path-trace-cons.v1",(ThmBody){path(s,w,Y),cons_rhs(s),X,Y},cons_build,s);
}
static Theorem color_law(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=four_color_finitary_challenge(name);Theorem t=proof_equation(require_four_color_finitary_theorem(s,c));
 t=chain(t,opened(definition_require(s,&c->recipe),X,Y));return proof_equation(proof_template_instantiate(t,a,b));
}
typedef struct{DefinitionState*s;Symbol word,head,left,right;Theorem color_identity,list_identity,trace_definition;} CyclicValues;
static Theorem cyclic_values(Symbol k,Symbol g,void*data){
 CyclicValues*c=data;DefinitionState*s=c->s;Symbol n=length(s,c->word),ap=require_graph_apply(s),xor=require_four_color_xor(s),ns=require_natural_successor(s),
   zero=eq_value(n,boolean.False),h=both(g,zero);
 Theorem member=fol_rewrite(logic_extract(g,set_in(k,length(s,c->left))),proof_congruence(sets.In,proof_refl(k),path_length(s,c->word,c->head)));
 Theorem impossible=fol_eq_rewrite_bounded(logic_weaken(h,member),fol_object_congruence(logic_extract(h,zero),set_in(ctx_lift(k),context.Bvar0)),NULL);
 impossible=fol_rewrite(impossible,set_empty(k));
 Theorem nonempty=logic_curry(impossible);Symbol falseImpl=term(boolean.Impl,zero,boolean.False);
 nonempty=fol_rewrite(nonempty,boolean_equation(falseImpl,unary(boolean.Not,zero),1,&zero));
 Theorem head=qchain(under(g,opened(require_list_head_or(s),c->word,boolean.False)),
   bool_implication_transitive(nonempty,selected(zero,boolean.False,at(s,norm(s,c->word),boolean.False),false)));
 Symbol i=unary(ns,k),test=eq_value(i,n),w=norm(s,c->word),first=at(s,w,k);
 Theorem left=path_value(s,c->word,c->head,k,member);
 left=qchain(left,fol_object_congruence(head,term(xor,ctx_lift(first),ite(ctx_lift(test),context.Bvar0,ctx_lift(at(s,w,i))))));
 Theorem propagation=fol_ite_argument(ap,test,boolean.False,i,w,true);
 left=qchain(left,under(g,proof_congruence(xor,proof_refl(first),proof_symm(propagation))));
 Symbol index=ite(test,boolean.False,i),form=term(xor,term(ap,context.Bvar0,ctx_lift(k)),term(ap,context.Bvar0,ctx_lift(index)));
 left=qchain(left,fol_object_congruence(logic_weaken(g,c->list_identity),form));
 ThmBody call=view(get_thm(c->trace_definition)->f,require_function_graph(s));
 Theorem bound=fol_eq_rewrite_bounded(member,fol_object_congruence(logic_eq_symmetry(logic_weaken(g,c->color_identity)),set_in(ctx_lift(k),unary(require_list_length(s),context.Bvar0))),NULL);
 Theorem right=use(fun_graph_value(s,call.x,call.y,k),bound);
 right=qchain(right,under(g,fol_value(k,call.y)));
 Theorem start=chain(proof_congruence(ap,c->trace_definition,proof_refl(k)),opened(ap,get_thm(c->trace_definition)->f,k));
 right=qchain(under(g,start),right);
 Symbol rawbody=term(xor,term(ap,context.Bvar0,ctx_lift(k)),
    term(ap,context.Bvar0,ite(eq_value(ctx_lift(i),unary(require_list_length(s),context.Bvar0)),boolean.False,ctx_lift(i))));
 right=qchain(right,fol_object_congruence(logic_weaken(g,c->color_identity),rawbody));
 return qchain(left,logic_eq_symmetry(right));
}
static Symbol cyclic_statement(DefinitionState*s){
 Symbol g=unary(require_is_color_word(s),X),head=term(require_list_head_or(s),X,boolean.False);
 return term(boolean.Impl,g,eq_value(path(s,X,head),unary(require_color_trace(s),X)));
}
static Theorem cyclic_build(void*data){
 DefinitionState*s=data;Symbol word=require_is_color_word(s),trace=require_color_trace(s),graph=require_function_graph(s),len=require_list_length(s),normal=require_to_color_word(s),g=unary(word,X);
 (void)four_color_path_trace_shape(s);(void)color_law(s,"to-color-word-identity",X,Y);
 (void)list_truth(s,"list-length-valid",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
 Theorem d=opened(trace,X,X);ThmBody call=view(get_thm(d)->f,graph);
 (void)fun_graph_function(s,call.x,call.y);(void)fun_graph_domain(s,call.x,call.y);(void)fun_graph_value(s,X,Y,X);(void)fun_extensionality(X,Y);
 (void)list_truth(s,"list-length-natural",unary(normal,X),Y);
 FolOperator ops[]={{require_color_path_trace(s),0,2},{trace,0,1},{normal,0,1},{word,0,1},{len,0,1},{require_to_list(s),0,1},
  {require_graph_apply(s),0,2},{require_list_head_or(s),0,2},{require_four_color_xor(s),0,2},{require_natural(s),0,1},{require_natural_successor(s),0,1}};
 FolFold folds[11];fol_operators_begin(folds,11,ops);
 CyclicValues c={.s=s,.word=X,.head=term(require_list_head_or(s),X,boolean.False),.right=unary(trace,X),.trace_definition=d};c.left=path(s,X,c.head);
 c.color_identity=use(color_law(s,"to-color-word-identity",X,Y),logic_assume(g));
 Theorem islist=logic_and_left(fol_rewrite(logic_assume(g),opened(word,X,X)));
 c.list_identity=normalize_list(s,X,islist);
 Theorem fn=logic_from_truth(g,proof_equation(fun_graph_function(s,call.x,call.y))),dom=logic_from_truth(g,proof_equation(fun_graph_domain(s,call.x,call.y))),
   number=logic_from_truth(g,list_truth(s,"list-length-natural",unary(normal,X),Y));
 number=fol_eq_rewrite_bounded(number,fol_object_congruence(logic_eq_symmetry(dom),unary(require_natural(s),context.Bvar0)),NULL);
 Theorem vb=list_from_function(s,get_thm(d)->f,fn,number);vb=fol_rewrite_reverse(vb,proof_diagonal_congruence(require_is_list(s),d));
 Theorem rightlen=use(list_truth(s,"list-length-valid",c.right,Y),vb);
 rightlen=qchain(rightlen,under(g,proof_diagonal_congruence(require_function_domain(s),d)));rightlen=qchain(rightlen,dom);
 rightlen=qchain(rightlen,fol_object_congruence(c.color_identity,unary(len,context.Bvar0)));
 Theorem lengths=qchain(under(g,path_length(s,X,c.head)),logic_eq_symmetry(rightlen));
 Theorem va=logic_and_left(logic_from_truth(g,shape_at(s,X,c.head)));
 Theorem result=proof_equation(list_extensionality(s,c.left,c.right,va,vb,lengths,cyclic_values,&c));
 fol_operators_end(folds,11);return result;
}
Theorem four_color_path_trace_cyclic(DefinitionState*s){
 fol_prove_unary(require_is_color_word(s));fol_prove_unary(require_color_trace(s));fol_prove_unary(require_list_length(s));
 return lemma_require("four-color.path-trace-cyclic.v1",(ThmBody){boolean.True,cyclic_statement(s),X,Y},cyclic_build,s);
}

static Symbol cons_word(DefinitionState *s,Symbol a,Symbol w){return term(require_list_cons(s),a,w);}
static Symbol incoming(DefinitionState *s,Symbol w,Symbol before){return term(require_color_incoming_from(s),w,before);}

static Theorem list_shape_from_graph(DefinitionState *s,Symbol source,Theorem definition,Symbol g){
  Symbol graph=require_function_graph(s),isList=require_is_list(s),len=require_list_length(s);
  ThmBody body=view(get_thm(definition)->f,graph);
  Theorem typed=logic_from_truth(g,list_truth(s,"list-length-natural",source,Y));
  Theorem shape=use(list_truth(s,"list-graph-shape",body.x,body.y),typed);
  Symbol described=view(view(get_thm(shape)->y,boolean.And).x,isList).x;
  if(described!=get_thm(definition)->f)
    definition=chain(definition,opened(graph,body.x,body.y));
  Theorem a=proof_diagonal_congruence(isList,definition);
  Theorem b=proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(len,definition),proof_refl(body.x));
  return fol_rewrite_reverse(shape,proof_congruence(boolean.And,a,b));
}

static Theorem incoming_shape(DefinitionState *s){
  Symbol op=require_color_incoming_from(s);
  return list_shape_from_graph(s,X,opened(op,X,Y),boolean.True);
}

static Theorem incoming_on_empty(DefinitionState *s,Symbol w,Symbol before,Theorem lengthZero){
  Symbol from=incoming(s,w,before),g=get_thm(lengthZero)->x,len=require_list_length(s);
  Theorem shape=logic_from_truth(g,color_law(s,"color-incoming-from-shape",w,before));
  Theorem zero=qchain(logic_and_right(shape),lengthZero);
  Theorem empty=list_empty_from_length(s,from,fol_align_conclusion(zero,eq_value(unary(len,from),boolean.False)));
  return qchain(logic_eq_symmetry(normalize_list(s,from,logic_and_left(shape))),empty);
}

static Theorem incoming_empty(DefinitionState *s){
  return incoming_on_empty(s,boolean.False,X,under(boolean.True,list_equation(s,"list-length-empty",Y,X)));
}

/* Rewrite only the source values of a bounded prefix graph. */
static Theorem prefix_source(DefinitionState *s,Theorem sourceEq,Theorem lenEq){
  Symbol atOp=require_graph_apply(s),graph=require_function_graph(s);
  Theorem value=proof_congruence(atOp,proof_diagonal_congruence(context.Lift,sourceEq),proof_refl(context.Bvar0));
  return proof_congruence(graph,lenEq,value);
}

static Theorem incoming_cons(DefinitionState *s){
  Symbol a=boolean.P0,t=boolean.P1,z=boolean.False,n=length(s,t),g=boolean.True;
  Symbol w=cons_word(s,a,t),p=path(s,w,z),d=term(require_four_color_xor(s),Y,a),out=incoming(s,w,Y);
  Symbol op=require_color_incoming_from(s),succ=require_successor(s);
  Theorem x=proof_equation(proof_template_instantiate(four_color_path_trace_cons(s),term(boolean.Pair,Y,w),z));
  Theorem selectedHead=list_equation(s,"list-head-or-cons",X,z);
  Theorem diff=proof_congruence(require_four_color_xor(s),proof_refl(Y),selectedHead);
  x=chain(x,proof_congruence(require_list_cons(s),diff,proof_refl(p)));
  Theorem nn=logic_from_truth(g,list_truth(s,"list-length-natural",t,Y));
  Theorem lengthEq=chain(list_equation(s,"list-cons-length",a,t),exact(logic_close(nat_next(s,n,nn))));
  Theorem from=chain(opened(op,w,Y),prefix_source(s,x,lengthEq));

  Theorem decompose=opened(succ,n,n);
  Theorem inclusion=logic_from_truth(g,proof_equation(set_union_inclusion(n,set_singleton(n),false)));
  inclusion=fol_rewrite_reverse(inclusion,proof_congruence(sets.Subset,proof_refl(n),decompose));
  Theorem pLength=chain(path_length(s,w,z),lengthEq);
  inclusion=fol_rewrite_reverse(inclusion,proof_congruence(sets.Subset,proof_refl(n),pLength));
  Theorem args=term(boolean.Pair,d,p);
  Theorem prefix=use(list_truth(s,"list-prefix-graph-cons",args,n),bool_implications_conjoin(nn,inclusion));

  Symbol cat=cons_word(s,d,p);
  Theorem consNormal=normalize_list(s,cat,logic_from_truth(g,list_truth(s,"list-cons-valid",d,p)));
  Theorem inGraph=prefix_source(s,exact(logic_close(logic_eq_symmetry(consNormal))),proof_refl(unary(succ,n)));
  from=chain(from,inGraph);
  Theorem pNormal=normalize_list(s,p,logic_and_left(logic_from_truth(g,shape_at(s,w,z))));
  Theorem inner=chain(opened(op,t,a),prefix_source(s,proof_symm(exact(logic_close(pNormal))),proof_refl(n)));
  Theorem finish=proof_congruence(require_list_cons(s),proof_refl(d),proof_symm(inner));
  Theorem total=chain(chain(from,exact(logic_close(prefix))),finish);
  return fol_align_conclusion(under(g,total),eq_value(out,cons_word(s,d,incoming(s,t,a))));
}

static Theorem incoming_value(DefinitionState *s,Symbol w,Symbol before,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x,ap=require_graph_apply(s),graph=require_function_graph(s);
  Theorem d=opened(require_color_incoming_from(s),w,before);
  ThmBody call=view(get_thm(d)->f,graph);
  Theorem facts=use(fun_graph_value(s,call.x,call.y,i),member);
  Theorem termValue=under(g,fol_value(i,call.y));
  Theorem left=chain(proof_congruence(ap,d,proof_refl(i)),opened(ap,get_thm(d)->f,i));
  return qchain(qchain(under(g,left),facts),termValue);
}

static Theorem path_prefix_step(DefinitionState *s,Symbol w,Symbol before,Symbol g){
  Symbol z=boolean.False,a=term(require_list_head_or(s),w,z),result=cons_word(s,term(require_four_color_xor(s),before,a),path(s,w,z));
  Theorem t=proof_template_instantiate(four_color_path_trace_cons(s),term(boolean.Pair,before,w),z);
  return fol_align_conclusion(under(g,t),eq_value(path(s,cons_word(s,before,w),z),result));
}

static Theorem select_last(DefinitionState *s,Symbol w,Symbol otherwise,Theorem nonempty){
  Symbol g=get_thm(nonempty)->x;
  Theorem d=opened(require_list_last_or(s),w,otherwise);
  ThmBody raw=view(get_thm(d)->f,conditional.Ite),values=view(raw.y,boolean.Pair);
  Theorem negative=fol_align_conclusion(nonempty,unary(boolean.Not,raw.x));
  Theorem pick=bool_implication_transitive(negative,selected(raw.x,values.x,values.y,false));
  return qchain(under(g,d),pick);
}

static Theorem incoming_last(DefinitionState *s){
  Symbol z=boolean.False,g=boolean.True,test=eq_value(length(s,X),z),negative=unary(boolean.Not,test);
  Symbol yes=both(g,test),no=both(g,negative),last=require_list_last_or(s),op=require_color_incoming_trace(s);
  Symbol a=term(last,X,Y),b=term(last,X,z);
  Theorem zero=logic_and_right(logic_assume(yes)),some=logic_and_right(logic_assume(no));
  Theorem first=qchain(incoming_on_empty(s,X,a,zero),logic_eq_symmetry(incoming_on_empty(s,X,b,zero)));
  Theorem eq=qchain(select_last(s,X,Y,some),logic_eq_symmetry(select_last(s,X,z,some)));
  Theorem second=fol_object_congruence(eq,incoming(s,ctx_lift(X),context.Bvar0));
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
  Theorem result=logic_or_cases(cases,fol_align_conclusion(first,eq_value(incoming(s,X,a),incoming(s,X,b))),
    fol_align_conclusion(second,eq_value(incoming(s,X,a),incoming(s,X,b))));
  return qchain(result,under(g,proof_symm(opened(op,X,X))));
}

typedef struct {
  DefinitionState *s;
  Symbol w,from,left,right,previous,head,n;
  Theorem fromShape,leftLength;
} IncomingCycle;

static Theorem incoming_cycle_at(Symbol i,Symbol g,void *data){
  IncomingCycle *v=data;
  DefinitionState *s=v->s;
  Symbol w=v->w,z=boolean.False,n=v->n,next=require_natural_successor(s),
    xor=require_four_color_xor(s),u=unary(next,i),test=eq_value(u,n);
  Theorem bound=logic_extract(g,set_in(i,length(s,v->left)));
  Theorem source=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_weaken(g,v->leftLength),
    set_in(ctx_lift(i),context.Bvar0)),NULL);
  Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",w,Y));
  Theorem ni=use(setlaw(s,"nat-member",n,i),bool_implications_conjoin(natural,source));
  Theorem successor=nat_next(s,i,ni);
  Symbol incomingIndex=ite(eq_value(u,length(s,v->from)),z,u);
  Theorem fromShape=logic_weaken(g,v->fromShape),size=logic_and_right(fromShape);
  Theorem onFrom=fol_eq_rewrite_bounded(source,fol_object_congruence(logic_eq_symmetry(size),set_in(ctx_lift(i),context.Bvar0)),NULL);
  Theorem rotated=use(color_law(s,"ring-rotate-at",v->from,i),onFrom);
  Theorem index=fol_object_congruence(size,ite(eq_value(ctx_lift(u),context.Bvar0),z,ctx_lift(u)));
  Theorem normal=normalize_list(s,v->from,logic_and_left(fromShape));
  rotated=qchain(rotated,fol_object_congruence(normal,at(s,context.Bvar0,ctx_lift(incomingIndex))));
  rotated=qchain(rotated,fol_object_congruence(index,at(s,ctx_lift(v->from),context.Bvar0)));
  Theorem bounded=use(list_truth(s,"list-cyclic-index",w,i),source);
  Theorem split=logic_from_truth(g,proof_symm(bool_or_complement(test))),answers[2];
  Symbol a=at(s,norm(s,w),i),tail=path(s,w,z),firstDiff=term(xor,v->previous,v->head),full=cons_word(s,firstDiff,tail);
  Theorem prefixEq=path_prefix_step(s,w,v->previous,g);
  Theorem proper=set_member_nonempty(n,i,source);
  for(unsigned j=0;j<2;++j){
    bool wrap=j==0;
    Symbol guard=both(g,wrap?test:unary(boolean.Not,test)),k=wrap?z:u;
    Theorem caseFact=logic_and_right(logic_assume(guard));
    Theorem choose=bool_implication_transitive(caseFact,selected(test,z,u,wrap));
    Theorem localBound=fol_eq_rewrite_bounded(logic_weaken(guard,bounded),
      fol_object_congruence(choose,set_in(context.Bvar0,ctx_lift(n))),NULL);
    Theorem left=qchain(logic_weaken(guard,rotated),fol_object_congruence(choose,at(s,ctx_lift(v->from),context.Bvar0)));
    left=qchain(left,incoming_value(s,w,v->previous,k,localBound));
    left=qchain(left,fol_object_congruence(logic_weaken(guard,prefixEq),at(s,context.Bvar0,ctx_lift(k))));
    Theorem right=path_value(s,w,v->head,i,logic_weaken(guard,source));
    Symbol end=at(s,norm(s,w),u),raw=ite(test,v->head,end);
    Theorem selectEnd=bool_implication_transitive(caseFact,selected(test,v->head,end,wrap));
    right=fol_align_conclusion(right,eq_value(at(s,v->right,i),term(xor,a,raw)));
    right=qchain(right,fol_object_congruence(selectEnd,term(xor,ctx_lift(a),context.Bvar0)));
    if(wrap){
      left=qchain(left,under(guard,list_equation(s,"list-cons-head",firstDiff,tail)));
      Theorem last=select_last(s,w,z,logic_weaken(guard,proper));
      Theorem nEq=logic_eq_symmetry(qchain(logic_eq_symmetry(logic_weaken(guard,successor)),caseFact));
      Theorem previous=fol_object_congruence(nEq,set_bigunion(context.Bvar0));
      previous=qchain(previous,use(setlaw(s,"nat-successor-union",i,Y),logic_weaken(guard,ni)));
      last=qchain(last,fol_object_congruence(previous,at(s,ctx_lift(norm(s,w)),context.Bvar0)));
      left=qchain(left,fol_object_congruence(last,term(xor,context.Bvar0,ctx_lift(v->head))));
    }else{
      Theorem indexEq=fol_object_congruence(logic_weaken(guard,successor),at(s,ctx_lift(full),context.Bvar0));
      left=qchain(left,indexEq);
      Theorem tBound=fol_rewrite_reverse(logic_weaken(guard,source),proof_congruence(sets.In,proof_refl(i),path_length(s,w,z)));
      Theorem law=list_truth(s,"list-cons-tail-value",term(boolean.Pair,firstDiff,tail),i);
      left=qchain(left,use(law,tBound));
      Theorem tNormal=normalize_list(s,tail,logic_and_left(logic_from_truth(guard,shape_at(s,w,z))));
      left=qchain(left,fol_object_congruence(tNormal,at(s,context.Bvar0,ctx_lift(i))));
      Theorem value=path_value(s,w,z,i,logic_weaken(guard,source));
      Theorem zeroThen=bool_implication_transitive(caseFact,selected(test,z,end,false));
      value=qchain(value,fol_object_congruence(zeroThen,term(xor,ctx_lift(a),context.Bvar0)));
      left=qchain(left,value);
    }
    answers[j]=qchain(left,logic_eq_symmetry(right));
  }
  return logic_or_cases(split,answers[0],answers[1]);
}

static Theorem incoming_forward(DefinitionState *s,Symbol guard){
  Symbol z=boolean.False,trace=require_color_trace(s),op=require_color_incoming_trace(s),rotate=require_list_rotate_once(s);
  Symbol before=term(require_list_last_or(s),X,z),head=term(require_list_head_or(s),X,z);
  Symbol from=incoming(s,X,before),left=unary(rotate,from),right=path(s,X,head);
  IncomingCycle v={.s=s,.w=X,.from=from,.left=left,.right=right,.previous=before,.head=head,.n=length(s,X)};
  v.fromShape=logic_from_truth(guard,color_law(s,"color-incoming-from-shape",X,before));
  Theorem leftShape=logic_from_truth(guard,color_law(s,"ring-rotate-shape",from,Y));
  v.leftLength=qchain(logic_and_right(leftShape),logic_and_right(v.fromShape));
  Theorem rightShape=logic_from_truth(guard,shape_at(s,X,head));
  Theorem lengths=qchain(v.leftLength,logic_eq_symmetry(logic_and_right(rightShape)));
  Theorem same=list_extensionality(s,left,right,logic_and_left(leftShape),logic_and_left(rightShape),lengths,incoming_cycle_at,&v);
  same=qchain(same,use(color_law(s,"color-path-trace-cyclic",X,Y),logic_assume(guard)));
  Theorem definition=proof_diagonal_congruence(rotate,opened(op,X,X));
  return fol_align_conclusion(qchain(under(guard,definition),same),eq_value(unary(rotate,unary(op,X)),unary(trace,X)));
}

Theorem four_color_incoming_trace(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool shape=!strcmp(name,"color-incoming-from-shape"),empty=!strcmp(name,"color-incoming-from-empty");
  bool cons=!strcmp(name,"color-incoming-from-cons"),forward=!strcmp(name,"color-incoming-trace-forward");
  bool last=!strcmp(name,"color-incoming-from-last");
  theory_require(shape||empty||cons||forward||last,"unknown incoming trace law");
  (void)list_truth(s,"list-length-natural",X,Y);
  if(shape)(void)list_truth(s,"list-graph-shape",X,Y);
  if(empty||last){
    (void)color_law(s,"color-incoming-from-shape",X,Y);
    (void)list_truth(s,"list-length-empty",X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
  }
  if(cons||forward){
    const char *laws[]={"list-cons-valid","list-cons-length","list-cons-head","list-cons-tail-value",
      "to-list-identity","list-head-or-cons","list-prefix-graph-cons","list-cyclic-index"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
    (void)arith(s,"to-nat-identity",X,Y);
    (void)four_color_path_trace_shape(s);
    (void)four_color_path_trace_cons(s);
    (void)fun_graph_value(s,X,Y,X);
  }
  if(forward){
    const char *laws[]={"color-incoming-from-shape","ring-rotate-shape","ring-rotate-at","color-path-trace-cyclic"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)color_law(s,laws[i],X,Y);
    (void)setlaw(s,"nat-member",X,Y);
    (void)setlaw(s,"nat-successor-union",X,Y);
  }
  FolOperator ops[]={{require_color_incoming_from(s),0,2},{require_color_incoming_trace(s),0,1},
    {require_color_path_trace(s),0,2},{require_color_trace(s),0,1},{require_list_rotate_once(s),0,1},
    {require_list_cons(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_graph_apply(s),0,2},{require_list_head_or(s),0,2},{require_list_last_or(s),0,2},
    {require_four_color_xor(s),0,2},{require_natural(s),0,1},{require_successor(s),0,1},
    {require_natural_successor(s),0,1},{require_to_nat(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol formula=get_thm(opened(target,X,Y))->f;
  Theorem result;
  if(shape)result=incoming_shape(s);
  else if(empty)result=incoming_empty(s);
  else if(cons)result=incoming_cons(s);
  else if(last)result=incoming_last(s);
  else{
    ThmBody h=view(formula,boolean.Impl);
    result=incoming_forward(s,h.x);
  }
  if(!forward)result=logic_close(result);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

#include "trace-xor-telescope.inc"
