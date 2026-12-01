#include "internal.h"
#include "interpreter-laws.h"
#include "color-bits.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "definitions/lists.h"
#include "prover/core/lemma-store.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"

static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}

/* A fixed, global simulation, not a case analysis over concrete graph rows.
 * Coordinates retain their raw Boolean coefficient. */
typedef struct {
 DefinitionState*s;Symbol c,h,m,ne,tail,w[4],d[4],ce[4],he[3],result[4],left,right;
} Simulation;
static Symbol disj(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Theorem known(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem same(Symbol g,Symbol v){return logic_from_truth(g,proof_equation(eq_reflexive(v)));}
static ThmBody endpoints(Theorem t){return view(get_thm(t)->y,equality_axioms.Eq);}

/* Change a known proposition into its object equality to 0/1. */
static Theorem proposition_value(Theorem fact,Symbol atom,bool yes){
 Symbol g=get_thm(fact)->x,t=boolean.True,f=boolean.False;
 Theorem forward,backward;
 if(yes){
  forward=logic_from_truth(g,boolean_tautology(term(boolean.Impl,atom,t),1,&atom));
  backward=logic_rewrite(fact,boolean_equation(atom,term(boolean.Impl,t,atom),1,&atom));
 }else{
  forward=logic_rewrite(fact,boolean_equation(unary(boolean.Not,atom),term(boolean.Impl,atom,f),1,&atom));
  backward=logic_from_truth(g,boolean_tautology(term(boolean.Impl,f,atom),1,&atom));
 }
 return logic_equivalence(forward,backward);
}
static Theorem indicator(Symbol g,Theorem value,Symbol digit,Theorem table){
 Theorem t=logic_eq_argument(equality_axioms.Eq,value,digit,false);
 return logic_eq_transitive(t,known(g,table));
}
static Theorem binary(Symbol f,Theorem a,Theorem b){
 Symbol x=endpoints(a).y,y=endpoints(b).y,target=term(f,x,y);Theorem t=logic_eq_congruence(f,a,b);
 if(f==boolean.And){if(x==boolean.False||y==boolean.False)target=boolean.False;else if(x==boolean.True)target=y;else if(y==boolean.True)target=x;}
 else if(f==boolean.Or){if(x==boolean.True||y==boolean.True)target=boolean.True;else if(x==boolean.False)target=y;else if(y==boolean.False)target=x;}
 if(target!=endpoints(t).y){Symbol atoms[]={x,y};t=logic_eq_transitive(t,known(get_thm(t)->x,boolean_equation(endpoints(t).y,target,2,atoms)));}
 return t;
}
static Theorem pack(Theorem v[4]){
 Theorem a=logic_eq_congruence(boolean.Pair,v[0],v[1]),b=logic_eq_congruence(boolean.Pair,v[2],v[3]);
 return logic_eq_congruence(boolean.Pair,a,b);
}
static Theorem case_equation(Simulation*p,Symbol g,int ci,int hi){
 DefinitionState*s=p->s;Theorem cs[4],hs[3],out[4];Symbol valid=disj(p->he[0],disj(p->he[1],p->he[2]));
 if(hi<0){
  Theorem absent=logic_extract(g,unary(boolean.Not,valid));
  for(unsigned j=0;j<3;++j){
   Symbol consequence=unary(boolean.Not,p->he[j]),imp=term(boolean.Impl,unary(boolean.Not,valid),consequence);
   Theorem no=logic_apply(logic_from_truth(g,proof_equation(boolean_tautology(imp,3,p->he))),absent);
   hs[j]=proposition_value(no,p->he[j],false);
  }
  for(unsigned i=0;i<4;++i)cs[i]=same(g,p->ce[i]);
 }else{
  Theorem color=logic_extract(g,p->ce[ci]),head=logic_extract(g,p->he[hi-1]);
  for(unsigned i=0;i<4;++i)cs[i]=indicator(g,color,p->d[i],four_color_digit_equal(s,ci,i));
  for(unsigned j=0;j<3;++j)hs[j]=indicator(g,head,p->d[j+1],four_color_digit_equal(s,hi,j+1));
  Symbol xo=require_four_color_xor(s),norm=require_to_four_color(s);
  Theorem next=logic_eq_congruence(xo,color,head);
  next=logic_eq_transitive(next,known(g,four_color_xor_digit(s,ci,hi)));
  next=logic_eq_congruence(norm,next,next);
  next=logic_eq_transitive(next,known(g,four_color_clamp_digit(s,ci^hi)));
  for(unsigned i=0;i<4;++i)out[i]=indicator(g,next,p->d[i],four_color_digit_equal(s,ci^hi,i));
 }
 Theorem weights[4];for(unsigned i=0;i<4;++i)weights[i]=binary(boolean.And,cs[i],same(g,p->w[i]));
 Theorem weight=binary(boolean.Or,weights[0],binary(boolean.Or,weights[1],binary(boolean.Or,weights[2],weights[3])));
 Theorem acceptable=binary(boolean.And,same(g,p->ne),binary(boolean.Or,hs[0],binary(boolean.Or,hs[1],hs[2])));
 Theorem coeff=binary(boolean.And,acceptable,binary(boolean.And,weight,same(g,p->m))),coords[4];
 for(unsigned i=0;i<4;++i){
  Theorem terms[3];for(unsigned j=1;j<4;++j){unsigned k=i^j;
   Theorem sel=binary(boolean.And,same(g,p->ne),hs[j-1]),v=binary(boolean.And,same(g,p->m),cs[k]);
   terms[j-1]=binary(boolean.And,sel,binary(boolean.And,same(g,p->w[k]),v));
  }
  Theorem l=binary(boolean.Or,terms[0],binary(boolean.Or,terms[1],terms[2]));
  Theorem r=binary(boolean.And,coeff,hi<0?same(g,p->result[i]):out[i]);
  Symbol atoms[]={p->ne,p->w[0],p->w[1],p->w[2],p->w[3],p->m};
  Theorem middle=boolean_equation(endpoints(l).y,endpoints(r).y,6,atoms);
  coords[i]=logic_eq_transitive(logic_eq_transitive(l,known(g,middle)),logic_eq_symmetry(r));
 }
 return logic_eq_congruence(boolean.Pair,same(g,p->tail),pack(coords));
}
static Theorem color_cases(Simulation*p,Symbol g,int hi){
 Theorem all=four_color_cases(p->s,unary(boolean.P0,unary(boolean.P1,Y)));
 Symbol shape=disj(disj(p->ce[0],p->ce[1]),disj(p->ce[2],p->ce[3]));
 all=proof_trans(all,fol_equal(get_thm(all)->f,shape));Theorem halves[2];
 for(unsigned k=0;k<2;++k){Symbol part=disj(p->ce[2*k],p->ce[2*k+1]),h=both(g,part);Theorem branches[2];
  for(unsigned j=0;j<2;++j)branches[j]=case_equation(p,both(h,p->ce[2*k+j]),2*k+j,hi);
  halves[k]=logic_or_cases(logic_and_right(logic_assume(h)),branches[0],branches[1]);
 }
 return logic_or_cases(logic_from_truth(g,all),halves[0],halves[1]);
}
/* Older compiled scans use successor(1), whereas semantic colors use the
 * named set two. Transport these three selectors once, without unfolding
 * either numeral inside every coordinate comparison. */
static Theorem scan_digits(Simulation*p){
 Theorem digit[3]={proof_refl(boolean.True),arithmetic_successor_one(p->s),0},sel[3],coords[4];
 digit[2]=proof_diagonal_congruence(require_successor(p->s),digit[1]);
 for(unsigned j=0;j<3;++j)sel[j]=proof_congruence(boolean.And,proof_refl(p->ne),proof_congruence(equality_axioms.Eq,proof_refl(p->h),digit[j]));
 for(unsigned i=0;i<4;++i){Theorem row[3];for(unsigned j=1;j<4;++j){unsigned k=i^j;Symbol value=both(p->w[k],both(p->m,p->ce[k]));row[j-1]=proof_congruence(boolean.And,sel[j-1],proof_refl(value));}
  coords[i]=proof_congruence(boolean.Or,row[0],proof_congruence(boolean.Or,row[1],row[2]));}
 Theorem a=proof_congruence(boolean.Pair,coords[0],coords[1]),b=proof_congruence(boolean.Pair,coords[2],coords[3]);
 return proof_congruence(boolean.Pair,proof_refl(p->tail),proof_congruence(boolean.Pair,a,b));
}
static Theorem step_build(void*data){
 DefinitionState*s=data;Simulation p={.s=s};Symbol trace=unary(boolean.P0,Y),rest=unary(boolean.P1,Y),normal=require_to_four_color(s),xo=require_four_color_xor(s);
 p.c=unary(normal,unary(boolean.P0,rest));p.m=unary(boolean.P1,rest);p.h=term(require_graph_apply(s),unary(require_to_list(s),trace),boolean.False);
 p.ne=unary(boolean.Not,eq_value(unary(require_list_length(s),trace),boolean.False));p.tail=unary(require_list_tail(s),trace);
 for(unsigned i=0;i<4;++i){p.d[i]=four_color_digit(s,i);p.ce[i]=eq_value(p.c,p.d[i]);p.w[i]=unary(i&1?boolean.P1:boolean.P0,unary(i&2?boolean.P1:boolean.P0,X));if(i)p.he[i-1]=eq_value(p.h,p.d[i]);p.result[i]=eq_value(unary(normal,term(xo,p.c,p.h)),p.d[i]);}
 Symbol valid=disj(p.he[0],disj(p.he[1],p.he[2])),no=unary(boolean.Not,valid),tailcases=disj(p.he[2],no),rightcases=disj(p.he[1],tailcases),all=disj(p.he[0],rightcases);
 Symbol g=boolean.True,g1=both(g,rightcases),g2=both(g1,tailcases);
 Theorem c0=color_cases(&p,both(g,p.he[0]),1),c1=color_cases(&p,both(g1,p.he[1]),2),c2=color_cases(&p,both(g2,p.he[2]),3),cn=case_equation(&p,both(g2,no),-1,-1);
 Theorem result=logic_or_cases(logic_and_right(logic_assume(g2)),c2,cn);
 result=logic_or_cases(logic_and_right(logic_assume(g1)),c1,result);
 result=logic_close(logic_or_cases(logic_from_truth(g,boolean_tautology(all,3,p.he)),c0,result));
 ThmBody e=view(get_thm(result)->f,equality_axioms.Eq);Theorem eq=eq_eliminate(proof_as_application(result,equality_axioms.Eq,e.x,e.y));
 Symbol embed=require_diagram_deterministic_embed(s),step=require_diagram_deterministic_step(s),weighted=require_diagram_weighted_step(s);
 Theorem ed=opened(embed,Y,Y),sd=opened(step,X,Y);
 Theorem left=proof_congruence(weighted,proof_refl(X),ed);left=proof_trans(left,opened(weighted,X,get_thm(ed)->f));
 Theorem bridge=scan_digits(&p);left=proof_trans(left,fol_equal(get_thm(left)->f,get_thm(bridge)->out));left=proof_trans(left,bridge);
 left=proof_trans(left,fol_equal(get_thm(left)->f,get_thm(eq)->out));
 Theorem right=proof_diagonal_congruence(embed,sd);right=proof_trans(right,opened(embed,get_thm(sd)->f,get_thm(sd)->f));
 right=proof_trans(right,fol_equal(get_thm(right)->f,get_thm(eq)->f));
 return proof_trans(proof_trans(left,eq),proof_symm(right));
}
Theorem four_color_deterministic_step(DefinitionState*s){
 Symbol embed=require_diagram_deterministic_embed(s),step=require_diagram_deterministic_step(s),weighted=require_diagram_weighted_step(s);
 for(unsigned i=0;i<4;++i){(void)four_color_clamp_digit(s,i);for(unsigned j=0;j<4;++j){(void)four_color_digit_equal(s,i,j);if(j)(void)four_color_xor_digit(s,i,j);}}
 (void)four_color_cases(s,X);
 (void)arithmetic_successor_one(s);
 FolOperator ops[]={{embed,0,1},{step,0,2},{weighted,0,2},{require_to_four_color(s),0,1},{require_four_color_xor(s),0,2},{require_list_length(s),0,1},{require_list_tail(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 Theorem t=lemma_require("four-color.deterministic-step.v1",(ThmBody){term(weighted,X,unary(embed,Y)),unary(embed,term(step,X,Y)),X,Y},step_build,s);fol_operators_end(folds,9);return t;
}

static Symbol color_initial(Symbol pair,Symbol coefficient){return term(boolean.Pair,unary(boolean.P0,pair),term(boolean.Pair,unary(boolean.P1,pair),coefficient));}
static Theorem embed_scale_build(void*data){
 DefinitionState*s=data;Symbol embed=require_diagram_deterministic_embed(s),scale=require_diagram_state_scale(s),c=unary(require_to_four_color(s),boolean.P1),trace=boolean.P0;
 Theorem left=opened(embed,color_initial(X,Y),color_initial(X,Y)),unit=opened(embed,color_initial(X,boolean.True),color_initial(X,boolean.True));
 Theorem right=proof_congruence(scale,proof_refl(Y),unit);right=proof_trans(right,opened(scale,Y,get_thm(unit)->f));Theorem coords[4];
 for(unsigned i=0;i<4;++i){Symbol p=eq_value(c,four_color_digit(s,i)),atoms[]={Y,p};coords[i]=boolean_equation(both(Y,p),both(Y,both(boolean.True,p)),2,atoms);}
 Theorem low=proof_congruence(boolean.Pair,coords[0],coords[1]),high=proof_congruence(boolean.Pair,coords[2],coords[3]),tuple=proof_congruence(boolean.Pair,proof_refl(trace),proof_congruence(boolean.Pair,low,high));
 left=chain(left,tuple);return chain(left,proof_symm(right));
}
static Theorem embed_scale(DefinitionState*s,Symbol state,Symbol coefficient){
 Symbol embed=require_diagram_deterministic_embed(s),scale=require_diagram_state_scale(s),unit=unary(embed,color_initial(X,boolean.True));
 Theorem t=lemma_require("four-color.deterministic-embed-scale.v1",(ThmBody){unary(embed,color_initial(X,Y)),term(scale,Y,unit),X,Y},embed_scale_build,s);
 return proof_equation(proof_template_instantiate(t,state,coefficient));
}
static Theorem scan_scale(DefinitionState*s,Symbol rows,Symbol coefficient,Symbol state){
 Symbol scan=require_diagram_weighted_scan(s),scale=require_diagram_state_scale(s),arg=term(scale,unary(boolean.P0,Y),unary(boolean.P1,Y));
 Theorem t=proof_as_application(proof_symm(four_color_weighted_scan_scale(s)),scan,X,arg);
 return proof_equation_symm(proof_application_instantiate_facts(t,rows,term(boolean.Pair,coefficient,state),0,NULL));
}
static Symbol color_scan_empty_value(DefinitionState*s){return both(eq_value(unary(require_list_length(s),boolean.P0),boolean.False),eq_value(unary(require_to_four_color(s),boolean.P1),boolean.False));}
static Theorem color_scan_empty_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_color_scan(s),scan=require_diagram_weighted_scan(s),embed=require_diagram_deterministic_embed(s),arg=color_initial(X,boolean.True);
 Theorem ed=opened(embed,arg,arg),t=opened(op,boolean.False,X);
 t=chain(t,proof_congruence(scan,proof_refl(boolean.False),ed));
 t=chain(t,proof_equation(proof_template_instantiate(four_color_interpreter_empty(s,FC_INTERPRETER_SCAN,0),X,get_thm(ed)->f)));
 Symbol a=eq_value(unary(require_list_length(s),boolean.P0),boolean.False),b=eq_value(unary(require_to_four_color(s),boolean.P1),boolean.False),atoms[]={a,b};
 t=chain(t,fol_equal(get_thm(t)->f,both(a,both(boolean.True,b))));return proof_trans(t,boolean_equation(get_thm(t)->f,both(a,b),2,atoms));
}
Theorem four_color_color_scan_empty(DefinitionState*s){
 Symbol op=require_diagram_color_scan(s);(void)four_color_interpreter_empty(s,FC_INTERPRETER_SCAN,0);
 FolOperator ops[]={{op,0,2},{require_diagram_deterministic_embed(s),0,1},{require_list_length(s),0,1},{require_to_four_color(s),0,1}};FolFold folds[4];fol_operators_begin(folds,4,ops);
 Theorem t=lemma_require("four-color.color-scan-empty.v1",(ThmBody){term(op,boolean.False,X),color_scan_empty_value(s),X,Y},color_scan_empty_build,s);fol_operators_end(folds,4);return t;
}
static Theorem color_scan_cons_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_color_scan(s),scan=require_diagram_weighted_scan(s),step=require_diagram_deterministic_step(s),embed=require_diagram_deterministic_embed(s),initial=color_initial(Y,boolean.True),word=term(require_list_cons(s),boolean.P0,boolean.P1);
 Theorem t=opened(op,word,Y),cons=four_color_weighted_scan_cons(s);
 cons=proof_equation(proof_template_instantiate(cons,X,unary(embed,initial)));t=chain(t,cons);
 Theorem transition=proof_equation(proof_template_instantiate(four_color_deterministic_step(s),boolean.P0,initial));
 t=chain(t,proof_congruence(scan,proof_refl(boolean.P1),transition));
 Theorem next=opened(step,boolean.P0,initial);t=chain(t,proof_congruence(scan,proof_refl(boolean.P1),proof_diagonal_congruence(embed,next)));
 ThmBody state=view(get_thm(next)->f,boolean.Pair),dataPair=view(state.y,boolean.Pair);Symbol args=term(boolean.Pair,state.x,dataPair.x),unit=unary(embed,color_initial(args,boolean.True));
 t=chain(t,proof_congruence(scan,proof_refl(boolean.P1),embed_scale(s,args,dataPair.y)));
 t=chain(t,scan_scale(s,boolean.P1,dataPair.y,unit));
 t=chain(t,proof_congruence(boolean.And,proof_refl(dataPair.y),proof_symm(opened(op,boolean.P1,args))));
 ThmBody coefficient=view(dataPair.y,boolean.And),weighted=view(coefficient.y,boolean.And);
 Symbol atoms[]={coefficient.x,weighted.x};Theorem clean=boolean_equation(dataPair.y,both(coefficient.x,weighted.x),2,atoms);
 return proof_trans(t,proof_congruence(boolean.And,clean,proof_refl(term(op,boolean.P1,args))));
}
static Symbol color_scan_cons_value(DefinitionState*s){
 Symbol trace=unary(boolean.P0,Y),c=unary(require_to_four_color(s),unary(boolean.P1,Y)),head=term(require_graph_apply(s),unary(require_to_list(s),trace),boolean.False),w[4],letters[3];
 for(unsigned i=0;i<4;++i){Symbol d=four_color_digit(s,i),weight=unary(i&1?boolean.P1:boolean.P0,unary(i&2?boolean.P1:boolean.P0,boolean.P0));w[i]=both(eq_value(c,d),weight);if(i)letters[i-1]=eq_value(head,d);}
 Symbol selected=disj(w[0],disj(w[1],disj(w[2],w[3]))),q=both(unary(boolean.Not,eq_value(unary(require_list_length(s),trace),boolean.False)),disj(letters[0],disj(letters[1],letters[2]))),
  next=term(boolean.Pair,unary(require_list_tail(s),trace),term(require_four_color_xor(s),c,head));
 return both(both(q,selected),term(require_diagram_color_scan(s),boolean.P1,next));
}
Theorem four_color_color_scan_cons(DefinitionState*s){
 Symbol op=require_diagram_color_scan(s),word=term(require_list_cons(s),boolean.P0,boolean.P1);
 (void)four_color_weighted_scan_cons(s);(void)four_color_weighted_scan_scale(s);(void)four_color_deterministic_step(s);
 FolOperator ops[]={{op,0,2},{require_diagram_weighted_scan(s),0,2},{require_diagram_deterministic_embed(s),0,1},{require_diagram_deterministic_step(s),0,2},{require_diagram_state_scale(s),0,2},{require_to_four_color(s),0,1},{require_four_color_xor(s),0,2},{require_list_length(s),0,1},{require_list_tail(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2}};FolFold folds[11];fol_operators_begin(folds,11,ops);
 Theorem t=lemma_require("four-color.color-scan-cons.v1",(ThmBody){term(op,word,Y),color_scan_cons_value(s),X,Y},color_scan_cons_build,s);fol_operators_end(folds,11);return t;
}
