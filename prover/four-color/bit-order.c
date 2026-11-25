#include "internal.h"
#include "structural-laws.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "order-internal.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"

typedef struct {DefinitionState*s;Symbol scan,less,rec,succ,length;Theorem zero,step;} BitProof;
/* The existing induction callback has no data argument. Scope this pointer,
 * restoring it after the synchronous call; no theorem handles escape it. */
static BitProof *active;
static Theorem exact(Theorem truth){
 truth=proof_equation(truth);ThmBody eq=view(get_thm(truth)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,eq.x,eq.y));
}
static Theorem set_rule(DefinitionState*s,const char*name){
 const DefinitionChallenge*c=set_theory_challenge(name);Theorem t=require_set_theory_theorem(s,c);
 Symbol statement=definition_require(s,&c->recipe);
 return proof_trans(proof_equation(t),opened(statement,X,Y));
}
static Theorem scan_step(Symbol n,Theorem number,Theorem hypothesis){
 BitProof*p=active;Symbol guard=get_thm(number)->x;
 ThmBody proposition=view(get_thm(hypothesis)->y,equality_axioms.Eq),scan=view(proposition.x,p->scan);
 Symbol next=unary(p->succ,n);
 Theorem old=opened(p->scan,n,scan.y),def=opened(p->scan,next,scan.y);
 ThmBody recurrence=view(get_thm(def)->f,p->rec),args=view(recurrence.x,boolean.Pair);
 Symbol parameter=term(boolean.Pair,args.x,n);
 Theorem law=proof_equation(proof_template_instantiate(p->step,parameter,recurrence.y));
 ThmBody implication=view(get_thm(law)->f,boolean.Impl);
 Theorem fact=bool_implication_transitive(number,proof_as_application(law,boolean.Impl,implication.x,implication.y));
 ThmBody eq=view(get_thm(fact)->y,equality_axioms.Eq),let=view(eq.y,context.Let);
 Theorem evaluated=fol_value(let.x,let.y);
 ThmBody test=view(get_thm(evaluated)->f,conditional.Ite),choices=view(test.y,boolean.Pair),same=view(choices.x,conditional.Ite);
 ThmBody repeated=view(same.x,equality_axioms.Eq),branches=view(same.y,boolean.Pair);
 theory_require(repeated.x==repeated.y&&choices.y==boolean.False,"diagonal bit scan step");
 Theorem equal=proof_equation_symm(eq_reflexive(repeated.x));
 Theorem selected=proof_congruence(conditional.Ite,equal,proof_refl(same.y));
 selected=proof_trans(selected,ite_true(branches.x,branches.y));
 evaluated=proof_trans(evaluated,ite_rewrite(proof_refl(test.x),selected,proof_refl(boolean.False)));
 // The recursive occurrence is the previous scan, with exactly the same data.
 Symbol previous=get_thm(old)->f;
 Theorem previous_view=fol_equal(branches.x,previous);
 evaluated=proof_trans(evaluated,ite_rewrite(proof_refl(test.x),previous_view,proof_refl(boolean.False)));
 fact=logic_rewrite(fact,proof_congruence(equality_axioms.Eq,proof_refl(eq.x),evaluated));
 Theorem oldeq=logic_rewrite(hypothesis,proof_congruence(equality_axioms.Eq,old,proof_refl(boolean.False)));
 Theorem pair=logic_eq_argument(boolean.Pair,oldeq,boolean.False,false);
 Theorem chosen=logic_eq_argument(conditional.Ite,pair,test.x,true);
 chosen=logic_rewrite(chosen,proof_congruence(equality_axioms.Eq,
   proof_refl(ite(test.x,previous,boolean.False)),ite_diagonal(test.x,boolean.False)));
 fact=logic_eq_transitive(fact,chosen);
 fact=logic_rewrite(fact,proof_congruence(equality_axioms.Eq,proof_symm(def),proof_refl(boolean.False)));
 theory_require(get_thm(fact)->x==guard,"bit scan induction guard");return fact;
}
static Theorem build_irreflexive(void*data){
 DefinitionState*s=data;BitProof p={.s=s};
 p.scan=four_color_ordered_require(s,OT_BIT_SCAN);p.less=four_color_structure_require(s,SC_LT);
 p.rec=require_natural_recursion(s);p.succ=require_successor(s);p.length=require_list_length(s);
 p.zero=set_rule(s,"nat-recursion-zero");p.step=set_rule(s,"nat-recursion-successor");
 (void)set_rule(s,"nat-weak-induction");
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol bit=four_color_ordered_require(s,OT_BIT_LESS),norm=require_to_nat(s),su=require_natural_successor(s),
  sub=four_color_structure_require(s,SC_SUB),at=four_color_structure_require(s,SC_AT);
 FolOperator ops[]={{norm,0,1},{su,0,1},{p.length,0,1},{at,0,2},{sub,0,2},{p.less,0,2},{p.scan,0,2}};FolFold scopes[7];
 fol_operators_begin(scopes,7,ops);
 Symbol word=term(boolean.Pair,X,X),size=unary(p.length,X);
 Theorem base=opened(p.scan,boolean.False,word);ThmBody rec=view(get_thm(base)->f,p.rec),args=view(rec.x,boolean.Pair);
 Theorem zero=exact(proof_template_instantiate(p.zero,args.x,rec.y));
 base=proof_trans(base,zero);
 Theorem negative=four_color_natural_order_rule(s,p.less,size,false);
 Theorem involution=proof_equation(proof_instantiate(boolean.involution,args.x,Y));
 involution=proof_trans(involution,proof_diagonal_congruence(boolean.Not,proof_symm(negative)));
 involution=proof_trans(involution,bool_evaluate(unary(boolean.Not,boolean.True)));
 base=proof_trans(base,involution);
 Symbol bound=context.Bvar0,free=ctx_lift(word),predicate=eq_value(term(p.scan,bound,free),boolean.False);
 BitProof*previous=active;active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(base)),scan_step,norm);
 active=previous;
 FolOperator natop={require_natural(s),0,1};FolFold natscope;fol_operators_begin(&natscope,1,&natop);
 Theorem at_size=fol_all_eliminate(logic_from_truth(boolean.True,proof_equation(all)),size);
 Theorem natural=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 ThmBody goal=view(get_thm(at_size)->y,boolean.Impl);
 natural=fol_align_conclusion(natural,goal.x);
 Theorem result=exact(logic_close(logic_apply(at_size,natural)));
 result=proof_trans(opened(bit,X,X),result);
 result=proof_diagonal_congruence(boolean.Not,result);
 result=proof_trans(result,bool_evaluate(unary(boolean.Not,boolean.False)));
 fol_operators_end(&natscope,1);
 fol_operators_end(scopes,7);
 return proof_symm(result);
}
Theorem four_color_bit_irreflexive(DefinitionState*s,Symbol value){
 ScratchMark mark=theory_scratch_mark();Symbol bit=four_color_ordered_require(s,OT_BIT_LESS);
 Symbol formula=unary(boolean.Not,term(bit,X,X));
 Theorem t=lemma_require("lemma.fourcolor.order.bit-irreflexive.v1",(ThmBody){boolean.True,formula,X,Y},build_irreflexive,s);
 return theory_scratch_return(mark,proof_equation(proof_template_instantiate(t,value,Y)));
}

/* Cons comparison follows the scan already used by the evaluator. The first
 * len(tail) updates agree with the tail scan; the final update reads the head.
 * No Boolean typing assumption is made about list entries. */
static Theorem bc_chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem bc_under(Symbol g,Theorem e){return logic_from_truth(g,proof_equation(eq_introduce(e)));}
static Theorem bc_eq_chain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,bc_under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem bc_law(DefinitionState*s,const char*name,bool arith,Symbol a,Symbol b){
 const DefinitionChallenge*c=arith?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arith?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 t=bc_chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem bc_apply(Theorem rule,Theorem fact){
 ThmBody imp=view(get_thm(rule)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,imp.x));
}
static Theorem bc_normal(DefinitionState*s,Symbol n,Theorem natural){return bc_apply(bc_law(s,"to-nat-identity",true,n,Y),natural);}
static Theorem bc_argument(Symbol op,Theorem e,Symbol fixed,bool second){
 return fol_object_congruence(e,second?term(op,ctx_lift(fixed),context.Bvar0):term(op,context.Bvar0,ctx_lift(fixed)));
}
static Theorem bc_congruence(Symbol op,Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 return bc_eq_chain(bc_argument(op,a,y.x,false),bc_argument(op,b,x.y,true));
}
static Theorem bc_ite(Theorem c,Theorem a,Theorem b){return logic_eq_congruence(conditional.Ite,c,logic_eq_congruence(boolean.Pair,a,b));}
static Theorem bc_rule(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs){return four_color_structural_law(s,name,lhs,rhs);}
static Theorem bc_prefix_build(void*data){
 DefinitionState*s=data;Symbol scan=four_color_ordered_require(s,OT_BIT_SCAN),cons=require_list_cons(s),len=require_list_length(s),
  nat=require_natural(s),norm=require_to_nat(s),su=require_natural_successor(s),sub=four_color_structure_require(s,SC_SUB),
  at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),rec=require_natural_recursion(s),
  ax=boolean.P0,ay=boolean.P1,bx=unary(boolean.P0,Y),by=unary(boolean.P1,Y),
  ca=term(cons,ax,ay),cb=term(cons,bx,by),m=unary(len,ay),l=unary(len,by),z=boolean.False;
 (void)four_color_subtract_before(s,X,Y);
 (void)bc_law(s,"nat-recursion-congruence",true,X,Y);(void)bc_law(s,"nat-member",false,X,Y);
 (void)bc_law(s,"to-nat-identity",true,X,Y);
 Theorem substep=bc_rule(s,"subtract-successors",term(sub,unary(su,X),unary(su,Y)),term(sub,unary(norm,X),unary(norm,Y)));
 Theorem ltstep=bc_rule(s,"lt-successors",term(lt,unary(su,X),unary(su,Y)),term(lt,unary(norm,X),unary(norm,Y)));
 Theorem attail=bc_rule(s,"at-tail",term(at,term(cons,boolean.P0,boolean.P1),unary(su,Y)),term(at,boolean.P1,unary(norm,Y)));
 Theorem la=list_equation(s,"list-cons-length",ax,ay),lb=list_equation(s,"list-cons-length",bx,by);
 Theorem mn=list_truth(s,"list-length-natural",ay,Y),ln=list_truth(s,"list-length-natural",by,Y);
 FolOperator ops[]={{scan,0,2},{cons,0,2},{len,0,1},{nat,0,1},{norm,0,1},{su,0,1},{sub,0,2},{at,0,2},{lt,0,2},{rec,2,2}};
 FolFold folds[10];fol_operators_begin(folds,10,ops);
 Theorem fm=exact(logic_close(bc_normal(s,m,logic_from_truth(boolean.True,mn)))),fl=exact(logic_close(bc_normal(s,l,logic_from_truth(boolean.True,ln))));
 Theorem first=opened(scan,m,term(boolean.Pair,ca,cb)),second=opened(scan,m,term(boolean.Pair,ay,by));
 ThmBody a=view(get_thm(first)->f,rec),b=view(get_thm(second)->f,rec),aa=view(a.x,boolean.Pair),ba=view(b.x,boolean.Pair);
 Theorem seeds=proof_congruence(lt,la,lb);
 seeds=bc_chain(seeds,proof_equation(proof_template_instantiate(ltstep,m,l)));
 seeds=bc_chain(seeds,proof_congruence(lt,fm,fl));
 seeds=bc_chain(fol_equal(aa.x,get_thm(seeds)->out),seeds);seeds=bc_chain(seeds,fol_equal(get_thm(seeds)->f,ba.x));
 Theorem rule=bc_law(s,"nat-recursion-congruence",true,term(boolean.Pair,aa.x,m),term(boolean.Pair,a.y,b.y));
 Symbol all=view(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false),k=unary(boolean.P0,w),v=unary(boolean.P1,w);
 ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);Symbol g=both(boolean.True,row.x);
 Theorem bound=logic_rewrite(logic_extract(g,row.x),proof_congruence(sets.In,proof_refl(k),fm));
 Theorem nm=logic_from_truth(g,mn);
 Theorem nk=bc_apply(bc_law(s,"nat-member",false,m,k),bool_implications_conjoin(nm,bound));nk=fol_align_conclusion(nk,unary(nat,k));
 Theorem remainder=bc_apply(four_color_subtract_before(s,m,k),bool_implications_conjoin(bool_implications_conjoin(nm,nk),bound));
 Theorem nj=logic_and_left(remainder),difference=logic_and_right(remainder);Symbol j=term(sub,m,unary(su,k));
 Theorem fj=bc_normal(s,j,nj),fk=bc_normal(s,k,nk);
 Theorem index=bc_under(g,proof_congruence(sub,la,proof_refl(unary(su,k))));
 index=bc_eq_chain(index,bc_under(g,proof_equation(proof_template_instantiate(substep,m,k))));
 index=bc_eq_chain(index,bc_congruence(sub,bc_under(g,fm),fk));index=bc_eq_chain(index,difference);
 Theorem test=bc_congruence(lt,index,bc_under(g,lb));
 test=bc_eq_chain(test,bc_under(g,proof_equation(proof_template_instantiate(ltstep,j,l))));
 test=bc_eq_chain(test,bc_congruence(lt,fj,bc_under(g,fl)));
 Theorem av=bc_argument(at,index,ca,true),bv=bc_argument(at,index,cb,true);
 av=bc_eq_chain(av,bc_under(g,proof_equation(proof_template_instantiate(attail,X,j))));
 bv=bc_eq_chain(bv,bc_under(g,proof_equation(proof_template_instantiate(attail,Y,j))));
 av=bc_eq_chain(av,bc_argument(at,fj,ay,true));bv=bc_eq_chain(bv,bc_argument(at,fj,by,true));
 Theorem eq=logic_eq_congruence(equality_axioms.Eq,av,bv),az=logic_eq_argument(equality_axioms.Eq,av,z,false),bt=logic_eq_argument(equality_axioms.Eq,bv,boolean.True,false);
 Theorem rows=bc_ite(test,bc_ite(eq,bc_under(g,proof_refl(v)),logic_eq_congruence(boolean.And,az,bt)),bc_under(g,proof_refl(z)));
 Theorem va=fol_value(w,a.y),vb=fol_value(w,b.y);
 rows=fol_align_conclusion(rows,eq_value(get_thm(va)->f,get_thm(vb)->f));
 rows=logic_rewrite(rows,proof_congruence(equality_axioms.Eq,proof_symm(va),proof_symm(vb)));
 rows=fol_align_conclusion(rows,row.y);rows=fol_all_intro(all,logic_curry(rows));
 Theorem out=bc_apply(rule,rows);
 Symbol body=term(rec,term(boolean.Pair,ctx_lift(aa.x),context.Bvar0),ctx_comp(a.y,ctx_keep(context.Tail)));
 out=bc_eq_chain(logic_eq_symmetry(fol_object_congruence(bc_under(boolean.True,fm),body)),out);
 body=term(rec,term(boolean.Pair,ctx_lift(aa.x),context.Bvar0),ctx_comp(b.y,ctx_keep(context.Tail)));
 out=bc_eq_chain(out,fol_object_congruence(bc_under(boolean.True,fm),body));
 body=term(rec,term(boolean.Pair,context.Bvar0,ctx_lift(m)),ctx_comp(b.y,ctx_keep(context.Tail)));
 out=bc_eq_chain(out,fol_object_congruence(bc_under(boolean.True,seeds),body));
 Theorem result=bc_chain(first,exact(logic_close(out)));result=bc_chain(result,proof_symm(second));
 fol_operators_end(folds,10);return result;
}
static Theorem bc_prefix(DefinitionState*s){
 Symbol scan=four_color_ordered_require(s,OT_BIT_SCAN),cons=require_list_cons(s),len=require_list_length(s),a=boolean.P0,b=boolean.P1,c=unary(boolean.P0,Y),d=unary(boolean.P1,Y),m=unary(len,b);
 Symbol lhs=term(scan,m,term(boolean.Pair,term(cons,a,b),term(cons,c,d))),rhs=term(scan,m,term(boolean.Pair,b,d));
 return lemma_require("lemma.fourcolor.bit.cons-prefix.v1",(ThmBody){lhs,rhs,X,Y},bc_prefix_build,s);
}
static Theorem bc_cons_build(void*data){
 DefinitionState*s=data;Symbol scan=four_color_ordered_require(s,OT_BIT_SCAN),less=four_color_ordered_require(s,OT_BIT_LESS),
  cons=require_list_cons(s),len=require_list_length(s),norm=require_to_nat(s),su=require_natural_successor(s),
  sub=four_color_structure_require(s,SC_SUB),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  ax=boolean.P0,ay=boolean.P1,bx=unary(boolean.P0,Y),by=unary(boolean.P1,Y),ca=term(cons,ax,ay),cb=term(cons,bx,by),
  m=unary(len,ay),l=unary(len,by),z=boolean.False,t=boolean.True,datum=term(boolean.Pair,ca,cb);
 Theorem prefix=bc_prefix(s),mn=list_truth(s,"list-length-natural",ay,Y);
 Theorem la=list_equation(s,"list-cons-length",ax,ay),lb=list_equation(s,"list-cons-length",bx,by);
 Theorem nm=logic_from_truth(t,mn),fm=exact(logic_close(bc_normal(s,m,nm)));
 Theorem sumzero=bc_law(s,"int-add-zero-right",true,m,Y);
 Theorem integer=bc_apply(bc_law(s,"int-natural",true,m,Y),nm);
 sumzero=bc_chain(exact(sumzero),exact(logic_close(bc_apply(bc_law(s,"to-int-identity",true,m,Y),integer))));
 Theorem zeroNat=bc_law(s,"nat-zero",false,X,Y);
 Theorem subzero=exact(logic_close(bc_apply(four_color_subtract_sum(s,m,z),bool_implications_conjoin(logic_from_truth(t,zeroNat),nm))));
 subzero=bc_chain(proof_congruence(sub,proof_symm(sumzero),proof_refl(m)),subzero);
 Theorem cancel=bc_rule(s,"subtract-successors",term(sub,unary(su,X),unary(su,Y)),term(sub,unary(norm,X),unary(norm,Y)));
 Theorem index=proof_congruence(sub,la,proof_refl(unary(su,m)));
 index=bc_chain(index,proof_equation(proof_template_instantiate(cancel,m,m)));
 index=bc_chain(index,proof_congruence(sub,fm,fm));index=bc_chain(index,subzero);
 Theorem test=proof_congruence(lt,index,lb);test=bc_chain(test,proof_equation(proof_template_instantiate(bc_rule(s,"lt-zero-successor",term(lt,z,unary(su,X)),t),l,Y)));
 Theorem av=proof_congruence(at,proof_refl(ca),index),bv=proof_congruence(at,proof_refl(cb),index);
 av=bc_chain(av,proof_equation(proof_template_instantiate(bc_rule(s,"at-head",term(at,term(cons,X,Y),z),X),ax,ay)));bv=bc_chain(bv,proof_equation(proof_template_instantiate(bc_rule(s,"at-head",term(at,term(cons,X,Y),z),X),bx,by)));
 // Use the natural successor law directly: m is already natural, so the
 // normalized generic scan step would introduce unnecessary toNat aliases.
 Symbol rec=require_natural_recursion(s),ord=require_successor(s);
 Theorem rstep=bc_law(s,"nat-recursion-successor",false,X,Y);
 FolOperator ops[]={{scan,0,2},{cons,0,2},{len,0,1},{norm,0,1},{su,0,1},{sub,0,2},{at,0,2},{lt,0,2},{rec,2,2},{ord,0,1}};
 FolFold folds[10];fol_operators_begin(folds,10,ops);
 Theorem sm=bc_chain(opened(su,m,m),proof_diagonal_congruence(ord,fm));
 Theorem step=opened(scan,unary(su,m),datum);
 ThmBody run=view(get_thm(step)->f,rec),args=view(run.x,boolean.Pair);
 step=bc_chain(step,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(args.x),sm),proof_refl(run.y)));
 Theorem next=proof_equation(proof_template_instantiate(rstep,term(boolean.Pair,args.x,m),run.y));
 next=exact(logic_close(bc_apply(next,nm)));
 step=bc_chain(step,next);ThmBody update=view(get_thm(next)->f,context.Let);
 step=bc_chain(step,fol_value(update.x,update.y));
 Theorem old=opened(scan,m,datum);
 Symbol idx=term(sub,unary(len,ca),unary(su,m)),a=term(at,ca,idx),b=term(at,cb,idx),
  raw=ite(term(lt,idx,unary(len,cb)),ite(eq_value(a,b),get_thm(old)->f,both(eq_value(a,z),eq_value(b,t))),z);
 step=bc_chain(step,fol_equal(get_thm(step)->f,raw));
 step=bc_chain(step,ite_rewrite(proof_refl(term(lt,idx,unary(len,cb))),
  ite_rewrite(proof_refl(eq_value(a,b)),proof_symm(old),proof_refl(both(eq_value(a,z),eq_value(b,t)))),proof_refl(z)));
 Theorem tail=prefix;
 tail=bc_chain(tail,proof_symm(opened(less,ay,by)));
 Theorem head=proof_congruence(boolean.And,proof_congruence(equality_axioms.Eq,av,proof_refl(z)),proof_congruence(equality_axioms.Eq,bv,proof_refl(t)));
 Theorem inside=ite_rewrite(proof_congruence(equality_axioms.Eq,av,bv),tail,head);
 step=bc_chain(step,ite_rewrite(test,inside,proof_refl(z)));
 Symbol c=eq_value(ax,bx),h=both(eq_value(ax,z),eq_value(bx,t)),r=term(less,ay,by),selected=ite(c,r,h);
 step=bc_chain(step,ite_true(selected,z));
 Theorem result=opened(less,ca,cb);result=bc_chain(result,proof_congruence(scan,la,proof_refl(datum)));result=bc_chain(result,step);
 // Equal heads cannot simultaneously be 0 and 1. This is the only
 // non-propositional fact needed to put the final selection in clause form.
 Symbol guard=both(c,h);Theorem xz=logic_extract(guard,eq_value(ax,z)),yt=logic_extract(guard,eq_value(bx,t));
 Theorem impossible=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(xz),logic_extract(guard,c)),yt);
 Theorem unequal=bc_rule(s,"eq-false-true",eq_value(z,t),z);
 impossible=logic_rewrite(impossible,unequal);
 Theorem neg=bc_chain(proof_equation(impossible),boolean_equation(term(boolean.Impl,guard,z),unary(boolean.Not,guard),1,&guard));
 Theorem mask=proof_equation(proof_instantiate(boolean.involution,guard,Y));
 mask=bc_chain(mask,proof_diagonal_congruence(boolean.Not,proof_symm(neg)));
 mask=bc_chain(mask,bool_evaluate(unary(boolean.Not,t)));
 Symbol target=term(boolean.Or,h,both(c,r)),atoms[]={c,h,r};
 Theorem select=ite_boolean_selection(c,r,h);
 Symbol formula=term(boolean.Or,both(c,r),both(unary(boolean.Not,c),h));
 Theorem rounding=proof_symm(logic_proposition(c));
 select=bc_chain(select,proof_congruence(boolean.Or,
  proof_congruence(boolean.And,rounding,proof_refl(r)),
  proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,rounding),proof_refl(h))));
 Theorem expand=boolean_equation(target,term(boolean.Or,guard,formula),3,atoms);
 expand=bc_chain(expand,proof_congruence(boolean.Or,mask,proof_refl(formula)));
 expand=bc_chain(expand,boolean_equation(term(boolean.Or,z,formula),formula,1,&formula));
 result=bc_chain(result,select);result=bc_chain(result,proof_symm(expand));
 fol_operators_end(folds,10);
 return result;
}
Theorem four_color_bit_cons(DefinitionState*s,Symbol lhs,Symbol rhs){
 return lemma_require("lemma.fourcolor.bit.cons.v1",(ThmBody){lhs,rhs,X,Y},bc_cons_build,s);
}

/* Normalization changes neither the length nor any indexed observation. */
static Theorem bt_at_normal(DefinitionState*s,Symbol word,Symbol index){
 Symbol at=four_color_structure_require(s,SC_AT),normal=require_to_list(s);
 Theorem left=opened(at,unary(normal,word),index),right=opened(at,word,index);
 Symbol ni=unary(require_to_nat(s),index);
 Theorem condition=proof_congruence(sets.In,proof_refl(ni),list_equation(s,"list-length-normalized",word,Y));
 Theorem value=proof_congruence(require_graph_apply(s),list_equation(s,"to-list-idempotent",word,Y),proof_refl(ni));
 return bc_chain(bc_chain(left,ite_rewrite(condition,value,proof_refl(boolean.False))),proof_symm(right));
}
static Theorem bt_normal_build(void*data){
 DefinitionState*s=data;Symbol less=four_color_ordered_require(s,OT_BIT_LESS),scan=four_color_ordered_require(s,OT_BIT_SCAN),
  normal=require_to_list(s),len=require_list_length(s),nat=require_natural(s),norm=require_to_nat(s),su=require_natural_successor(s),
  sub=four_color_structure_require(s,SC_SUB),lt=four_color_structure_require(s,SC_LT),at=four_color_structure_require(s,SC_AT),
  rec=require_natural_recursion(s),nx=unary(normal,X),ny=unary(normal,Y),m=unary(len,X),z=boolean.False;
 (void)bc_law(s,"nat-recursion-congruence",true,X,Y);(void)bc_law(s,"to-nat-identity",true,X,Y);
 Theorem lx=list_equation(s,"list-length-normalized",X,Y),ly=list_equation(s,"list-length-normalized",Y,Y);
 Theorem mn=list_truth(s,"list-length-natural",X,Y);(void)list_equation(s,"to-list-idempotent",X,Y);
 FolOperator ops[]={{less,0,2},{scan,0,2},{normal,0,1},{len,0,1},{nat,0,1},{norm,0,1},{su,0,1},{sub,0,2},{lt,0,2},{at,0,2},{rec,2,2},{require_graph_apply(s),0,2}};
 FolFold folds[12];fol_operators_begin(folds,12,ops);
 Theorem fixed=exact(logic_close(bc_normal(s,m,logic_from_truth(boolean.True,mn))));
 Theorem left=opened(scan,m,term(boolean.Pair,nx,ny)),right=opened(scan,m,term(boolean.Pair,X,Y));
 ThmBody a=view(get_thm(left)->f,rec),b=view(get_thm(right)->f,rec),args=view(a.x,boolean.Pair);
 Theorem rule=bc_law(s,"nat-recursion-congruence",true,term(boolean.Pair,args.x,m),term(boolean.Pair,a.y,b.y));
 Symbol all=view(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false),k=unary(boolean.P0,w),v=unary(boolean.P1,w),
  j=term(sub,m,unary(su,k));
 ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Theorem index=proof_congruence(sub,lx,proof_refl(unary(su,k))),test=proof_congruence(lt,index,ly);
 Theorem av=bc_chain(proof_congruence(at,proof_refl(nx),index),bt_at_normal(s,X,j)),
  bv=bc_chain(proof_congruence(at,proof_refl(ny),index),bt_at_normal(s,Y,j));
 Theorem heads=proof_congruence(boolean.And,proof_congruence(equality_axioms.Eq,av,proof_refl(z)),proof_congruence(equality_axioms.Eq,bv,proof_refl(boolean.True)));
 Theorem rows=ite_rewrite(test,ite_rewrite(proof_congruence(equality_axioms.Eq,av,bv),proof_refl(v),heads),proof_refl(z));
 Theorem va=fol_value(w,a.y),vb=fol_value(w,b.y);
 rows=bc_chain(bc_chain(va,rows),proof_symm(vb));
 Theorem premise=fol_align_conclusion(bc_under(both(boolean.True,row.x),rows),row.y);
 premise=fol_all_intro(all,logic_curry(premise));Theorem out=bc_apply(rule,premise);
 Symbol body=term(rec,term(boolean.Pair,ctx_lift(args.x),context.Bvar0),ctx_comp(a.y,ctx_keep(context.Tail)));
 out=bc_eq_chain(logic_eq_symmetry(fol_object_congruence(bc_under(boolean.True,fixed),body)),out);
 body=term(rec,term(boolean.Pair,ctx_lift(args.x),context.Bvar0),ctx_comp(b.y,ctx_keep(context.Tail)));
 out=bc_eq_chain(out,fol_object_congruence(bc_under(boolean.True,fixed),body));
 body=term(rec,term(boolean.Pair,context.Bvar0,ctx_lift(m)),ctx_comp(b.y,ctx_keep(context.Tail)));
 out=bc_eq_chain(out,fol_object_congruence(bc_under(boolean.True,proof_congruence(lt,lx,ly)),body));
 Theorem scans=bc_chain(bc_chain(left,exact(logic_close(out))),proof_symm(right));
 Theorem result=bc_chain(opened(less,nx,ny),proof_congruence(scan,lx,proof_refl(term(boolean.Pair,nx,ny))));
 result=bc_chain(result,scans);
 Theorem end=opened(less,X,Y);ThmBody endscan=view(get_thm(end)->f,scan);
 if(endscan.x!=m){
  Theorem alias=proof_equation(theory_node(endscan.x).definition);
  result=bc_chain(result,proof_congruence(scan,proof_symm(alias),proof_refl(endscan.y)));
 }
 result=bc_chain(result,proof_symm(end));
 fol_operators_end(folds,12);return result;
}
static Theorem bt_normal(DefinitionState*s,Symbol a,Symbol b){
 Symbol less=four_color_ordered_require(s,OT_BIT_LESS),normal=require_to_list(s);
 Theorem t=lemma_require("lemma.fourcolor.bit.normalized.v1",(ThmBody){term(less,unary(normal,X),unary(normal,Y)),term(less,X,Y),X,Y},bt_normal_build,s);
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem bt_use(Theorem rule,Theorem fact){return bc_apply(rule,fact);}
static Theorem bt_rewrite(Theorem fact,Theorem eq){return logic_eq_rewrite(fol_align_conclusion(fact,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);}
/* Turn a raw comparison into the normalized comparison, then rewrite both
 * normalized lists through their supplied views. */
static Theorem bt_views(DefinitionState*s,Symbol a,Symbol b,Theorem av,Theorem bv){
 Symbol less=four_color_ordered_require(s,OT_BIT_LESS);
 return bc_eq_chain(bc_under(get_thm(av)->x,proof_symm(bt_normal(s,a,b))),bc_congruence(less,av,bv));
}
static Theorem bt_decompose(DefinitionState*s,Symbol a,Theorem positive){return bt_use(list_truth(s,"list-nonempty-decomposition",a,Y),positive);}
static Theorem bt_empty_left(DefinitionState*s,Symbol a){
 Symbol less=four_color_ordered_require(s,OT_BIT_LESS),len=require_list_length(s),z=boolean.False;
 Theorem t=bc_rule(s,"bit-less-empty",term(less,z,Y),unary(boolean.Not,eq_value(unary(len,Y),z)));
 return proof_equation(proof_template_instantiate(t,X,a));
}
static Theorem bt_empty_right_build(void*data){
 DefinitionState*s=data;Symbol less=four_color_ordered_require(s,OT_BIT_LESS),len=require_list_length(s),normal=require_to_list(s),
  cons=require_list_cons(s),z=boolean.False,n=unary(len,X),same=eq_value(n,z);
 (void)bt_normal(s,X,Y);(void)list_truth(s,"list-nonempty-decomposition",X,Y);
 Theorem rule=bc_rule(s,"bit-less-right-empty",term(less,term(cons,boolean.P0,boolean.P1),z),z);
 Theorem zz=bt_empty_left(s,z);zz=bc_chain(zz,proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,list_equation(s,"list-length-empty",X,Y),proof_refl(z))));
 zz=bc_chain(zz,proof_diagonal_congruence(boolean.Not,proof_equation_symm(eq_reflexive(z))));zz=bc_chain(zz,bool_evaluate(unary(boolean.Not,boolean.True)));
 Theorem zn=exact(logic_close(bt_use(list_truth(s,"to-list-identity",z,Y),logic_from_truth(boolean.True,list_truth(s,"list-empty",X,Y))))),answers[2];
 FolOperator ops[]={{less,0,2},{len,0,1},{normal,0,1},{cons,0,2},{require_list_tail(s),0,1},{require_graph_apply(s),0,2}};
 FolFold folds[6];fol_operators_begin(folds,6,ops);
 for(unsigned i=0;i<2;++i){
  Symbol g=both(boolean.True,i?unary(boolean.Not,same):same);
  Theorem xv=i?logic_and_right(bt_decompose(s,X,logic_and_right(logic_assume(g)))):list_empty_from_length(s,X,logic_and_right(logic_assume(g)));
  Theorem value=bt_views(s,X,z,xv,bc_under(g,zn));
  if(i){ThmBody c=view(view(get_thm(xv)->y,equality_axioms.Eq).y,cons);value=bc_eq_chain(value,bc_under(g,proof_equation(proof_template_instantiate(rule,term(boolean.Pair,c.x,c.y),Y))));}
  else value=bc_eq_chain(value,bc_under(g,zz));
  answers[i]=value;
 }
 Theorem result=exact(logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(same))),answers[0],answers[1])));
 fol_operators_end(folds,6);return result;
}
static Theorem bt_empty_right(DefinitionState*s,Symbol a){
 Symbol less=four_color_ordered_require(s,OT_BIT_LESS);
 Theorem t=lemma_require("lemma.fourcolor.bit.empty-right.v1",(ThmBody){term(less,X,boolean.False),boolean.False,X,Y},bt_empty_right_build,s);
 return proof_equation(proof_template_instantiate(t,a,Y));
}

/* A rounded guard lets us record an exact truth value without demanding
 * roundedness of the consequent. This avoids a separate scan-rounding proof. */
static Theorem bt_exact_truth(Theorem fact){
 Symbol g=get_thm(fact)->x,p=get_thm(fact)->y;
 Theorem rounded=proof_symm(logic_proposition(g));
 Theorem select=bc_chain(ite_boolean_implies(g,p),proof_congruence(boolean.Impl,rounded,proof_refl(p)));
 select=bc_chain(select,proof_symm(proof_equation(fact)));
 Theorem rule=eq_conditional_intro(g,p,boolean.True,select);
 return proof_rewrite_arguments(rule,rounded,proof_refl(eq_value(p,boolean.True)));
}
static Symbol bt_triple(Symbol a,Symbol b,Symbol c){return term(boolean.Pair,a,term(boolean.Pair,b,c));}
static Symbol bt_formula(Symbol less,Symbol a,Symbol b,Symbol c){return term(boolean.Impl,both(term(less,a,b),term(less,b,c)),term(less,a,c));}
typedef struct {DefinitionState*s;Symbol less,len,normal,tail,cons,tag;Theorem cons_rule;} BitTrans;
static BitTrans*bt_active;
static Symbol bt_predicate(BitTrans*p,Symbol n){
 Symbol w=context.Bvar0,a=unary(boolean.P0,w),r=unary(boolean.P1,w),b=unary(boolean.P0,r),c=unary(boolean.P1,r);
 return quant_all(term(boolean.Impl,eq_value(unary(p->len,b),ctx_lift(n)),eq_value(bt_formula(p->less,a,b,c),boolean.True)));
}
static Theorem bt_absurd(Theorem fact,Symbol target){
 return logic_contradiction(fact,logic_from_truth(get_thm(fact)->x,
  proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)))),target);
}
static Theorem bt_head_rule(BitTrans*p,Symbol a,Symbol b,Symbol c){
 Symbol ab=term(p->tag,a,b),bc=term(p->tag,b,c),g=both(ab,bc);
 Theorem left=logic_rewrite(logic_extract(g,ab),opened(p->tag,a,b)),right=logic_rewrite(logic_extract(g,bc),opened(p->tag,b,c));
 Theorem impossible=logic_eq_transitive(logic_eq_symmetry(logic_and_left(right)),logic_and_right(left));
 impossible=logic_rewrite(impossible,bc_rule(p->s,"eq-false-true",eq_value(boolean.False,boolean.True),boolean.False));
 return proof_equation(bt_absurd(impossible,term(p->tag,a,c)));
}
static Theorem bt_right_nonempty(BitTrans*p,Symbol a,Symbol b,Theorem less){
 Symbol g=get_thm(less)->x,same=eq_value(unary(p->len,b),boolean.False),h=both(g,same);
 Theorem bv=list_empty_from_length(p->s,b,logic_extract(h,same)),av=bc_under(h,proof_refl(unary(p->normal,a)));
 Theorem no=bt_views(p->s,a,b,av,bv);
 no=bc_eq_chain(no,bc_under(h,bt_empty_right(p->s,unary(p->normal,a))));
 Theorem contradiction=bt_rewrite(logic_weaken(h,less),no);
 Theorem deny=logic_curry(contradiction);
 return logic_rewrite(deny,boolean_equation(term(boolean.Impl,same,boolean.False),unary(boolean.Not,same),1,&same));
}
static Theorem bt_cons_view(BitTrans*p,Symbol a,Symbol b){
 ThmBody x=view(a,p->cons),y=view(b,p->cons);
 Theorem raw=proof_equation(proof_template_instantiate(p->cons_rule,term(boolean.Pair,x.x,x.y),term(boolean.Pair,y.x,y.y)));
 Symbol tail=both(eq_value(x.x,y.x),term(p->less,x.y,y.y));
 return bc_chain(raw,proof_symm(proof_congruence(boolean.Or,opened(p->tag,x.x,y.x),proof_refl(tail))));
}
static Theorem bt_base(BitTrans*p){
 Symbol all=bt_predicate(p,boolean.False),w=fol_witness(all,false),a=unary(boolean.P0,w),r=unary(boolean.P1,w),b=unary(boolean.P0,r),c=unary(boolean.P1,r);
 ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol g=both(boolean.True,row.x),premise=both(term(p->less,a,b),term(p->less,b,c)),h=both(g,premise);
 Theorem bzero=list_empty_from_length(p->s,b,logic_extract(h,row.x)),same=bt_views(p->s,a,b,bc_under(h,proof_refl(unary(p->normal,a))),bzero);
 same=bc_eq_chain(same,bc_under(h,bt_empty_right(p->s,unary(p->normal,a))));
 Theorem contradiction=bt_rewrite(logic_extract(h,term(p->less,a,b)),same);
 Theorem out=bt_absurd(contradiction,term(p->less,a,c));
 out=bt_exact_truth(logic_curry(out));out=fol_align_conclusion(out,row.y);
 return logic_close(fol_all_intro(all,logic_curry(out)));
}
static Theorem bt_induction_step(Symbol n,Theorem number,Theorem hypothesis){
 BitTrans*p=bt_active;DefinitionState*s=p->s;Symbol next=unary(require_successor(s),n),all=bt_predicate(p,next),
  w=fol_witness(all,false),a=unary(boolean.P0,w),r=unary(boolean.P1,w),b=unary(boolean.P0,r),c=unary(boolean.P1,r);
 ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol g=both(get_thm(number)->x,row.x),premise=both(term(p->less,a,b),term(p->less,b,c)),h=both(g,premise),
  azero=eq_value(unary(p->len,a),boolean.False);
 Theorem lab=logic_extract(h,term(p->less,a,b)),lbc=logic_extract(h,term(p->less,b,c));
 Theorem bp=bt_right_nonempty(p,a,b,lab),cp=bt_right_nonempty(p,b,c,lbc),answers[2];
 for(unsigned i=0;i<2;++i){
  Symbol hg=both(h,i?unary(boolean.Not,azero):azero);
  if(!i){
   Theorem av=list_empty_from_length(s,a,logic_extract(hg,azero)),cv=bc_under(hg,proof_refl(unary(p->normal,c)));
   Theorem eq=bt_views(s,a,c,av,cv);
   Theorem left=bt_empty_left(s,unary(p->normal,c));
   left=bc_chain(left,proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,list_equation(s,"list-length-normalized",c,Y),proof_refl(boolean.False))));
   eq=bc_eq_chain(eq,bc_under(hg,left));answers[i]=bt_rewrite(logic_weaken(hg,cp),logic_eq_symmetry(eq));
  }else{
   Theorem ad=bt_decompose(s,a,logic_extract(hg,unary(boolean.Not,azero))),bd=bt_decompose(s,b,logic_weaken(hg,bp)),cd=bt_decompose(s,c,logic_weaken(hg,cp));
   Theorem av=logic_and_right(ad),bv=logic_and_right(bd),cv=logic_and_right(cd);
   Symbol aa=view(get_thm(av)->y,equality_axioms.Eq).y,bb=view(get_thm(bv)->y,equality_axioms.Eq).y,cc=view(get_thm(cv)->y,equality_axioms.Eq).y;
   ThmBody ac=view(aa,p->cons),bc=view(bb,p->cons),ccc=view(cc,p->cons);
   Theorem lengths=bc_eq_chain(logic_eq_symmetry(logic_and_left(bd)),logic_extract(hg,row.x));
   lengths=bt_use(bc_law(s,"successor-injective",false,unary(p->len,bc.y),n),lengths);
   Theorem ih=fol_all_eliminate(logic_weaken(hg,hypothesis),bt_triple(ac.y,bc.y,ccc.y));
   ThmBody hyp=view(get_thm(ih)->y,boolean.Impl);
   ih=logic_apply(ih,fol_align_conclusion(lengths,hyp.x));
   ih=bt_rewrite(logic_from_truth(hg,proof_refl(boolean.True)),logic_eq_symmetry(ih));
   ih=fol_align_conclusion(ih,bt_formula(p->less,ac.y,bc.y,ccc.y));
   Theorem ht=logic_from_truth(hg,bt_head_rule(p,ac.x,bc.x,ccc.x));
   Theorem lex=four_color_lex_transitive(p->tag,p->less,term(boolean.Pair,ac.x,ac.y),term(boolean.Pair,bc.x,bc.y),term(boolean.Pair,ccc.x,ccc.y),ht,ih);
   Theorem abeq=bc_eq_chain(bt_views(s,a,b,av,bv),bc_under(hg,bt_cons_view(p,aa,bb)));
   Theorem bceq=bc_eq_chain(bt_views(s,b,c,bv,cv),bc_under(hg,bt_cons_view(p,bb,cc)));
   Theorem ab=bt_rewrite(logic_weaken(hg,lab),abeq),bcf=bt_rewrite(logic_weaken(hg,lbc),bceq);
   ThmBody wanted=view(get_thm(lex)->y,boolean.Impl);
   Theorem out=logic_apply(lex,fol_align_conclusion(bool_implications_conjoin(ab,bcf),wanted.x));
   Theorem aceq=bc_eq_chain(bt_views(s,a,c,av,cv),bc_under(hg,bt_cons_view(p,aa,cc)));
   answers[i]=bt_rewrite(out,logic_eq_symmetry(aceq));
  }
 }
 Theorem out=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(azero))),answers[0],answers[1]);
 out=bt_exact_truth(logic_curry(out));out=fol_align_conclusion(out,row.y);
 return fol_all_intro(all,logic_curry(out));
}
static Theorem bt_build_transitive(void*data){
 DefinitionState*s=data;BitTrans p={.s=s};p.less=four_color_ordered_require(s,OT_BIT_LESS);p.len=require_list_length(s);
 p.normal=require_to_list(s);p.tail=require_list_tail(s);p.cons=require_list_cons(s);p.tag=both(eq_value(X,boolean.False),eq_value(Y,boolean.True));
 Symbol a=boolean.P0,r=boolean.P1,b=unary(boolean.P0,r),c=unary(boolean.P1,r),
  ax=boolean.P0,ay=boolean.P1,bx=unary(boolean.P0,Y),by=unary(boolean.P1,Y);
 p.cons_rule=four_color_bit_cons(s,term(p.less,term(p.cons,ax,ay),term(p.cons,bx,by)),term(boolean.Or,both(eq_value(ax,boolean.False),eq_value(bx,boolean.True)),both(eq_value(ax,bx),term(p.less,ay,by))));
 (void)bt_normal(s,X,Y);(void)bt_empty_right(s,X);(void)bc_law(s,"successor-injective",false,X,Y);
 (void)bc_law(s,"nat-weak-induction",false,X,Y);(void)list_truth(s,"list-nonempty-decomposition",X,Y);
 Symbol norm=require_to_nat(s),nat=require_natural(s),ord=require_successor(s),app=require_graph_apply(s);
 FolOperator ops[]={{p.less,0,2},{p.len,0,1},{p.normal,0,1},{p.tail,0,1},{p.cons,0,2},{p.tag,0,2},{norm,0,1},{nat,0,1},{ord,0,1},{app,0,2}};
 FolFold folds[10];fol_operators_begin(folds,10,ops);
 Theorem base=proof_equation(bt_base(&p));BitTrans*saved=bt_active;bt_active=&p;
 Theorem all=arithmetic_natural_induction(s,bt_predicate(&p,context.Bvar0),base,bt_induction_step,norm);bt_active=saved;
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,proof_equation(all)),unary(p.len,b));
 ThmBody premise=view(get_thm(at)->y,boolean.Impl);
 at=logic_apply(at,fol_align_conclusion(logic_from_truth(boolean.True,list_truth(s,"list-length-natural",b,Y)),premise.x));
 at=fol_all_eliminate(at,bt_triple(a,b,c));premise=view(get_thm(at)->y,boolean.Impl);
 at=logic_apply(at,fol_align_conclusion(logic_from_truth(boolean.True,proof_equation(eq_reflexive(unary(p.len,b)))),premise.x));
 Theorem result=exact(logic_close(at));fol_operators_end(folds,10);return result;
}
Theorem four_color_bit_transitive(DefinitionState*s,Symbol lhs,Symbol rhs){
 return lemma_require("lemma.fourcolor.bit.transitive.v1",(ThmBody){lhs,rhs,X,Y},bt_build_transitive,s);
}
