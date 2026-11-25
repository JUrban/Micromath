#include "internal.h"
#include "structural-laws.h"
#include "order-internal.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/bulk-tables.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"

/* Numeric ranges do not assert sortedness or uniqueness. The query proof
 * follows the seeded recurrence and uses only normalized extrema. */
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol low(Symbol a){return p0(p1(a));}
static Symbol high(Symbol a){return p1(p1(a));}
static Symbol rebase(Symbol a){return ctx_comp(a,ctx_keep(context.Tail));}
static Symbol observed(Symbol a){return eq_value(ite_round(a),boolean.True);}
static Theorem chain(Theorem a,Theorem b){
 a=proof_equation(a);b=proof_equation(b);ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(proof_equation(t))));}
static Theorem eqchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem apply(Theorem rule,Theorem fact){
 return logic_apply(rule,fol_align_conclusion(fact,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem use(Theorem rule,Theorem fact){return apply(logic_from_truth(get_thm(fact)->x,proof_equation(rule)),fact);}
static Theorem rewrite(Theorem fact,Theorem equality){
 return logic_eq_rewrite(fol_align_conclusion(fact,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}
static Theorem exact(Theorem t){
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem law(DefinitionState*s,const char*name,bool arith,Symbol a,Symbol b){
 const DefinitionChallenge*c=arith?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arith?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 return proof_equation(proof_template_instantiate(chain(t,opened(definition_require(s,&c->recipe),X,Y)),a,b));
}
static Theorem selected(Theorem yes,Symbol a,Symbol b){
 Symbol c=get_thm(yes)->y;
 Theorem t=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 return use(proof_equation(eq_conditional_intro(c,ite(c,a,b),a,t)),logic_rewrite(yes,logic_proposition(c)));
}
static Theorem select_no(Theorem no,Symbol c,Symbol a,Symbol b){
 return eqchain(under(get_thm(no)->x,proof_symm(ite_swap(c,b,a))),selected(no,b,a));
}
static Theorem observation_binary(Symbol op,Symbol a,Symbol b){
 Theorem t=chain(eq_round_true(term(op,a,b)),ite_round_boolean(op,a,b));
 return chain(t,proof_congruence(op,proof_symm(eq_round_true(a)),proof_symm(eq_round_true(b))));
}
typedef struct {
 DefinitionState*s;Symbol rec,range,join,leaf,lt,at,count,row,nat,norm,succ,su,len,seed,body;
 Theorem count_step,count_zero,extrema,interval;
} RangeQuery;
static Theorem normal(RangeQuery*p,Symbol a,Theorem na){return use(law(p->s,"to-nat-identity",true,a,Y),na);}
static Theorem successor(RangeQuery*p,Symbol a,Theorem na){
 return eqchain(under(get_thm(na)->x,opened(p->su,a,a)),fol_object_congruence(normal(p,a,na),unary(p->succ,context.Bvar0)));
}
static Theorem trans(RangeQuery*p,Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc){
 return use(four_color_natural_order_rule(p->s,p->lt,pair(a,pair(b,c)),true),bool_implications_conjoin(ab,bc));
}
static Theorem negate_last(Theorem contradiction){
 Theorem t=logic_curry(contradiction);Symbol p=view(get_thm(t)->y,boolean.Impl).x;
 return logic_rewrite(t,boolean_equation(get_thm(t)->y,unary(boolean.Not,p),1,&p));
}
static Theorem argument(Symbol op,Theorem eq,Symbol fixed,bool second){
 return fol_object_congruence(eq,term(op,second?ctx_lift(fixed):context.Bvar0,second?context.Bvar0:ctx_lift(fixed)));
}
static Theorem distinct(RangeQuery*p,Symbol a,Symbol b,Theorem less){
 Symbol g=get_thm(less)->x,e=eq_value(a,b),h=both(g,e);
 Theorem moved=fol_object_congruence(logic_extract(h,e),term(p->lt,context.Bvar0,ctx_lift(b)));
 Theorem self=rewrite(logic_weaken(h,less),moved),no=logic_from_truth(h,four_color_natural_order_rule(p->s,p->lt,b,false));
 return negate_last(logic_contradiction(self,no,boolean.False));
}
static Theorem total(RangeQuery*p,Symbol a,Symbol b,Theorem na,Theorem nb){
 Theorem oa=logic_and_left(logic_rewrite(na,opened(p->nat,a,a))),ob=logic_and_left(logic_rewrite(nb,opened(p->nat,b,b)));
 Theorem all=use(law(p->s,"ordinal-comparison",false,a,b),bool_implications_conjoin(oa,ob));
 Theorem ab=eqchain(under(get_thm(na)->x,opened(p->lt,a,b)),logic_eq_argument(sets.In,normal(p,b,nb),a,true));
 Theorem ba=eqchain(under(get_thm(na)->x,opened(p->lt,b,a)),logic_eq_argument(sets.In,normal(p,a,na),b,true));
 Theorem right=logic_eq_argument(boolean.Or,logic_eq_symmetry(ba),eq_value(a,b),true);
 Theorem change=logic_eq_congruence(boolean.Or,logic_eq_symmetry(ab),right);
 return rewrite(all,change);
}
/* A min/max step retains both operand bounds. This fixed lemma is prepared
 * once; each prefix step merely specializes it. No list is inspected here. */
static Symbol extrema_formula(RangeQuery*p,Symbol a,Symbol b,Symbol q){
 Symbol ab=term(p->lt,a,b),mn=ite(ab,a,b),mx=ite(ab,b,a);
 Symbol lower=term(boolean.Impl,term(p->lt,q,mn),both(term(p->lt,q,a),term(p->lt,q,b))),
  upper=term(boolean.Impl,term(p->lt,mx,q),both(term(p->lt,a,q),term(p->lt,b,q)));
 return term(boolean.Impl,both(unary(p->nat,a),unary(p->nat,b)),both(lower,upper));
}
static Theorem extrema_build(void*data){
 RangeQuery*p=data;Symbol a=p0(X),b=p1(X),q=Y,ab=term(p->lt,a,b),ba=term(p->lt,b,a),same=eq_value(a,b),
  g=both(unary(p->nat,a),unary(p->nat,b));
 Theorem comparison=total(p,a,b,logic_extract(g,unary(p->nat,a)),logic_extract(g,unary(p->nat,b)));
 Theorem result[3];
 for(unsigned i=0;i<3;++i){
  Symbol branch=i?both(both(g,term(boolean.Or,same,ba)),i==1?same:ba):both(g,ab);
  Theorem mn,mx;
  if(i==0){mn=selected(logic_extract(branch,ab),a,b);mx=selected(logic_extract(branch,ab),b,a);}
  else if(i==1){
   Theorem e=logic_extract(branch,same);
   mn=fol_object_congruence(e,ite(term(p->lt,context.Bvar0,ctx_lift(b)),context.Bvar0,ctx_lift(b)));
   mn=eqchain(mn,under(branch,ite_diagonal(term(p->lt,b,b),b)));
   mx=fol_object_congruence(e,ite(term(p->lt,context.Bvar0,ctx_lift(b)),ctx_lift(b),context.Bvar0));
   mx=eqchain(mx,under(branch,ite_diagonal(term(p->lt,b,b),b)));
  }else{
   Symbol h=both(branch,ab);
   Theorem self=trans(p,a,b,a,logic_extract(h,ab),logic_extract(h,ba));
   Theorem no=negate_last(logic_contradiction(self,logic_from_truth(h,four_color_natural_order_rule(p->s,p->lt,a,false)),boolean.False));
   mn=select_no(no,ab,a,b);mx=select_no(no,ab,b,a);
  }
  Theorem sides[2];
  for(unsigned upper=0;upper<2;++upper){
   Symbol value=ite(ab,upper?b:a,upper?a:b),c=upper?term(p->lt,value,q):term(p->lt,q,value),h=both(branch,c);
   Theorem move=argument(p->lt,logic_weaken(h,upper?mx:mn),q,!upper);
   Theorem have=rewrite(logic_extract(h,c),move),left,right;
   if(i==1){
    right=have;Theorem e=logic_eq_symmetry(logic_extract(h,same));
    left=rewrite(have,argument(p->lt,e,q,!upper));
   }else if((i==0&&!upper)||(i==2&&upper)){
    left=have;right=upper?trans(p,b,a,q,logic_extract(h,ba),have):trans(p,q,a,b,have,logic_extract(h,ab));
   }else{
    right=have;left=upper?trans(p,a,b,q,logic_extract(h,ab),have):trans(p,q,b,a,have,logic_extract(h,ba));
   }
   sides[upper]=logic_curry(bool_implications_conjoin(left,right));
  }
  result[i]=bool_implications_conjoin(sides[0],sides[1]);
 }
 Theorem tail=logic_or_cases(logic_extract(both(g,term(boolean.Or,same,ba)),term(boolean.Or,same,ba)),result[1],result[2]);
 return proof_equation(logic_or_cases(comparison,result[0],tail));
}
static Theorem extrema_at(RangeQuery*p,Symbol a,Symbol b,Symbol q,Theorem na,Theorem nb,bool upper,Theorem bound){
 Theorem t=proof_equation(proof_template_instantiate(p->extrema,pair(a,b),q));
 t=use(t,bool_implications_conjoin(na,nb));
 return apply(upper?logic_and_right(t):logic_and_left(t),bound);
}
static Symbol weak(RangeQuery*p,Symbol a,Symbol b){return term(boolean.Or,eq_value(a,b),term(p->lt,a,b));}
static Theorem weak_trans(RangeQuery*p,Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc){
 ab=fol_align_conclusion(ab,weak(p,a,b));bc=fol_align_conclusion(bc,weak(p,b,c));
 Symbol g=get_thm(ab)->x,eqab=eq_value(a,b),ltab=term(p->lt,a,b),eqbc=eq_value(b,c),ltbc=term(p->lt,b,c);
 Symbol h=both(g,eqab);
 Theorem equal=rewrite(logic_weaken(h,bc),fol_object_congruence(logic_eq_symmetry(logic_extract(h,eqab)),weak(p,context.Bvar0,ctx_lift(c))));
 Symbol j=both(g,ltab),je=both(j,eqbc),jl=both(j,ltbc);
 Theorem changed=rewrite(logic_extract(je,ltab),argument(p->lt,logic_extract(je,eqbc),a,true));
 changed=logic_or_intro(changed,eq_value(a,c),true);
 Theorem strict=trans(p,a,b,c,logic_extract(jl,ltab),logic_extract(jl,ltbc));strict=logic_or_intro(strict,eq_value(a,c),true);
 return logic_or_cases(ab,fol_align_conclusion(equal,weak(p,a,c)),logic_or_cases(logic_weaken(j,bc),changed,strict));
}
static Theorem weak_antisym(RangeQuery*p,Symbol a,Symbol b,Theorem ab,Theorem ba){
 ab=fol_align_conclusion(ab,weak(p,a,b));ba=fol_align_conclusion(ba,weak(p,b,a));
 Symbol g=get_thm(ab)->x,e=eq_value(a,b),l=term(p->lt,a,b),h=both(g,l),r=term(p->lt,b,a),er=eq_value(b,a);
 Symbol he=both(h,er),hr=both(h,r);
 Theorem self=trans(p,a,b,a,logic_extract(hr,l),logic_extract(hr,r));
 Theorem bad=logic_contradiction(self,logic_from_truth(hr,four_color_natural_order_rule(p->s,p->lt,a,false)),e);
 Theorem tail=logic_or_cases(logic_weaken(h,ba),logic_eq_symmetry(logic_extract(he,er)),bad);
 return logic_or_cases(ab,logic_extract(both(g,e),e),tail);
}
static Symbol order_formula(RangeQuery*p,Symbol a,Symbol b){
 Symbol ab=term(p->lt,a,b),mn=ite(ab,a,b),mx=ite(ab,b,a);
 return term(boolean.Impl,both(unary(p->nat,a),unary(p->nat,b)),
  both(both(weak(p,mn,a),weak(p,mn,b)),both(weak(p,a,mx),weak(p,b,mx))));
}
static Theorem order_build(void*data){
 RangeQuery*p=data;Symbol a=X,b=Y,ab=term(p->lt,a,b),ba=term(p->lt,b,a),e=eq_value(a,b),
  g=both(unary(p->nat,a),unary(p->nat,b));
 Theorem comparison=total(p,a,b,logic_extract(g,unary(p->nat,a)),logic_extract(g,unary(p->nat,b))),cases[3];
 for(unsigned i=0;i<3;++i){
  Symbol h=i?both(both(g,term(boolean.Or,e,ba)),i==1?e:ba):both(g,ab);
  Theorem lo,hi,lower,upper;
  if(i==0){
   lo=selected(logic_extract(h,ab),a,b);hi=selected(logic_extract(h,ab),b,a);
   lower=upper=logic_or_intro(logic_extract(h,ab),e,true);
  }else if(i==1){
   Theorem change=logic_extract(h,e);
   lo=fol_object_congruence(change,ite(term(p->lt,context.Bvar0,ctx_lift(b)),context.Bvar0,ctx_lift(b)));
   lo=eqchain(lo,under(h,ite_diagonal(term(p->lt,b,b),b)));
   hi=fol_object_congruence(change,ite(term(p->lt,context.Bvar0,ctx_lift(b)),ctx_lift(b),context.Bvar0));
   hi=eqchain(hi,under(h,ite_diagonal(term(p->lt,b,b),b)));
   lower=logic_or_intro(logic_eq_symmetry(change),ba,false);upper=logic_or_intro(change,ab,false);
  }else{
   Symbol k=both(h,ab);Theorem self=trans(p,a,b,a,logic_extract(k,ab),logic_extract(k,ba));
   Theorem no=negate_last(logic_contradiction(self,logic_from_truth(k,four_color_natural_order_rule(p->s,p->lt,a,false)),boolean.False));
   lo=select_no(no,ab,a,b);hi=select_no(no,ab,b,a);
   lower=upper=logic_or_intro(logic_extract(h,ba),eq_value(b,a),true);
  }
  Theorem aa=logic_or_intro(under(h,proof_refl(a)),term(p->lt,a,a),false),bb=logic_or_intro(under(h,proof_refl(b)),term(p->lt,b,b),false);
  Theorem bounds[4]={i==0?aa:lower,i==0?lower:bb,i==0?upper:(i==1?upper:aa),i==0?bb:(i==1?bb:upper)};
  for(unsigned j=0;j<4;++j){
   bool up=j>=2;Symbol fixed=(j%2)?b:a;
   Theorem change=fol_object_congruence(logic_eq_symmetry(up?hi:lo),up?weak(p,ctx_lift(fixed),context.Bvar0):weak(p,context.Bvar0,ctx_lift(fixed)));
   bounds[j]=rewrite(bounds[j],change);
  }
  cases[i]=bool_implications_conjoin(bool_implications_conjoin(bounds[0],bounds[1]),bool_implications_conjoin(bounds[2],bounds[3]));
 }
 Theorem tail=logic_or_cases(logic_extract(both(g,term(boolean.Or,e,ba)),term(boolean.Or,e,ba)),cases[1],cases[2]);
 return proof_equation(logic_or_cases(comparison,cases[0],tail));
}
static Symbol interval_formula(RangeQuery*p,Symbol a,Symbol b,Symbol c,Symbol q){
 Symbol mn=ite(term(p->lt,a,c),a,c),mx=ite(term(p->lt,b,c),c,b),
  guard=both(both(unary(p->nat,a),unary(p->nat,b)),both(unary(p->nat,c),weak(p,a,b))),
  collapse=both(eq_value(mn,q),eq_value(mx,q)),result=both(both(eq_value(a,q),eq_value(b,q)),eq_value(c,q));
 return term(boolean.Impl,guard,both(weak(p,mn,mx),term(boolean.Impl,collapse,result)));
}
static Theorem interval_build(void*data){
 RangeQuery*p=data;Symbol a=p0(X),b=p1(X),c=p0(Y),q=p1(Y),
  mn=ite(term(p->lt,a,c),a,c),mx=ite(term(p->lt,b,c),c,b),
  guard=both(both(unary(p->nat,a),unary(p->nat,b)),both(unary(p->nat,c),weak(p,a,b)));
 Theorem order=lemma_require("lemma.fourcolor.range.extrema-order.v1",(ThmBody){boolean.True,order_formula(p,X,Y),X,Y},order_build,p);
 Theorem ac=use(proof_equation(proof_template_instantiate(order,a,c)),bool_implications_conjoin(logic_extract(guard,unary(p->nat,a)),logic_extract(guard,unary(p->nat,c)))),
  bc=use(proof_equation(proof_template_instantiate(order,b,c)),bool_implications_conjoin(logic_extract(guard,unary(p->nat,b)),logic_extract(guard,unary(p->nat,c))));
 Theorem la=logic_and_left(logic_and_left(ac)),lc=logic_and_right(logic_and_left(ac)),
  bu=logic_and_left(logic_and_right(bc)),cu=logic_and_right(logic_and_right(bc)),ab=logic_extract(guard,weak(p,a,b));
 Theorem lb=weak_trans(p,mn,a,b,la,ab),au=weak_trans(p,a,b,mx,ab,bu),bounds=weak_trans(p,mn,b,mx,lb,bu);
 Symbol collapse=both(eq_value(mn,q),eq_value(mx,q)),g=both(guard,collapse);
 Theorem lower[3]={la,lb,lc},upper[3]={au,bu,cu},eqs[3];Symbol values[3]={a,b,c};
 for(unsigned i=0;i<3;++i){
  Symbol v=values[i];Theorem left=rewrite(logic_weaken(g,lower[i]),fol_object_congruence(logic_extract(g,eq_value(mn,q)),weak(p,context.Bvar0,ctx_lift(v)))),
   right=rewrite(logic_weaken(g,upper[i]),fol_object_congruence(logic_extract(g,eq_value(mx,q)),weak(p,ctx_lift(v),context.Bvar0)));
  eqs[i]=weak_antisym(p,v,q,right,left);
 }
 return proof_equation(bool_implications_conjoin(bounds,logic_curry(bool_implications_conjoin(bool_implications_conjoin(eqs[0],eqs[1]),eqs[2]))));
}
static RangeQuery prepare(DefinitionState*s){
 RangeQuery p={.s=s,.rec=require_natural_recursion(s),.range=four_color_numeric_range_require(s,NR_RANGE),
  .join=four_color_numeric_range_require(s,NR_JOIN),.leaf=four_color_numeric_range_require(s,NR_LEAF),
  .lt=four_color_structure_require(s,SC_LT),.at=four_color_structure_require(s,SC_AT),
  .count=four_color_structure_require(s,SC_COUNT),.row=four_color_structure_require(s,SC_COUNT_ROW),
  .nat=require_natural(s),.norm=require_to_nat(s),.succ=require_successor(s),.su=require_natural_successor(s),.len=require_list_length(s)};
 const char*deps[]={"nat-recursion-zero","nat-recursion-successor","nat-weak-induction","nat-zero","nat-successor","nat-predecessor","ordinal-comparison"};
 for(size_t i=0;i<sizeof deps/sizeof*deps;++i)(void)law(s,deps[i],false,X,Y);
 (void)law(s,"to-nat-identity",true,X,Y);(void)law(s,"to-nat-closed",true,X,Y);
 Symbol n=unary(p.norm,X),c=term(p.count,n,Y);
 p.count_step=four_color_structural_law(s,"4-step",term(p.count,unary(p.su,X),Y),ite(term(p.row,n,Y),unary(p.su,c),c));
 p.count_zero=four_color_structural_law(s,"4-zero",term(p.count,boolean.False,Y),boolean.False);
 FolOperator ops[]={{p.nat,0,1},{p.norm,0,1},{p.lt,0,2}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Symbol formula=extrema_formula(&p,p0(X),p1(X),Y);
 p.extrema=lemma_require("lemma.fourcolor.range.extrema-exterior.v1",(ThmBody){boolean.True,formula,X,Y},extrema_build,&p);
 formula=interval_formula(&p,p0(X),p1(X),p0(Y),p1(Y));
 p.interval=lemma_require("lemma.fourcolor.range.join-interval.v1",(ThmBody){boolean.True,formula,X,Y},interval_build,&p);
 fol_operators_end(folds,3);return p;
}
static RangeQuery *active;
static Symbol run(RangeQuery*p,Symbol n){return term(p->rec,pair(p->seed,n),p->body);}
static Symbol outside(RangeQuery*p,Symbol q,Symbol r){return term(boolean.Or,term(p->lt,q,low(r)),term(p->lt,high(r),q));}
static Symbol claim(RangeQuery*p,Symbol n,Symbol r,Symbol data){
 Symbol total=term(p->count,unary(p->succ,n),pair(p0(data),p1(data)));
 Symbol full=term(boolean.Impl,both(eq_value(low(r),p1(data)),eq_value(high(r),p1(data))),eq_value(total,unary(p->succ,n)));
 return term(boolean.Impl,observed(p0(r)),both(weak(p,low(r),high(r)),both(term(boolean.Impl,outside(p,p1(data),r),eq_value(total,boolean.False)),full)));
}
static Symbol predicate(RangeQuery*p){
 Symbol b=context.Bvar0,r=term(p->rec,pair(ctx_lift(p->seed),b),rebase(p->body));
 return claim(p,b,r,ctx_lift(X));
}
static Theorem count_step(RangeQuery*p,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x,b=context.Bvar0,data=pair(p0(X),p1(X)),old=term(p->count,n,data);
 Theorem t=logic_eq_symmetry(fol_object_congruence(successor(p,n,number),term(p->count,b,ctx_lift(data))));
 t=eqchain(t,under(g,proof_equation(proof_template_instantiate(p->count_step,n,data))));
 Symbol before=term(p->count,b,ctx_lift(data)),body=ite(term(p->row,b,ctx_lift(data)),unary(p->su,before),before);
 t=eqchain(t,fol_object_congruence(normal(p,n,number),body));
 Theorem row=opened(p->row,n,data);row=chain(row,fol_equal(get_thm(row)->f,eq_value(term(p->at,p0(X),n),p1(X))));
 return eqchain(t,under(g,ite_rewrite(row,proof_refl(unary(p->su,old)),proof_refl(old))));
}
static Theorem count_avoids(RangeQuery*p,Symbol n,Theorem number,Theorem different,Theorem previous){
 Symbol c=eq_value(term(p->at,p0(X),n),p1(X)),old=term(p->count,n,pair(p0(X),p1(X)));
 Theorem t=count_step(p,n,number);
 t=eqchain(t,select_no(different,c,unary(p->su,old),old));return eqchain(t,previous);
}
static Theorem normal_number(RangeQuery*p,Symbol value,Theorem normalized){
 Theorem closed=logic_from_truth(get_thm(normalized)->x,law(p->s,"to-nat-closed",true,value,Y));
 return rewrite(closed,fol_object_congruence(normalized,unary(p->nat,context.Bvar0)));
}
static Theorem range_step(RangeQuery*p,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x;
 Theorem t=use(law(p->s,"nat-recursion-successor",false,pair(p->seed,n),p->body),number);
 ThmBody e=view(get_thm(t)->y,equality_axioms.Eq),call=view(e.y,context.Let);
 t=eqchain(t,under(g,fol_value(call.x,call.y)));
 Symbol old=run(p,n),item=term(p->at,p0(X),unary(p->su,n)),leaf=unary(p->leaf,item),joined=term(p->join,old,leaf);
 t=fol_align_conclusion(t,eq_value(run(p,unary(p->succ,n)),joined));
 t=eqchain(t,under(g,opened(p->join,old,leaf)));
 // Normalize the next index, but keep the old prefix folded.
 Symbol b=context.Bvar0,l=unary(p->leaf,term(p->at,ctx_lift(p0(X)),b)),a=ctx_lift(old),
  join=pair(both(p0(a),p0(l)),pair(ite(term(p->lt,low(a),low(l)),low(a),low(l)),ite(term(p->lt,high(a),high(l)),high(l),high(a))));
 return eqchain(t,fol_object_congruence(successor(p,n,number),join));
}
static Theorem leaf_view(RangeQuery*p,Symbol item){
 Symbol v=unary(p->norm,item),record=pair(eq_value(item,v),pair(v,v));
 Theorem t=opened(p->leaf,item,item);return chain(t,fol_equal(get_thm(t)->f,record));
}
static Theorem prefix_step(Symbol n,Theorem number,Theorem hypothesis){
 RangeQuery*p=active;Symbol sn=unary(p->succ,n),old=run(p,n),next=run(p,sn),flag=observed(p0(next)),
  base=get_thm(number)->x,g=both(base,flag),item=term(p->at,p0(X),sn),leaf=unary(p->leaf,item),q=p1(X),
  flags=both(p0(old),p0(leaf));
 Theorem step=range_step(p,n,logic_weaken(g,number));
 Theorem fview=fol_object_congruence(step,observed(p0(context.Bvar0)));
 fview=fol_align_conclusion(fview,eq_value(flag,observed(flags)));
 Theorem parts=rewrite(logic_extract(g,flag),fview);parts=logic_rewrite(parts,observation_binary(boolean.And,p0(old),p0(leaf)));
 Theorem oldflag=logic_and_left(parts),leafflag=logic_and_right(parts);
 Theorem lv=leaf_view(p,item),ev=proof_diagonal_congruence(boolean.P0,lv);
 ev=chain(ev,fol_equal(get_thm(ev)->f,eq_value(item,unary(p->norm,item))));
 Theorem ob=proof_congruence(equality_axioms.Eq,ite_rewrite(ev,proof_refl(boolean.True),proof_refl(boolean.False)),proof_refl(boolean.True));
 ob=chain(ob,eq_round_true(eq_value(item,unary(p->norm,item))));
 ob=chain(ob,proof_symm(logic_proposition(eq_value(item,unary(p->norm,item)))));
 Theorem item_normal=logic_eq_symmetry(logic_rewrite(leafflag,ob));
 Theorem normal_old=four_color_range_prefix_normalized(p->s,p0(X),n,logic_weaken(g,number));
 Theorem nlo=fol_object_congruence(normal_old,low(context.Bvar0)),nhi=fol_object_congruence(normal_old,high(context.Bvar0));
 nlo=fol_align_conclusion(nlo,eq_value(unary(p->norm,low(old)),low(old)));
 nhi=fol_align_conclusion(nhi,eq_value(unary(p->norm,high(old)),high(old)));
 Theorem na=normal_number(p,low(old),nlo),nb=normal_number(p,high(old),nhi),ni=normal_number(p,item,item_normal);
 Theorem ends=proof_diagonal_congruence(boolean.P1,lv);
 ends=chain(ends,fol_equal(get_thm(ends)->f,pair(unary(p->norm,item),unary(p->norm,item))));
 Theorem lowleaf=eqchain(under(g,chain(proof_diagonal_congruence(boolean.P0,ends),fol_equal(p0(pair(unary(p->norm,item),unary(p->norm,item))),unary(p->norm,item)))),item_normal);
 Theorem highleaf=eqchain(under(g,chain(proof_diagonal_congruence(boolean.P1,ends),fol_equal(p1(pair(unary(p->norm,item),unary(p->norm,item))),unary(p->norm,item)))),item_normal);
 Theorem ih=apply(fol_align_conclusion(logic_weaken(g,hypothesis),claim(p,n,old,X)),oldflag);
 Symbol ext=outside(p,q,next),h=both(g,ext),mn=ite(term(p->lt,low(old),low(leaf)),low(old),low(leaf)),
  mx=ite(term(p->lt,high(old),high(leaf)),high(leaf),high(old)),l=term(p->lt,q,mn),r=term(p->lt,mx,q);
 Theorem exterior=rewrite(logic_extract(h,ext),fol_object_congruence(logic_weaken(h,step),outside(p,ctx_lift(q),context.Bvar0)));
 exterior=fol_align_conclusion(exterior,term(boolean.Or,l,r));Theorem cases[2];
 for(unsigned upper=0;upper<2;++upper){
  Symbol branch=both(h,upper?r:l),a=upper?high(old):low(old);
  Theorem bound=logic_extract(branch,upper?r:l),value=logic_weaken(branch,upper?highleaf:lowleaf);
  Symbol selected_body=ite(term(p->lt,ctx_lift(a),context.Bvar0),upper?context.Bvar0:ctx_lift(a),upper?ctx_lift(a):context.Bvar0);
  Theorem change=argument(p->lt,fol_object_congruence(value,selected_body),q,!upper);
  bound=rewrite(bound,change);
  Theorem split=extrema_at(p,a,item,q,logic_weaken(branch,upper?nb:na),logic_weaken(branch,ni),upper,bound);
  Theorem prior=logic_or_intro(logic_and_left(split),upper?term(p->lt,q,low(old)):term(p->lt,high(old),q),upper);
  Theorem prev=apply(logic_weaken(branch,logic_and_left(logic_and_right(ih))),prior);
  Theorem diff=distinct(p,upper?item:q,upper?q:item,logic_and_right(split));
  if(!upper)diff=logic_rewrite(diff,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(q,item)));
  Theorem ns=use(law(p->s,"nat-successor",false,n,Y),logic_weaken(branch,number));
  cases[upper]=count_avoids(p,sn,ns,diff,prev);
 }
 Theorem zero=logic_curry(logic_or_cases(exterior,cases[0],cases[1]));
 // Range consistency and the equal-extrema case share one scalar interval law.
 Symbol oldlo=low(old),oldhi=high(old);
 Theorem inputs=bool_implications_conjoin(bool_implications_conjoin(na,nb),bool_implications_conjoin(ni,logic_and_left(ih)));
 Theorem interval=use(proof_equation(proof_template_instantiate(p->interval,pair(oldlo,oldhi),pair(item,q))),inputs);
 Theorem endsview=fol_object_congruence(step,pair(low(context.Bvar0),high(context.Bvar0)));
 Symbol b=context.Bvar0;
 Theorem lowchange=fol_object_congruence(lowleaf,ite(term(p->lt,ctx_lift(oldlo),b),ctx_lift(oldlo),b)),
  highchange=fol_object_congruence(highleaf,ite(term(p->lt,ctx_lift(oldhi),b),b,ctx_lift(oldhi)));
 endsview=eqchain(endsview,logic_eq_congruence(boolean.Pair,lowchange,highchange));
 Theorem wview=fol_object_congruence(endsview,weak(p,p0(b),p1(b)));
 Theorem newweak=rewrite(logic_and_left(interval),logic_eq_symmetry(wview));
 Symbol collapsed=both(eq_value(low(next),q),eq_value(high(next),q)),hfull=both(g,collapsed);
 Theorem collapseview=fol_object_congruence(logic_weaken(hfull,endsview),both(eq_value(p0(b),ctx_lift(q)),eq_value(p1(b),ctx_lift(q))));
 Theorem collapsed_values=apply(logic_weaken(hfull,logic_and_right(interval)),rewrite(logic_extract(hfull,collapsed),collapseview));
 Theorem previous=apply(logic_weaken(hfull,logic_and_right(logic_and_right(ih))),logic_and_left(collapsed_values)),equal_item=logic_and_right(collapsed_values);
 Theorem ns=use(law(p->s,"nat-successor",false,n,Y),logic_weaken(hfull,number));
 Theorem full=count_step(p,sn,ns);Symbol oldcount=term(p->count,sn,pair(p0(X),p1(X)));
 full=eqchain(full,selected(equal_item,unary(p->su,oldcount),oldcount));
 full=eqchain(full,fol_object_congruence(previous,unary(p->su,b)));full=eqchain(full,successor(p,sn,ns));
 return logic_curry(bool_implications_conjoin(newweak,bool_implications_conjoin(zero,logic_curry(full))));
}
static Theorem prefix_build(void*data){
 RangeQuery*p=data;Symbol z=boolean.False,r=run(p,z),flag=observed(p0(r)),ext=outside(p,p1(X),r),g=both(flag,ext),item=term(p->at,p0(X),z),v=unary(p->norm,item);
 Theorem zero=exact(law(p->s,"nat-recursion-zero",false,p->seed,p->body));zero=chain(zero,leaf_view(p,item));
 Theorem fview=proof_diagonal_congruence(boolean.P0,zero);
 fview=chain(fview,fol_equal(get_thm(fview)->f,eq_value(item,v)));
 Theorem obs=proof_congruence(equality_axioms.Eq,ite_rewrite(fview,proof_refl(boolean.True),proof_refl(boolean.False)),proof_refl(boolean.True));
 obs=chain(obs,eq_round_true(eq_value(item,v)));obs=chain(obs,proof_symm(logic_proposition(eq_value(item,v))));
 Theorem value=logic_eq_symmetry(logic_rewrite(logic_extract(g,flag),obs));
 Theorem bounds=fol_object_congruence(under(g,zero),outside(p,ctx_lift(p1(X)),context.Bvar0));
 Theorem outside_fact=rewrite(logic_extract(g,ext),bounds);
 Symbol q=p1(X),left=term(p->lt,q,v),right=term(p->lt,v,q);
 outside_fact=fol_align_conclusion(outside_fact,term(boolean.Or,left,right));Theorem cases[2];
 for(unsigned upper=0;upper<2;++upper){
  Symbol h=both(g,upper?right:left);
  Theorem less=rewrite(logic_extract(h,upper?right:left),argument(p->lt,logic_weaken(h,value),q,!upper));
  Theorem diff=distinct(p,upper?item:q,upper?q:item,less);
  if(!upper)diff=logic_rewrite(diff,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(q,item)));
  Theorem previous=under(h,proof_equation(proof_template_instantiate(p->count_zero,X,pair(p0(X),p1(X)))));
  cases[upper]=count_avoids(p,z,logic_from_truth(h,law(p->s,"nat-zero",false,X,Y)),diff,previous);
 }
 Theorem zero_count=logic_curry(logic_or_cases(outside_fact,cases[0],cases[1]));
 Symbol b=context.Bvar0,hflag=flag;
 Theorem ev=fol_object_congruence(under(hflag,zero),pair(low(b),high(b)));
 Theorem equal_ends=under(hflag,proof_refl(v));
 Theorem w=logic_or_intro(equal_ends,term(p->lt,v,v),false);
 w=rewrite(w,logic_eq_symmetry(fol_object_congruence(ev,weak(p,p0(b),p1(b)))));
 Symbol collapsed=both(eq_value(low(r),q),eq_value(high(r),q)),hfull=both(flag,collapsed);
 Theorem endpoint=fol_object_congruence(under(hfull,zero),low(b));
 endpoint=fol_align_conclusion(endpoint,eq_value(low(r),v));
 // The intermediate endpoint is v; insert its proved range projection.
 Theorem item_equal=eqchain(logic_weaken(hfull,logic_rewrite(logic_extract(hflag,flag),obs)),logic_eq_symmetry(endpoint));
 item_equal=eqchain(item_equal,logic_extract(hfull,eq_value(low(r),q)));
 Theorem nz=logic_from_truth(hfull,law(p->s,"nat-zero",false,X,Y)),full=count_step(p,z,nz);
 Symbol previous=term(p->count,z,pair(p0(X),p1(X)));
 full=eqchain(full,selected(item_equal,unary(p->su,previous),previous));
 Theorem empty=proof_equation(proof_template_instantiate(p->count_zero,X,pair(p0(X),p1(X))));
 full=eqchain(full,under(hfull,proof_diagonal_congruence(p->su,empty)));full=eqchain(full,successor(p,z,nz));
 Theorem base=proof_equation(bool_implications_conjoin(w,bool_implications_conjoin(zero_count,logic_curry(full))));
 RangeQuery*saved=active;active=p;
 Theorem all=arithmetic_natural_induction(p->s,predicate(p),base,prefix_step,p->norm);active=saved;
 return proof_equation(all);
}
static Theorem prefix_theorem(RangeQuery*p){
 Symbol formula=quant_all_implies(unary(p->nat,context.Bvar0),predicate(p));
 return lemma_require("lemma.fourcolor.range.query-prefix.v1",(ThmBody){boolean.True,formula,X,Y},prefix_build,p);
}
static Theorem query_derive(DefinitionState*s,Symbol lhs,Symbol rhs,bool full){
 ScratchMark mark=theory_scratch_mark();RangeQuery p=prepare(s);
 FolOperator ops[]={{p.rec,2,2},{p.range,0,1},{p.join,0,2},{p.leaf,0,1},{p.lt,0,2},{p.count,0,2},{p.row,0,2},{p.at,0,2},
  {p.nat,0,1},{p.norm,0,1},{p.succ,0,1},{p.su,0,1},{p.len,0,1},{four_color_structure_require(s,SC_SUB),0,2}};
 FolFold folds[14];fol_operators_begin(folds,14,ops);
 Theorem opened_range=opened(p.range,p0(X),p0(X));ThmBody choice=view(get_thm(opened_range)->f,conditional.Ite),branches=view(choice.y,boolean.Pair),
  raw=view(branches.y,p.rec),args=view(raw.x,boolean.Pair);p.seed=args.x;p.body=raw.y;
 Theorem prefix=prefix_theorem(&p);
 // Apply the packed word/query theorem to the public two-slot consumer.
 prefix=proof_equation(proof_template_instantiate(prefix,pair(X,Y),Y));
 Symbol condition=view(rhs,conditional.Ite).x,g=observed(condition),range=unary(p.range,X),
  bounds=full?both(eq_value(low(range),Y),eq_value(high(range),Y)):outside(&p,Y,range),answer=full?unary(p.len,X):boolean.False;
 Theorem split=observation_binary(boolean.And,p0(range),bounds);
 Theorem facts=logic_rewrite(logic_assume(g),chain(fol_equal(g,get_thm(split)->out),split)),flag=logic_and_left(facts);
 Theorem ext=logic_rewrite(logic_and_right(facts),eq_round_true(bounds));
 Theorem rounded;
 if(full)rounded=logic_proposition(bounds);
 else{
  // Structural comparisons are rounded by their membership definition.
  Theorem lb=opened(p.lt,Y,low(range)),hb=opened(p.lt,high(range),Y);
  rounded=chain(proof_congruence(boolean.Or,lb,hb),logic_proposition(term(boolean.Or,get_thm(lb)->f,get_thm(hb)->f)));
  rounded=chain(rounded,proof_symm(ite_rewrite(proof_congruence(boolean.Or,lb,hb),proof_refl(boolean.True),proof_refl(boolean.False))));
 }
 ext=logic_rewrite(ext,proof_symm(rounded));
 Theorem definition=opened(p.range,X,X);ThmBody sel=view(get_thm(definition)->f,conditional.Ite),br=view(sel.y,boolean.Pair);
 Symbol empty=sel.x,nonempty=unary(boolean.Not,empty),rawflag=p0(br.y);
 Theorem fv=chain(proof_diagonal_congruence(boolean.P0,definition),fol_ite_argument(boolean.P0,empty,br.x,br.y,br.x,false));
 fv=chain(fv,ite_rewrite(proof_refl(empty),fol_equal(p0(br.x),boolean.False),proof_refl(rawflag)));
 fv=chain(fv,proof_symm(ite_swap(empty,rawflag,boolean.False)));fv=chain(fv,ite_boolean_and(nonempty,rawflag));
 fv=chain(fv,proof_congruence(boolean.And,proof_symm(logic_proposition(nonempty)),proof_refl(rawflag)));
 Theorem fo=proof_congruence(equality_axioms.Eq,ite_rewrite(fv,proof_refl(boolean.True),proof_refl(boolean.False)),proof_refl(boolean.True));
 fo=chain(fo,observation_binary(boolean.And,nonempty,rawflag));
 Theorem fp=logic_rewrite(flag,fo),ne=logic_rewrite(logic_and_left(fp),eq_round_true(nonempty));
 ne=logic_rewrite(ne,proof_symm(logic_proposition(nonempty)));
 FourColorSummaryPrefix data=four_color_range_prefix_view(s,X,ne);
 Theorem at=fol_all_eliminate(logic_from_truth(g,prefix),data.count);at=apply(at,data.natural);at=apply(at,logic_and_right(fp));at=full?logic_and_right(logic_and_right(at)):logic_and_left(logic_and_right(at));
 Symbol b=context.Bvar0,querybody=full?both(eq_value(low(b),ctx_lift(Y)),eq_value(high(b),ctx_lift(Y))):outside(&p,ctx_lift(Y),b);
 Theorem outview=fol_object_congruence(data.value,querybody);
 at=apply(at,rewrite(ext,outview));
 Theorem size=fol_object_congruence(data.successor_length,term(p.count,context.Bvar0,ctx_lift(pair(X,Y))));
 at=eqchain(logic_eq_symmetry(size),at);if(full)at=eqchain(at,data.successor_length);
 at=eqchain(under(g,opened(four_color_structure_require(s,SC_LIST_COUNT),X,Y)),at);
 Theorem result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(at))));
 Theorem gate=chain(ite_rewrite(eq_round_true(condition),proof_refl(answer),proof_refl(lhs)),ite_round_condition(condition,answer,lhs));
 result=chain(result,gate);result=chain(fol_equal(lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,14);return theory_scratch_return(mark,result);
}
typedef struct {DefinitionState*s;Symbol lhs,rhs;bool full;} Request;
static Theorem query_build(void*data){Request*r=data;return query_derive(r->s,r->lhs,r->rhs,r->full);}
Theorem four_color_range_count(DefinitionState*s,Symbol lhs,Symbol rhs,bool full){
 Request r={s,lhs,rhs,full};return lemma_require(full?"lemma.fourcolor.range.full-count.v1":"lemma.fourcolor.range.exterior-count.v1",(ThmBody){lhs,rhs,X,Y},query_build,&r);
}
