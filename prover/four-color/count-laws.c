#include "internal.h"
#include "structural-laws.h"
#include "local-fit-count.h"
#include "natural-fold.h"
#include "definitions/four-color/discharge-score.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/four-color/encoding.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/scalar-count.h"
#include <stdio.h>
#include "definitions/four-color/bulk-tables.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"

/* Prefix counting stays a recurrence over indices. Constructor laws are proved
 * once, without exposing the graph of a list or enumerating concrete entries. */
typedef struct {
 DefinitionState*s;Symbol count,row,at,cons,su,succ,norm,nat,len,absent,fit;
 bool intersection,map_fit;
 Theorem step,zero,head,tail;
} CountProof;
typedef struct {DefinitionState*s;bool intersection,fit,map_fit;} CountRequest;
static CountProof *active;
static Theorem chain(Theorem a,Theorem b) {
 ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem truth) {
 truth=proof_equation(truth);ThmBody e=view(get_thm(truth)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,e.x,e.y));
}
static Theorem law(DefinitionState*s,const char*name,bool arithmetic,Symbol a,Symbol b) {
 const DefinitionChallenge*c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 Symbol f=definition_require(s,&c->recipe);
 t=chain(proof_equation(t),opened(f,X,Y));return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem use(Theorem rule,Theorem fact) {
 ThmBody p=view(get_thm(rule)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,p.x));
}
static Symbol update(CountProof*p,Symbol c,Symbol a){return ite(c,unary(p->su,a),a);}
static Theorem normal(CountProof*p,Symbol n,Theorem number){return use(law(p->s,"to-nat-identity",true,n,Y),number);}
static Theorem successor(CountProof*p,Symbol n,Theorem number) {
 Symbol g=get_thm(number)->x;
 Theorem t=under(g,opened(p->su,n,n));
 return logic_eq_transitive(t,fol_object_congruence(normal(p,n,number),unary(p->succ,context.Bvar0)));
}
/* natural(n) => C(succ(n),data) = update(row(n,data),C(n,data)). */
static Theorem step_at(CountProof*p,Symbol n,Symbol data,Theorem number) {
 Symbol g=get_thm(number)->x;
 Theorem indices=fol_object_congruence(successor(p,n,number),term(p->count,context.Bvar0,ctx_lift(data)));
 Theorem schema=proof_equation(proof_template_instantiate(p->step,n,data));
 Theorem t=logic_eq_transitive(logic_eq_symmetry(indices),under(g,schema));
 Symbol b=context.Bvar0,free=ctx_lift(data),u=term(p->count,b,free),r=term(p->row,b,free);
 Theorem normalized=fol_object_congruence(normal(p,n,number),update(p,r,u));
 return logic_eq_transitive(t,normalized);
}
/* Two conditional increments commute, for arbitrary guards and accumulator.
 * Three ite equations replace a four-way case split. */
Theorem four_color_count_increments_commute(DefinitionState*s,Symbol c,Symbol d,Symbol a) {
 Symbol next=require_natural_successor(s),sa=unary(next,a),ssa=unary(next,sa);
 Theorem inner=fol_ite_argument(next,c,sa,a,X,false);
 Theorem t=ite_rewrite(proof_refl(d),inner,proof_refl(ite(c,sa,a)));
 t=chain(t,ite_interchange(d,c,ssa,sa,sa,a));
 return chain(t,ite_rewrite(proof_refl(c),proof_symm(fol_ite_argument(next,d,sa,a,X,false)),proof_refl(ite(d,sa,a))));
}
/* Only the observation changes: equality with a value, or presence in a
 * right-hand list. All prefix, shift, increment and concatenation reasoning
 * below is shared. These adapters prove the actual row equation. */
static Symbol observation(CountProof*p,Symbol value,Symbol other){
 if(p->fit)return term(p->fit,value,other);
 return p->intersection?unary(boolean.Not,term(p->absent,other,value)):eq_value(value,other);
}
static Theorem observation_exact(CountProof*p,Theorem value,Symbol other){
 if(p->fit)return proof_congruence(p->fit,value,proof_refl(other));
 if(!p->intersection)return proof_congruence(equality_axioms.Eq,value,proof_refl(other));
 return proof_diagonal_congruence(boolean.Not,proof_congruence(p->absent,proof_refl(other),value));
}
static Theorem observation_guarded(CountProof*p,Theorem value,Symbol other){
 if(p->fit)return fol_object_congruence(value,observation(p,context.Bvar0,ctx_lift(other)));
 if(!p->intersection)return logic_eq_argument(equality_axioms.Eq,value,other,false);
 return fol_object_congruence(value,observation(p,context.Bvar0,ctx_lift(other)));
}
static Theorem row_view(CountProof*p,Symbol n,Symbol word,Symbol other){
 Theorem t=opened(p->row,n,term(boolean.Pair,word,other));
 if(p->intersection){
  Symbol at=term(p->at,word,n),full=four_color_structure_require(p->s,SC_LIST_COUNT);
  Theorem missing=opened(p->absent,other,at);
  missing=chain(missing,proof_congruence(equality_axioms.Eq,opened(full,other,at),proof_refl(boolean.False)));
  t=chain(t,proof_diagonal_congruence(boolean.Not,proof_symm(missing)));
 }
 return t;
}
static Symbol full_count(CountProof*p){
 if(p->map_fit)return require_map_discharge_part_list_count(p->s);
 if(p->fit)return require_local_pattern_count(p->s);
 return p->intersection?four_color_ordered_require(p->s,OT_INTERSECTION):four_color_structure_require(p->s,SC_LIST_COUNT);
}
static void count_operation(CountProof *p,bool fit){
 DefinitionState*s=p->s;
 if(p->map_fit){
  p->fit=require_discharge_map_exact_fit(s);
  p->count=require_map_discharge_fit_count(s);
  p->row=require_map_discharge_fit_row(s);
 }else if(fit){
  p->fit=four_color_parts_require(s,PT_FIT);
  p->count=four_color_local_bound_require(s,LB_FIT_COUNT);
  p->row=four_color_local_bound_require(s,LB_FIT_ROW);
 }else{
  p->count=four_color_structure_require(s,p->intersection?SC_INTER:SC_COUNT);
  p->row=four_color_structure_require(s,p->intersection?SC_INTER_ROW:SC_COUNT_ROW);
  if(p->intersection)p->absent=four_color_list_absent_require(s);
 }
}
static const char *step_law(CountProof*p){return p->fit?"1-fit-step":p->intersection?"6-step":"4-step";}
static const char *zero_law(CountProof*p){return p->fit?"1-fit-zero":p->intersection?"6-zero":"4-zero";}
static void count_recursion(CountProof *p){
 DefinitionState *s=p->s;
 Symbol n=unary(p->norm,X),u=term(p->count,n,Y);
 if(p->map_fit){
  Symbol next=term(p->count,unary(p->su,X),Y),rhs=update(p,term(p->row,n,Y),u);
  Symbol zero=term(p->count,boolean.False,Y);
  FolFold expose;fol_unfold_begin(&expose,p->count);
  p->step=four_color_natural_fold_step(s,next,rhs);
  p->zero=four_color_natural_fold_zero(s,zero);
  fol_fold_end(&expose);
 }else{
  p->step=four_color_structural_law(s,step_law(p),term(p->count,unary(p->su,X),Y),update(p,term(p->row,n,Y),u));
  p->zero=four_color_structural_law(s,zero_law(p),term(p->count,boolean.False,Y),boolean.False);
 }
}
static Theorem row_tail(CountProof*p,Symbol n,Theorem number) {
 Symbol g=get_thm(number)->x,a=boolean.P0,b=boolean.P1,word=term(p->cons,a,b),sn=unary(p->succ,n);
 Theorem index=fol_object_congruence(logic_eq_symmetry(successor(p,n,number)),term(p->at,ctx_lift(word),context.Bvar0));
 Theorem tail=proof_equation(proof_template_instantiate(p->tail,X,n));
 index=logic_eq_transitive(index,under(g,tail));
 index=logic_eq_transitive(index,fol_object_congruence(normal(p,n,number),term(p->at,ctx_lift(b),context.Bvar0)));
 index=observation_guarded(p,index,Y);
 Theorem left=row_view(p,sn,word,Y),right=row_view(p,n,b,Y);
 return logic_rewrite(index,proof_congruence(equality_axioms.Eq,proof_symm(left),proof_symm(right)));
}
static Theorem cons_step(Symbol n,Theorem number,Theorem hypothesis) {
 CountProof*p=active;Symbol g=get_thm(number)->x,a=boolean.P0,b=boolean.P1,word=term(p->cons,a,b),
  data=term(boolean.Pair,word,Y),suffix=term(boolean.Pair,b,Y),c=observation(p,a,Y),d=term(p->row,n,suffix),u=term(p->count,n,suffix),sn=unary(p->succ,n);
 Theorem next=use(law(p->s,"nat-successor",false,n,Y),number);
 Theorem t=step_at(p,sn,data,next);
 Theorem row=row_tail(p,n,number);
 Symbol accumulator=term(p->count,sn,data);
 t=logic_eq_transitive(t,fol_object_congruence(row,update(p,context.Bvar0,ctx_lift(accumulator))));
 t=logic_eq_transitive(t,fol_object_congruence(hypothesis,update(p,ctx_lift(d),context.Bvar0)));
 t=logic_eq_transitive(t,under(g,four_color_count_increments_commute(p->s,c,d,u)));
 Theorem right=step_at(p,n,suffix,number);
 right=fol_object_congruence(right,update(p,ctx_lift(c),context.Bvar0));
 return logic_eq_transitive(t,logic_eq_symmetry(right));
}
static Theorem build_cons(void*data) {
 CountRequest*r=data;DefinitionState*s=r->s;CountProof p={.s=s,.intersection=r->intersection,.map_fit=r->map_fit};
 count_operation(&p,r->fit);
 p.at=four_color_structure_require(s,SC_AT);p.cons=require_list_cons(s);p.su=require_natural_successor(s);p.succ=require_successor(s);
 p.norm=require_to_nat(s);p.nat=require_natural(s);p.len=require_list_length(s);
 count_recursion(&p);
 p.head=four_color_structural_law(s,"at-head",term(p.at,term(p.cons,X,Y),boolean.False),X);
 p.tail=four_color_structural_law(s,"at-tail",term(p.at,term(p.cons,boolean.P0,boolean.P1),unary(p.su,Y)),term(p.at,boolean.P1,unary(p.norm,Y)));
 (void)law(s,"nat-weak-induction",false,X,Y);(void)law(s,"nat-successor",false,X,Y);(void)law(s,"to-nat-identity",true,X,Y);
 Theorem zero_number=law(s,"nat-zero",false,X,Y);
 Theorem length=list_equation(s,"list-cons-length",boolean.P0,boolean.P1);
 Theorem length_number=list_truth(s,"list-length-natural",boolean.P1,Y);
 FolOperator ops[]={{p.count,0,2},{p.row,0,2},{p.at,0,2},{p.cons,0,2},{p.su,0,1},{p.succ,0,1},{p.norm,0,1},{p.nat,0,1},{p.len,0,1},{p.fit?p.fit:p.absent,0,2}};FolFold folds[10];size_t nf=p.intersection||p.fit?10:9;fol_operators_begin(folds,nf,ops);
 Symbol a=boolean.P0,b=boolean.P1,word=term(p.cons,a,b),prefix=term(boolean.Pair,word,Y),suffix=term(boolean.Pair,b,Y),c=observation(&p,a,Y);
 Theorem base=exact(logic_close(step_at(&p,boolean.False,prefix,logic_from_truth(boolean.True,zero_number))));
 Theorem rowzero=row_view(&p,boolean.False,word,Y);
 Theorem head=proof_equation(proof_template_instantiate(p.head,a,b));
 rowzero=chain(rowzero,observation_exact(&p,head,Y));
 Theorem countzero=proof_equation(proof_template_instantiate(p.zero,X,prefix));
 base=chain(base,ite_rewrite(rowzero,proof_diagonal_congruence(p.su,countzero),countzero));
 countzero=proof_equation(proof_template_instantiate(p.zero,X,suffix));
 base=chain(base,proof_symm(ite_rewrite(proof_refl(c),proof_diagonal_congruence(p.su,countzero),countzero)));
 Symbol k=context.Bvar0,lp=ctx_lift(prefix),ls=ctx_lift(suffix),lc=ctx_lift(c);
 Symbol predicate=eq_value(term(p.count,unary(p.succ,k),lp),update(&p,lc,term(p.count,k,ls)));
 CountProof*saved=active;active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(base)),cons_step,p.norm);active=saved;
 Symbol size=unary(p.len,b);Theorem number=logic_from_truth(boolean.True,length_number);
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,all),size);
 ThmBody implication=view(get_thm(at)->y,boolean.Impl);
 Theorem value=logic_apply(at,fol_align_conclusion(number,implication.x));
 Theorem index=logic_eq_transitive(under(boolean.True,length),successor(&p,size,number));
 value=logic_eq_transitive(fol_object_congruence(index,term(p.count,context.Bvar0,ctx_lift(prefix))),value);
 Theorem result=exact(logic_close(value));
 Symbol full=full_count(&p);
 result=chain(opened(full,word,Y),result);
 Theorem tail=opened(full,b,Y);
 result=chain(result,ite_rewrite(proof_refl(c),proof_diagonal_congruence(p.su,proof_symm(tail)),proof_symm(tail)));
 if(p.intersection)result=chain(result,ite_swap(term(p.absent,Y,a),unary(p.su,term(full,b,Y)),term(full,b,Y)));
 fol_operators_end(folds,nf);return result;
}
Theorem four_color_list_count_cons(DefinitionState*s,Symbol lhs,Symbol rhs) {
 CountRequest r={.s=s};
 return lemma_require("lemma.fourcolor.count.cons.v1",(ThmBody){lhs,rhs,X,Y},build_cons,&r);
}

/* An occurrence at the head is a successor count; no property of the
 * remaining count and no concrete list traversal are needed. */
Theorem four_color_list_present_head(DefinitionState*s,Symbol lhs,Symbol rhs) {
 Symbol full=four_color_structure_require(s,SC_LIST_COUNT),cons=require_list_cons(s),su=require_natural_successor(s),
  a=boolean.P0,b=boolean.P1,tail=term(full,b,Y);
 Symbol generic=term(full,term(cons,a,b),Y),out=ite(eq_value(a,Y),unary(su,tail),tail);
 Theorem counted=four_color_list_count_cons(s,generic,out);
 counted=proof_equation(proof_template_instantiate(counted,term(boolean.Pair,X,Y),X));
 Symbol word=term(cons,X,Y),rest=term(full,Y,X);
 Theorem equal=proof_equation_symm(eq_reflexive(X));
 counted=chain(counted,ite_rewrite(equal,proof_refl(unary(su,rest)),proof_refl(rest)));
 counted=chain(counted,ite_true(unary(su,rest),rest));
 counted=chain(proof_symm(opened(full,word,X)),counted);
 Theorem positive=four_color_structural_law(s,"eq-successor-zero",eq_value(unary(su,X),boolean.False),boolean.False);
 positive=proof_equation(proof_template_instantiate(positive,rest,Y));
 ThmBody call=*get_thm(theory_node(lhs).definition);
 Theorem t=opened(call.f,call.x,call.y);
 t=chain(t,proof_congruence(equality_axioms.Eq,counted,proof_refl(boolean.False)));
 t=chain(t,positive);return chain(t,fol_equal(get_thm(t)->f,rhs));
}

/* Shared setup for prefix proofs, without the cons-specific prerequisites. */
static CountProof count_setup_for(DefinitionState*s,bool intersection,bool fit,bool map_fit) {
 CountProof p={.s=s,.intersection=intersection,.map_fit=map_fit};
 count_operation(&p,fit);
 p.at=four_color_structure_require(s,SC_AT);p.su=require_natural_successor(s);p.succ=require_successor(s);
 p.norm=require_to_nat(s);p.nat=require_natural(s);p.len=require_list_length(s);
 count_recursion(&p);
 (void)law(s,"nat-weak-induction",false,X,Y);(void)law(s,"to-nat-identity",true,X,Y);
 (void)law(s,"nat-zero",false,X,Y);(void)law(s,"nat-successor",false,X,Y);
 return p;
}
static CountProof count_setup(DefinitionState*s){return count_setup_for(s,false,false,false);}
static size_t count_folds(CountProof*p,FolFold*f) {
 FolOperator ops[]={{p->count,0,2},{p->row,0,2},{p->at,0,2},{p->su,0,1},
  {p->succ,0,1},{p->norm,0,1},{p->nat,0,1},{p->len,0,1},{p->fit?p->fit:p->absent,0,2}};
 size_t n=p->intersection||p->fit?9:8;fol_operators_begin(f,n,ops);return n;
}
static Theorem at_natural(Theorem all,Symbol n,Theorem number) {
 Theorem at=fol_all_eliminate(logic_from_truth(get_thm(number)->x,all),n);
 return logic_apply(at,fol_align_conclusion(number,view(get_thm(at)->y,boolean.Impl).x));
}
static Theorem closed_step(Symbol n,Theorem number,Theorem hypothesis) {
 CountProof*p=active;Symbol g=get_thm(number)->x,u=term(p->count,n,Y),c=term(p->row,n,Y);
 Theorem step=step_at(p,n,Y,number);
 Theorem t=fol_object_congruence(step,unary(p->norm,context.Bvar0));
 t=logic_eq_transitive(t,under(g,fol_ite_argument(p->norm,c,unary(p->su,u),u,X,false)));
 Theorem fixed=four_color_structural_law(p->s,"nat-normal-successor",unary(p->norm,unary(p->su,X)),unary(p->su,X));
 fixed=proof_equation(proof_template_instantiate(fixed,u,Y));
 t=logic_eq_transitive(t,under(g,ite_rewrite(proof_refl(c),fixed,proof_refl(unary(p->norm,u)))));
 t=logic_eq_transitive(t,fol_object_congruence(hypothesis,ite(ctx_lift(c),ctx_lift(unary(p->su,u)),context.Bvar0)));
 return logic_eq_transitive(t,logic_eq_symmetry(step));
}
static Symbol closed_formula(CountProof*p) {
 Symbol k=context.Bvar0,u=term(p->count,k,ctx_lift(Y));
 return quant_all_implies(unary(p->nat,k),eq_value(unary(p->norm,u),u));
}
static Theorem build_closed(void*data) {
 CountProof p=*(CountProof*)data;
 (void)four_color_structural_law(p.s,"nat-normal-successor",unary(p.norm,unary(p.su,X)),unary(p.su,X));
 FolFold folds[9];size_t nf=count_folds(&p,folds);
 Theorem zero=proof_equation(proof_template_instantiate(p.zero,X,Y));
 Theorem nz=four_color_structural_law(p.s,"nat-normal-zero",unary(p.norm,boolean.False),boolean.False);
 Theorem base=chain(proof_diagonal_congruence(p.norm,zero),chain(nz,proof_symm(zero)));
 Symbol k=context.Bvar0,u=term(p.count,k,ctx_lift(Y)),body=eq_value(unary(p.norm,u),u);
 CountProof*saved=active;active=&p;
 Theorem t=arithmetic_natural_induction(p.s,body,proof_equation(eq_introduce(base)),closed_step,p.norm);active=saved;
 fol_operators_end(folds,nf);return proof_equation(t);
}
static Theorem count_closed(CountProof*p) {
 const char *key=p->map_fit?"lemma.fourcolor.map-fit.normal-prefix.v1":p->fit?"lemma.fourcolor.fit.normal-prefix.v1":
  p->intersection?"lemma.fourcolor.intersection.normal-prefix.v1":"lemma.fourcolor.count.normal-prefix.v1";
 return lemma_require(key,
  (ThmBody){boolean.True,closed_formula(p),X,Y},build_closed,p);
}
static Theorem count_number(CountProof*p,Theorem closed,Symbol n,Symbol data,Theorem number) {
 Theorem rule=proof_equation(proof_template_instantiate(closed,X,data));
 Theorem fixed=at_natural(rule,n,number);Symbol u=term(p->count,n,data);
 Theorem natural=logic_from_truth(get_thm(number)->x,law(p->s,"to-nat-closed",true,u,Y));
 return logic_eq_rewrite(natural,fol_object_congruence(fixed,unary(p->nat,context.Bvar0)));
}

Theorem four_color_list_count_natural(DefinitionState *s,Symbol word,Symbol item) {
 CountProof p=count_setup(s);
 Theorem closed=count_closed(&p);
 Symbol full=four_color_structure_require(s,SC_LIST_COUNT);
 Symbol n=unary(p.len,word),data=term(boolean.Pair,word,item);
 Theorem size=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",word,Y));
 FolFold folds[9];
 size_t nf=count_folds(&p,folds);
 Theorem number=count_number(&p,closed,n,data,size);
 Theorem folded=proof_diagonal_congruence(p.nat,proof_symm(opened(full,word,item)));
 Theorem result=logic_close(fol_rewrite(fol_align_conclusion(number,get_thm(folded)->out),folded));
 fol_operators_end(folds,nf);
 return proof_equation(result);
}

/* Bounded induction equates the two scans up to the left-list length. */
static Theorem select_yes(Theorem yes,Symbol a,Symbol b) {
 Symbol c=get_thm(yes)->y;
 Theorem selected=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 Theorem rule=proof_equation(eq_conditional_intro(c,ite(c,a,b),a,selected));
 return use(rule,logic_rewrite(yes,logic_proposition(c)));
}
static Theorem concat_prefix(CountProof*p,Symbol cat) {
 Symbol a=boolean.P0,b=boolean.P1,word=term(cat,a,b),data=term(boolean.Pair,word,Y),left=term(boolean.Pair,a,Y),size=unary(p->len,a),rec=require_natural_recursion(p->s);
 Theorem first=opened(p->count,size,data),second=opened(p->count,size,left);
 ThmBody fa=view(get_thm(first)->f,rec),fb=view(get_thm(second)->f,rec),args=view(fa.x,boolean.Pair);
 Theorem rule=law(p->s,"nat-recursion-congruence",true,term(boolean.Pair,args.x,size),term(boolean.Pair,fa.y,fb.y));
 ThmBody imp=view(get_thm(rule)->f,boolean.Impl);
 Symbol all=imp.x,w=fol_witness(all,false),n=unary(boolean.P0,w),value=unary(boolean.P1,w);
 ThmBody step=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol g=both(boolean.True,step.x);
 Theorem sizefixed=exact(logic_close(normal(p,size,logic_from_truth(boolean.True,list_truth(p->s,"list-length-natural",a,Y)))));
 Theorem bound=logic_rewrite(logic_extract(g,step.x),proof_congruence(sets.In,proof_refl(n),sizefixed));
 Theorem ln=logic_from_truth(g,list_truth(p->s,"list-length-natural",a,Y));
 Theorem nn=use(law(p->s,"nat-member",false,size,n),bool_implications_conjoin(ln,bound));
 nn=fol_align_conclusion(nn,unary(p->nat,n));
 // The total concatenation accessor selects its left branch under n in len(a).
 Symbol lt=four_color_structure_require(p->s,SC_LT),sub=four_color_structure_require(p->s,SC_SUB),ny=unary(p->norm,Y);
 Symbol raw=term(p->at,word,Y),choice=ite(term(lt,ny,size),term(p->at,a,ny),term(p->at,b,term(sub,ny,size)));
 Theorem access=four_color_structural_law(p->s,"at-concat",raw,choice);
 access=proof_equation(proof_template_instantiate(access,X,n));
 Symbol normaln=unary(p->norm,n);
 Theorem guard=opened(lt,normaln,size);
 guard=chain(guard,proof_congruence(sets.In,proof_refl(normaln),sizefixed));
 Theorem conditioneq=logic_eq_transitive(under(g,guard),fol_object_congruence(normal(p,n,nn),term(sets.In,context.Bvar0,ctx_lift(size))));
 Theorem yes=logic_eq_rewrite(bound,logic_eq_symmetry(conditioneq));
 Theorem selected=select_yes(yes,term(p->at,a,normaln),term(p->at,b,term(sub,normaln,size)));
 Theorem observed=logic_eq_transitive(under(g,access),selected);
 observed=logic_eq_transitive(observed,fol_object_congruence(normal(p,n,nn),term(p->at,ctx_lift(a),context.Bvar0)));
 observed=observation_guarded(p,observed,Y);
 observed=logic_rewrite(observed,proof_congruence(equality_axioms.Eq,proof_symm(row_view(p,n,word,Y)),proof_symm(row_view(p,n,a,Y))));
 Theorem t=fol_object_congruence(observed,update(p,context.Bvar0,ctx_lift(value)));
 Theorem va=fol_value(term(boolean.Pair,n,value),fa.y),vb=fol_value(term(boolean.Pair,n,value),fb.y);
 t=fol_align_conclusion(t,eq_value(get_thm(va)->f,get_thm(vb)->f));
 t=logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_symm(va),proof_symm(vb)));
 t=fol_align_conclusion(t,step.y);
 Theorem rows=fol_all_intro(all,logic_curry(t));
 Theorem result=use(rule,rows);
 Theorem index=proof_congruence(boolean.Pair,proof_refl(args.x),sizefixed);
 result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,
   proof_congruence(rec,index,proof_refl(fa.y)),proof_congruence(rec,index,proof_refl(fb.y))));
 result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_symm(first),proof_symm(second)));
 return exact(logic_close(result));
}

typedef struct {CountProof c;Symbol cat,sum,add;Theorem closed,at_right;} ConcatProof;
static ConcatProof *concat_active;
static Theorem natural_sum(ConcatProof*p,Symbol a,Symbol b,Theorem na,Theorem nb) {
 return logic_and_left(use(law(p->c.s,"natural-add-interval",true,a,b),bool_implications_conjoin(na,nb)));
}
static Theorem sum_zero_raw(ConcatProof*p,Symbol a,Theorem na) {
 Symbol g=get_thm(na)->x;Theorem integer=use(law(p->c.s,"int-natural",true,a,Y),na);
 Theorem norm=use(law(p->c.s,"to-int-identity",true,a,Y),integer);
 return logic_eq_transitive(logic_from_truth(g,law(p->c.s,"int-add-zero-right",true,a,Y)),norm);
}
/* sum(a,ordSucc(b)) = ordSucc(sum(a,b)), with checked natural inputs. */
static Theorem sum_step_raw(ConcatProof*p,Symbol a,Symbol b,Theorem na,Theorem nb) {
 Symbol g=get_thm(na)->x;Theorem ns=natural_sum(p,a,b,na,nb);
 Theorem next=use(law(p->c.s,"int-succ-natural",true,b,Y),nb);
 Theorem t=fol_object_congruence(logic_eq_symmetry(next),term(p->sum,ctx_lift(a),context.Bvar0));
 t=logic_eq_transitive(t,logic_from_truth(g,law(p->c.s,"int-add-succ-right",true,a,b)));
 return logic_eq_transitive(t,use(law(p->c.s,"int-succ-natural",true,term(p->sum,a,b),Y),ns));
}
/* These ordinal/natural adapters are independent of the row predicate.
 * Prepare their guarded formulas once, then specialize them for both scans. */
static ConcatProof *sum_active;
static Theorem sum_zero_derive(Symbol op,Symbol a,Symbol unused,Symbol unused2){
 (void)op;(void)unused;(void)unused2;ConcatProof*p=sum_active;
 return sum_zero_raw(p,a,logic_assume(unary(p->c.nat,a)));
}
static Theorem sum_zero(ConcatProof*p,Symbol a,Theorem na){
 const ProofRecipe recipe={.library=true,.name="natural sum right zero.v1",.arity=1,
  .parameter=p->sum,.derive_for=sum_zero_derive};
 ConcatProof*saved=sum_active;sum_active=p;
 Theorem t=proof_recipe_apply(&recipe,a,Y,Y);sum_active=saved;
 return use(proof_equation(t),na);
}
static Theorem sum_step_derive(Symbol op,Symbol a,Symbol b,Symbol unused){
 (void)op;(void)unused;ConcatProof*p=sum_active;
 Symbol na=unary(p->c.nat,a),nb=unary(p->c.nat,b),g=both(na,nb);
 return sum_step_raw(p,a,b,logic_extract(g,na),logic_extract(g,nb));
}
static Theorem sum_step(ConcatProof*p,Symbol a,Symbol b,Theorem na,Theorem nb){
 const ProofRecipe recipe={.library=true,.name="natural sum ordinal successor.v1",.arity=2,
  .parameter=p->sum,.derive_for=sum_step_derive};
 ConcatProof*saved=sum_active;sum_active=p;
 Theorem t=proof_recipe_apply(&recipe,a,b,Y);sum_active=saved;
 return use(proof_equation(t),bool_implications_conjoin(na,nb));
}
static Theorem suffix_step(Symbol n,Theorem number,Theorem hypothesis) {
 ConcatProof*q=concat_active;CountProof*p=&q->c;
 Symbol g=get_thm(number)->x,a=boolean.P0,b=boolean.P1,m=unary(p->len,a),
  word=term(q->cat,a,b),data=term(boolean.Pair,word,Y),left=term(boolean.Pair,a,Y),right=term(boolean.Pair,b,Y),
  index=term(q->sum,m,n),ca=term(p->count,m,left),cb=term(p->count,n,right),c=term(p->row,n,right),total=term(q->sum,ca,cb);
 Theorem nm=logic_from_truth(g,list_truth(p->s,"list-length-natural",a,Y));
 Theorem ni=natural_sum(q,m,n,nm,number);
 Theorem nc= count_number(p,q->closed,m,left,nm),nv=count_number(p,q->closed,n,right,number);
 Theorem t=fol_object_congruence(sum_step(q,m,n,nm,number),term(p->count,context.Bvar0,ctx_lift(data)));
 t=logic_eq_transitive(t,step_at(p,index,data,ni));
 Theorem bridge=use(four_color_add_natural(p->s,m,n),nm);
 bridge=logic_eq_transitive(bridge,fol_object_congruence(normal(p,n,number),term(q->sum,ctx_lift(m),context.Bvar0)));
 Theorem access=fol_object_congruence(logic_eq_symmetry(bridge),term(p->at,ctx_lift(word),context.Bvar0));
 access=logic_eq_transitive(access,under(g,proof_equation(proof_template_instantiate(q->at_right,X,n))));
 access=observation_guarded(p,access,Y);
 access=logic_rewrite(access,proof_congruence(equality_axioms.Eq,proof_symm(row_view(p,index,word,Y)),proof_symm(row_view(p,n,b,Y))));
 t=logic_eq_transitive(t,fol_object_congruence(access,update(p,context.Bvar0,ctx_lift(term(p->count,index,data)))));
 t=logic_eq_transitive(t,fol_object_congruence(hypothesis,update(p,ctx_lift(c),context.Bvar0)));
 // Push the suffix increment through the sum; no case split on its test.
 Theorem inc=fol_object_congruence(successor(p,cb,nv),term(q->sum,ctx_lift(ca),context.Bvar0));
 inc=logic_eq_transitive(inc,sum_step(q,ca,cb,nc,nv));
 inc=logic_eq_transitive(inc,logic_eq_symmetry(successor(p,total,natural_sum(q,ca,cb,nc,nv))));
 Theorem distributed=under(g,fol_ite_argument(q->sum,c,unary(p->su,cb),cb,ca,true));
 distributed=logic_eq_transitive(distributed,fol_object_congruence(inc,ite(ctx_lift(c),context.Bvar0,ctx_lift(total))));
 t=logic_eq_transitive(t,logic_eq_symmetry(distributed));
 Theorem end=fol_object_congruence(step_at(p,n,right,number),term(q->sum,ctx_lift(ca),context.Bvar0));
 return logic_eq_transitive(t,logic_eq_symmetry(end));
}
static Theorem build_concat(void*data) {
 CountRequest*r=data;DefinitionState*s=r->s;ConcatProof p={.c=count_setup_for(s,r->intersection,r->fit,r->map_fit)};CountProof*c=&p.c;
 p.cat=require_list_concat(s);p.sum=require_integer_add(s);p.add=four_color_structure_require(s,SC_ADD);
 p.closed=count_closed(c);
 const char*ar[]={"natural-add-interval","int-natural","to-int-identity","int-add-zero-right","int-succ-natural","int-add-succ-right","to-nat-closed"};
 for(size_t i=0;i<sizeof(ar)/sizeof(*ar);++i)(void)law(s,ar[i],true,X,Y);
 (void)law(s,"nat-recursion-congruence",true,X,Y);(void)law(s,"nat-member",false,X,Y);
 (void)four_color_add_natural(s,X,Y);
 Symbol a=boolean.P0,b=boolean.P1,m=unary(c->len,a),word=term(p.cat,a,b),dataword=term(boolean.Pair,word,Y),
  left=term(boolean.Pair,a,Y),right=term(boolean.Pair,b,Y),ca=term(c->count,m,left);
 p.at_right=four_color_structural_law(s,"at-concat-right",term(c->at,word,term(p.add,m,Y)),term(c->at,b,Y));
 Symbol lt=four_color_structure_require(s,SC_LT),sub=four_color_structure_require(s,SC_SUB),ny=unary(c->norm,Y);
 (void)four_color_structural_law(s,"at-concat",term(c->at,word,Y),ite(term(lt,ny,m),term(c->at,a,ny),term(c->at,b,term(sub,ny,m))));
 FolFold folds[9],extra[5];size_t nf=count_folds(c,folds);
 FolOperator ops[]={{p.cat,0,2},{p.sum,0,2},{p.add,0,2},{lt,0,2},{sub,0,2}};fol_operators_begin(extra,5,ops);
 Theorem prefix=concat_prefix(c,p.cat);
 Theorem nm=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",a,Y));
 Theorem nc=count_number(c,p.closed,m,left,nm);
 Theorem base=fol_object_congruence(sum_zero(&p,m,nm),term(c->count,context.Bvar0,ctx_lift(dataword)));
 base=logic_eq_transitive(base,under(boolean.True,prefix));
 Theorem rz=proof_equation(proof_template_instantiate(c->zero,X,right));
 Theorem end=logic_eq_transitive(under(boolean.True,proof_congruence(p.sum,proof_refl(ca),rz)),sum_zero(&p,ca,nc));
 base=logic_eq_transitive(base,logic_eq_symmetry(end));
 Symbol k=context.Bvar0,predicate=eq_value(term(c->count,term(p.sum,ctx_lift(m),k),ctx_lift(dataword)),
  term(p.sum,ctx_lift(ca),term(c->count,k,ctx_lift(right))));
 ConcatProof*saved=concat_active;concat_active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,logic_close(base),suffix_step,p.sum);concat_active=saved;
 Symbol size=unary(c->len,b);Theorem nb=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",b,Y));
 Theorem result=at_natural(all,size,nb);
 Theorem length=list_equation(s,"list-concat-length",a,b);
 result=logic_eq_transitive(under(boolean.True,proof_congruence(c->count,length,proof_refl(dataword))),result);
 Theorem raw=exact(logic_close(result));Symbol full=full_count(c);
 raw=chain(opened(full,word,Y),raw);
 raw=chain(raw,proof_congruence(p.sum,proof_symm(opened(full,a,Y)),proof_symm(opened(full,b,Y))));
 Theorem ac=count_number(c,p.closed,m,left,nm),bc=count_number(c,p.closed,size,right,nb);
 ac=logic_rewrite(ac,proof_diagonal_congruence(c->nat,proof_symm(opened(full,a,Y))));
 bc=logic_rewrite(bc,proof_diagonal_congruence(c->nat,proof_symm(opened(full,b,Y))));
 Symbol u=term(full,a,Y),v=term(full,b,Y);
 Theorem bridge=use(four_color_add_natural(s,u,v),ac);
 bridge=logic_eq_transitive(bridge,fol_object_congruence(normal(c,v,bc),term(p.sum,ctx_lift(u),context.Bvar0)));
 raw=chain(raw,proof_symm(exact(logic_close(bridge))));
 fol_operators_end(extra,5);fol_operators_end(folds,nf);return raw;
}
Theorem four_color_list_count_concat(DefinitionState*s,Symbol lhs,Symbol rhs) {
 CountRequest r={.s=s};
 return lemma_require("lemma.fourcolor.count.concat.v1",(ThmBody){lhs,rhs,X,Y},build_concat,&r);
}

Theorem four_color_intersection_constructor(DefinitionState*s,bool concat,Symbol lhs,Symbol rhs){
 CountRequest r={.s=s,.intersection=true};
 return lemma_require(concat?"lemma.fourcolor.intersection.concat.v1":"lemma.fourcolor.intersection.cons.v1",
  (ThmBody){lhs,rhs,X,Y},concat?build_concat:build_cons,&r);
}

static Theorem fit_count_constructor(DefinitionState*s,bool concat,bool map_fit,Symbol lhs,Symbol rhs) {
 CountRequest r={.s=s,.fit=true,.map_fit=map_fit};
 Symbol count=map_fit?require_map_discharge_part_list_count(s):require_local_pattern_count(s);
 Symbol next=require_natural_successor(s),a=boolean.P0,b=boolean.P1;
 Symbol fit=map_fit?require_discharge_map_exact_fit(s):four_color_parts_require(s,PT_FIT);
 Symbol op=concat?require_list_concat(s):require_list_cons(s);
 fol_prove_unary(next);
 Symbol tail=term(count,b,Y),left=term(count,term(op,a,b),Y);
 Symbol right=concat?term(four_color_structure_require(s,SC_ADD),term(count,a,Y),tail):
  ite(term(fit,a,Y),unary(next,tail),tail);
 const char *key=map_fit?(concat?"lemma.fourcolor.map-fit.concat.v1":"lemma.fourcolor.map-fit.cons.v1"):
  (concat?"lemma.fourcolor.fit.concat.v1":"lemma.fourcolor.fit.cons.v1");
 Theorem t=lemma_require(key,
  (ThmBody){left,right,X,Y},concat?build_concat:build_cons,&r);
 return chain(fol_equal(lhs,left),chain(t,fol_equal(right,rhs)));
}

Theorem four_color_fit_count_constructor(DefinitionState*s,bool concat,Symbol lhs,Symbol rhs){
 return fit_count_constructor(s,concat,false,lhs,rhs);
}

Theorem four_color_map_fit_count_constructor(DefinitionState*s,bool concat,Symbol lhs,Symbol rhs){
 return fit_count_constructor(s,concat,true,lhs,rhs);
}

/* The zero test of a structural sum. Prove the generic equation once; its
 * successor case is immediately false and does not need the induction premise. */
typedef struct {CountProof c;Symbol add;Theorem step,nonzero;} SumZeroProof;
static SumZeroProof *sum_zero_active;
static Theorem sum_zero_step(Symbol n,Theorem number,Theorem hypothesis) {
 (void)hypothesis;SumZeroProof*p=sum_zero_active;CountProof*c=&p->c;
 Symbol g=get_thm(number)->x,z=boolean.False;
 Theorem next=successor(c,n,number);
 Theorem t=fol_object_congruence(logic_eq_symmetry(next),term(p->add,context.Bvar0,ctx_lift(Y)));
 t=logic_eq_transitive(t,under(g,proof_equation(proof_template_instantiate(p->step,n,Y))));
 t=logic_eq_argument(equality_axioms.Eq,t,z,false);
 Symbol acc=term(p->add,unary(c->norm,n),Y);
 t=logic_eq_transitive(t,under(g,proof_equation(proof_template_instantiate(p->nonzero,acc,Y))));
 Theorem right=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(next),z,false);
 right=logic_eq_transitive(right,under(g,proof_equation(proof_template_instantiate(p->nonzero,n,Y))));
 right=logic_eq_argument(boolean.And,right,eq_value(unary(c->norm,Y),z),false);
 right=logic_eq_transitive(right,under(g,chain(proof_equation(proof_instantiate(boolean.commutative,z,eq_value(unary(c->norm,Y),z))),bool_and_false(eq_value(unary(c->norm,Y),z)))));
 return logic_eq_transitive(t,logic_eq_symmetry(right));
}
static Symbol sum_zero_body(SumZeroProof*p,Symbol n,Symbol y) {
 Symbol z=boolean.False;
 return eq_value(eq_value(term(p->add,n,y),z),both(eq_value(n,z),eq_value(unary(p->c.norm,y),z)));
}
static Theorem build_sum_zero(void*data) {
 SumZeroProof p={.c=count_setup(data)};CountProof*c=&p.c;DefinitionState*s=c->s;
 p.add=four_color_structure_require(s,SC_ADD);Symbol z=boolean.False;
 p.step=four_color_structural_law(s,"add-successor",term(p.add,unary(c->su,X),Y),unary(c->su,term(p.add,unary(c->norm,X),Y)));
 p.nonzero=four_color_structural_law(s,"eq-successor-zero",eq_value(unary(c->su,X),z),z);
 Theorem zero=four_color_structural_law(s,"add-zero",term(p.add,z,Y),unary(c->norm,Y));
 FolFold folds[9],extra;size_t nf=count_folds(c,folds);FolOperator op={p.add,0,2};fol_operators_begin(&extra,1,&op);
 Theorem lhs=proof_congruence(equality_axioms.Eq,zero,proof_refl(z));
 Symbol q=eq_value(unary(c->norm,Y),z);
 Theorem rhs=proof_congruence(boolean.And,proof_equation_symm(eq_reflexive(z)),proof_refl(q));
 rhs=chain(rhs,chain(proof_equation(proof_instantiate(boolean.commutative,boolean.True,q)),proof_equation_symm(proof_instantiate(boolean.identity,q,Y))));
 Theorem base=chain(lhs,proof_symm(rhs));Symbol k=context.Bvar0;
 SumZeroProof*saved=sum_zero_active;sum_zero_active=&p;
 Theorem all=arithmetic_natural_induction(s,sum_zero_body(&p,k,ctx_lift(Y)),proof_equation(eq_introduce(base)),sum_zero_step,c->norm);sum_zero_active=saved;
 fol_operators_end(&extra,1);fol_operators_end(folds,nf);return proof_equation(all);
}
static Theorem sum_zero_law(CountProof*c,Symbol add) {
 SumZeroProof p={.c=*c,.add=add};Symbol k=context.Bvar0;
 Symbol formula=quant_all_implies(unary(c->nat,k),sum_zero_body(&p,k,ctx_lift(Y)));
 return lemma_require("lemma.fourcolor.arithmetic.sum-zero.v1",(ThmBody){boolean.True,formula,X,Y},build_sum_zero,c->s);
}
static Theorem absent_view(Symbol absent,Symbol full,Symbol list,Symbol item) {
 Theorem t=opened(absent,list,item);
 Symbol target=eq_value(term(full,list,item),boolean.False);
 if(get_thm(t)->f==target)return t;
 return chain(t,proof_congruence(equality_axioms.Eq,
  proof_symm(opened(full,list,item)),proof_refl(boolean.False)));
}
typedef struct {DefinitionState*s;Symbol lhs,rhs;} AbsentConcat;
static Theorem build_absent_concat(void*data) {
 AbsentConcat*r=data;DefinitionState*s=r->s;Symbol lhs=r->lhs,rhs=r->rhs;
 CountProof p=count_setup(s);Symbol cat=require_list_concat(s),full=four_color_structure_require(s,SC_LIST_COUNT),
  add=four_color_structure_require(s,SC_ADD),a=boolean.P0,b=boolean.P1,word=term(cat,a,b),u=term(full,a,Y),v=term(full,b,Y);
 Theorem counted=four_color_list_count_concat(s,term(full,word,Y),term(add,u,v));
 Theorem closed=count_closed(&p),zeros=sum_zero_law(&p,add);
 FolFold folds[9],extra[3];size_t nf=count_folds(&p,folds);
 FolOperator ops[]={{cat,0,2},{full,0,2},{add,0,2}};fol_operators_begin(extra,3,ops);
 Theorem na=count_number(&p,closed,unary(p.len,a),term(boolean.Pair,a,Y),logic_from_truth(boolean.True,list_truth(s,"list-length-natural",a,Y)));
 Theorem nb=count_number(&p,closed,unary(p.len,b),term(boolean.Pair,b,Y),logic_from_truth(boolean.True,list_truth(s,"list-length-natural",b,Y)));
 na=logic_rewrite(na,proof_diagonal_congruence(p.nat,proof_symm(opened(full,a,Y))));
 nb=logic_rewrite(nb,proof_diagonal_congruence(p.nat,proof_symm(opened(full,b,Y))));
 Theorem zero=at_natural(proof_equation(proof_template_instantiate(zeros,X,v)),u,na);
 Theorem normalb=fol_object_congruence(normal(&p,v,nb),both(ctx_lift(eq_value(u,boolean.False)),eq_value(context.Bvar0,boolean.False)));
 zero=logic_eq_transitive(zero,normalb);
 ThmBody call=*get_thm(theory_node(lhs).definition);Symbol absent=call.f;
 Theorem t=chain(absent_view(absent,full,word,Y),proof_congruence(equality_axioms.Eq,counted,proof_refl(boolean.False)));
 t=chain(t,exact(logic_close(zero)));
 t=chain(t,proof_congruence(boolean.And,proof_symm(absent_view(absent,full,a,Y)),proof_symm(absent_view(absent,full,b,Y))));
 t=chain(t,fol_equal(get_thm(t)->f,rhs));fol_operators_end(extra,3);fol_operators_end(folds,nf);return t;
}

Theorem four_color_list_absent_concat(DefinitionState*s,Symbol lhs,Symbol rhs,bool reverse) {
 Symbol absent=get_thm(theory_node(lhs).definition)->f;
 Symbol a=term(absent,boolean.P0,Y),b=term(absent,boolean.P1,Y),canonical=both(a,b);
 AbsentConcat r={s,lhs,canonical};
 Theorem t=lemma_require("lemma.fourcolor.count.absent-concat.v1",(ThmBody){lhs,canonical,X,Y},build_absent_concat,&r);
 if(reverse)t=chain(t,proof_equation(proof_instantiate(boolean.commutative,a,b)));
 return chain(t,fol_equal(get_thm(t)->f,rhs));
}

/* For a proposition c, I(c,0,q) = !c && q. Keep this exact Boolean
 * representation when exposing zero-count tests or closing a guarded lookup. */
static Theorem false_then(Symbol c,Symbol q) {
 Symbol nc=unary(boolean.Not,c);
 Theorem t=proof_symm(ite_swap(c,q,boolean.False));
 t=chain(t,ite_boolean_and(nc,q));
 Theorem round=chain(ite_round_not(c),proof_diagonal_congruence(boolean.Not,proof_symm(logic_proposition(c))));
 return chain(t,proof_congruence(boolean.And,round,proof_refl(q)));
}
static Theorem update_zero(CountProof*p,Symbol c,Symbol u) {
 Symbol z=boolean.False,su=unary(p->su,u),q=eq_value(u,z);
 Theorem t=fol_ite_argument(equality_axioms.Eq,c,su,u,z,false);
 Theorem nz=four_color_structural_law(p->s,"eq-successor-zero",eq_value(unary(p->su,X),z),z);
 nz=proof_equation(proof_template_instantiate(nz,u,Y));
 t=chain(t,ite_rewrite(proof_refl(c),nz,proof_refl(q)));
 return chain(t,false_then(c,q));
}
static Symbol occurrence_body(CountProof*p,Symbol n,Symbol list,Symbol index) {
 Symbol item=term(p->at,list,index),data=term(boolean.Pair,list,item);
 return term(boolean.Impl,eq_value(term(p->count,n,data),boolean.False),unary(boolean.Not,set_in(index,n)));
}
static Theorem occurrence_step(Symbol n,Theorem number,Theorem hypothesis) {
 CountProof*p=active;Symbol g=get_thm(number)->x,sn=unary(p->succ,n),item=term(p->at,X,Y),
  data=term(boolean.Pair,X,item),previous=term(p->count,n,data),row=term(p->row,n,data),
  zero=eq_value(term(p->count,sn,data),boolean.False),h=both(g,zero);
 Theorem step=logic_eq_argument(equality_axioms.Eq,step_at(p,n,data,number),boolean.False,false);
 Theorem parts=logic_eq_rewrite(logic_and_right(logic_assume(h)),logic_under(zero,step));
 parts=logic_rewrite(parts,update_zero(p,row,previous));
 Theorem earlier=logic_apply(logic_under(zero,hypothesis),logic_and_right(parts));
 // If the queried index is n, the new observation equals itself. Thus a
 // failed new row also excludes equality of the queried index with n.
 Symbol same=eq_value(Y,n);
 Theorem observed=fol_object_congruence(logic_assume(same),term(p->at,ctx_lift(X),context.Bvar0));
 observed=logic_eq_symmetry(observed);
 observed=logic_rewrite(observed,proof_symm(opened(p->row,n,data)));
 Theorem contra=chain(proof_equation(observed),bool_implies_contrapositive(same,row));
 Theorem different=use(contra,logic_and_left(parts));
 Theorem out=bool_implications_conjoin(earlier,different);
 out=logic_rewrite_reverse(out,bool_not_or(set_in(Y,n),same));
 Theorem members=exact(law(p->s,"successor-membership",false,n,Y));
 out=logic_rewrite_reverse(out,proof_diagonal_congruence(boolean.Not,members));
 return logic_curry(out);
}
static Theorem build_occurrence(void*data) {
 CountProof p=count_setup(data);Symbol k=context.Bvar0;
 (void)law(p.s,"successor-membership",false,X,Y);
 (void)four_color_structural_law(p.s,"eq-successor-zero",eq_value(unary(p.su,X),boolean.False),boolean.False);
 FolFold folds[9];size_t nf=count_folds(&p,folds);
 Theorem empty=chain(proof_diagonal_congruence(boolean.Not,set_empty(Y)),bool_evaluate(unary(boolean.Not,boolean.False)));
 Symbol zero=eq_value(term(p.count,boolean.False,term(boolean.Pair,X,term(p.at,X,Y))),boolean.False);
 Theorem base=proof_equation(logic_from_truth(zero,proof_symm(empty)));
 Symbol body=occurrence_body(&p,k,ctx_lift(X),ctx_lift(Y));
 CountProof*saved=active;active=&p;
 Theorem t=arithmetic_natural_induction(p.s,body,base,occurrence_step,p.norm);active=saved;
 fol_operators_end(folds,nf);return proof_equation(t);
}
static Theorem occurrence_law(CountProof*p) {
 Symbol k=context.Bvar0,formula=quant_all_implies(unary(p->nat,k),occurrence_body(p,k,ctx_lift(X),ctx_lift(Y)));
 return lemma_require("lemma.fourcolor.count.zero-excludes-index.v1",(ThmBody){boolean.True,formula,X,Y},build_occurrence,p->s);
}
Theorem four_color_list_present_at(DefinitionState*s,Symbol lhs,Symbol rhs) {
 CountProof p=count_setup(s);Theorem all=occurrence_law(&p);
 Symbol lt=four_color_structure_require(s,SC_LT),size=unary(p.len,X),bound=term(lt,Y,size);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 FolFold folds[9],extra;size_t nf=count_folds(&p,folds);FolOperator op={lt,0,2};fol_operators_begin(&extra,1,&op);
 Theorem at=at_natural(all,size,number);at=proof_equation(logic_close(at));
 Symbol zero=eq_value(term(p.count,size,term(boolean.Pair,X,term(p.at,X,Y))),boolean.False);
 // The invariant is already zero -> !in. Rename these two predicates,
 // then consume its meet equation directly; do not contrapose twice.
 Theorem guard=chain(opened(lt,Y,size),proof_congruence(sets.In,proof_refl(Y),exact(logic_close(normal(&p,size,number)))));
 ThmBody call=*get_thm(theory_node(lhs).definition);Theorem missing=opened(call.f,call.x,call.y);
 // The definition can already share a full-count node; match only this view.
 if(get_thm(missing)->f!=zero)missing=chain(missing,fol_equal(get_thm(missing)->f,zero));
 at=chain(at,proof_congruence(boolean.Impl,proof_symm(missing),proof_diagonal_congruence(boolean.Not,proof_symm(guard))));
 Theorem meet=bool_implies_meet(proof_as_application(at,boolean.Impl,lhs,unary(boolean.Not,bound)));
 Theorem out=chain(proof_symm(meet),proof_equation(proof_instantiate(boolean.commutative,lhs,unary(boolean.Not,bound))));
 out=chain(out,proof_symm(false_then(bound,lhs)));
 out=chain(out,fol_equal(get_thm(out)->f,rhs));fol_operators_end(&extra,1);fol_operators_end(folds,nf);return out;
}


/* Inside a checked list bound, structural lookup is ordinary function value.
 * Outside that bound it is zero; do not use this equation unconditionally. */
static Theorem bounded_value(CountProof*p,Symbol word,Symbol n,Theorem number,Theorem bound){
 Symbol g=get_thm(bound)->x,graph=require_graph_apply(p->s),tl=require_to_list(p->s),
  size=unary(p->len,word),value=term(graph,unary(tl,word),n),b=context.Bvar0;
 Theorem t=under(g,opened(p->at,word,n));
 t=logic_eq_transitive(t,fol_object_congruence(normal(p,n,number),
  ite(term(sets.In,b,ctx_lift(size)),term(graph,ctx_lift(unary(tl,word)),b),boolean.False)));
 ThmBody equality=view(get_thm(t)->y,equality_axioms.Eq),branch=view(equality.y,conditional.Ite);
 bound=fol_align_conclusion(bound,branch.x);
 return logic_eq_transitive(t,select_yes(bound,value,boolean.False));
}
Theorem four_color_bounded_value(DefinitionState*s,Symbol word,Symbol n,
    Theorem number,Theorem bound) {
 CountProof p={.s=s,.at=four_color_structure_require(s,SC_AT),
  .len=require_list_length(s),.norm=require_to_nat(s)};
 return bounded_value(&p,word,n,number,bound);
}
/* Map indexing is shared by the group and unordered-edge interpreters. */
static Symbol key_projection(Symbol value,bool edge){
 Symbol a=unary(boolean.P0,value);
 return edge?term(boolean.Pair,a,unary(boolean.P1,value)):a;
}
static Theorem projected_value(CountProof*p,Symbol mapped,Symbol body,Symbol n,
 Theorem number,Theorem bound,Theorem length,Theorem fixed,bool edge,bool normalized){
 DefinitionState*s=p->s;Symbol graph=require_graph_apply(s),tl=require_to_list(s),g=get_thm(bound)->x;
 Theorem mapped_bound=logic_rewrite_reverse(bound,proof_congruence(sets.In,proof_refl(n),length));
 Theorem value=bounded_value(p,mapped,n,number,mapped_bound);
 value=logic_eq_transitive(value,under(g,proof_congruence(graph,fixed,proof_refl(n))));
 value=logic_eq_transitive(value,use(list_truth(s,"list-map-value",term(boolean.Pair,X,n),body),bound));
 Symbol source=term(graph,unary(tl,X),n);
 Symbol read=normalized?unary(p->norm,source):key_projection(source,edge);
 value=fol_align_conclusion(value,eq_value(term(p->at,mapped,n),read));
 Theorem original=bounded_value(p,X,n,number,bound);
 Symbol projection=normalized?body:key_projection(context.Bvar0,edge);
 return logic_eq_transitive(value,logic_eq_symmetry(fol_object_congruence(original,projection)));
}
/* Counts of projected group keys are the same bounded scan. Share the index
 * and increment machinery with occurrence/intersection counts; only prove the
 * map's row equation, once, instead of unfolding it at each concrete lookup. */
static Theorem build_mapped_key_count(DefinitionState*s,bool normalized){
 CountProof p=count_setup(s),q=p;
 q.count=normalized?four_color_local_bound_require(s,LB_ID_COUNT):four_color_encoding_require(s,AD_GROUP_MEMBER_COUNT);
 q.row=normalized?four_color_local_bound_require(s,LB_ID_ROW):four_color_encoding_require(s,AD_GROUP_MEMBER_ROW);
 Symbol nx=unary(p.norm,X),u=term(q.count,nx,Y);
 char name[32];snprintf(name,sizeof(name),"%u-step",SC_OPS+AD_GROUP_MEMBER_COUNT);
 q.step=four_color_structural_law(s,name,term(q.count,unary(p.su,X),Y),update(&q,term(q.row,nx,Y),u));
 snprintf(name,sizeof(name),"%u-zero",SC_OPS+AD_GROUP_MEMBER_COUNT);
 q.zero=four_color_structural_law(s,name,term(q.count,boolean.False,Y),boolean.False);
 Symbol keys=normalized?four_color_natural_keys_require(s):four_color_ordered_require(s,OT_GROUP_KEYS);
 Symbol mapped=unary(keys,X),map=require_list_map(s),body=unary(normalized?p.norm:boolean.P0,context.Bvar0),
  tl=require_to_list(s),graph=require_graph_apply(s),size=unary(p.len,X),
  key=normalized?unary(p.norm,Y):Y,left=term(boolean.Pair,normalized?X:Y,normalized?Y:X),right=term(boolean.Pair,mapped,key);
 (void)list_truth(s,"list-map-value",X,body);(void)list_truth(s,"list-map-valid",X,body);
 (void)list_equation(s,"list-map-length",X,body);(void)list_truth(s,"list-index-induction",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);(void)law(s,"nat-member",false,X,Y);
 Theorem size_number=list_truth(s,"list-length-natural",X,Y);
 FolFold folds[8],extra[5];size_t nf=count_folds(&p,folds);
 FolOperator ops[]={{q.count,0,2},{q.row,0,2},{map,2,2},{tl,0,1},{graph,0,2}};fol_operators_begin(extra,5,ops);
 Theorem kd=opened(keys,X,X);
 Theorem length=chain(proof_diagonal_congruence(p.len,kd),list_equation(s,"list-map-length",X,body));
 Theorem valid=use(list_truth(s,"to-list-identity",term(map,X,body),Y),
  logic_from_truth(boolean.True,list_truth(s,"list-map-valid",X,body)));
 Theorem fixed=chain(proof_diagonal_congruence(tl,kd),exact(logic_close(valid)));
 Symbol k=context.Bvar0,predicate=eq_value(term(q.count,k,ctx_lift(left)),term(p.count,k,ctx_lift(right)));
 Theorem rule=list_truth(s,"list-index-induction",X,predicate);
 ThmBody imp=view(get_thm(rule)->f,boolean.Impl),prem=view(imp.x,boolean.And);
 Theorem zero=proof_equation(proof_template_instantiate(q.zero,X,left));
 zero=chain(zero,proof_symm(proof_equation(proof_template_instantiate(p.zero,X,right))));
 Theorem base=logic_from_truth(boolean.True,proof_equation(eq_introduce(zero)));
 base=logic_rewrite_reverse(base,chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate)));
 base=fol_align_conclusion(base,prem.x);
 Symbol all=prem.y,n=fol_witness(all,false);
 ThmBody st=view(get_thm(fol_evaluate(n,fol_body(all,false)))->f,boolean.Impl),ih=view(st.y,boolean.Impl);
 Symbol g=both(both(boolean.True,st.x),ih.x);
 Theorem bound=logic_extract(g,st.x),hyp=logic_extract(g,ih.x);
 Theorem number=use(law(s,"nat-member",false,size,n),bool_implications_conjoin(logic_from_truth(g,size_number),bound));
 number=fol_align_conclusion(number,unary(p.nat,n));
 Theorem value=projected_value(&p,mapped,body,n,number,bound,length,fixed,false,normalized);
 Theorem rows=logic_eq_argument(equality_axioms.Eq,value,key,false);
 rows=logic_rewrite(rows,proof_congruence(equality_axioms.Eq,
  proof_symm(opened(p.row,n,right)),proof_symm(opened(q.row,n,left))));
 Theorem t=step_at(&q,n,left,number);Symbol acc=term(q.count,n,left),test=term(p.row,n,right);
 t=logic_eq_transitive(t,fol_object_congruence(logic_eq_symmetry(rows),update(&p,context.Bvar0,ctx_lift(acc))));
 hyp=fol_align_conclusion(hyp,eq_value(acc,term(p.count,n,right)));
 t=logic_eq_transitive(t,fol_object_congruence(hyp,update(&p,ctx_lift(test),context.Bvar0)));
 t=logic_eq_transitive(t,logic_eq_symmetry(step_at(&p,n,right,number)));
 t=fol_align_conclusion(t,ih.y);
 Theorem steps=fol_all_intro(all,logic_curry(logic_curry(t)));
 Theorem result=use(rule,bool_implications_conjoin(base,steps));
 result=logic_rewrite(result,chain(ite_round_definition(ctx_let(size,predicate)),fol_evaluate(size,predicate)));
 result=fol_align_conclusion(result,eq_value(term(q.count,size,left),term(p.count,size,right)));
 Symbol full=normalized?four_color_local_index_count_require(s):four_color_ordered_require(s,OT_GROUP_COUNT);
 Theorem out=chain(opened(full,X,Y),exact(logic_close(result)));
 Theorem target=opened(four_color_structure_require(s,SC_LIST_COUNT),mapped,key);
 target=chain(target,proof_congruence(p.count,length,proof_refl(right)));
 out=chain(out,proof_symm(target));
 fol_operators_end(extra,5);fol_operators_end(folds,nf);return out;
}
static Theorem build_group_count(void*data){return build_mapped_key_count(data,false);}
static Theorem build_normalized_count(void*data){return build_mapped_key_count(data,true);}
Theorem four_color_projected_group_count(DefinitionState*s,Symbol lhs,Symbol rhs){
 return lemma_require("lemma.fourcolor.projected-group-count.v1",(ThmBody){lhs,rhs,X,Y},build_group_count,s);
}
Theorem four_color_normalized_index_count(DefinitionState*s,Symbol lhs,Symbol rhs){
 return lemma_require("lemma.fourcolor.normalized-index-count.v1",(ThmBody){lhs,rhs,X,Y},build_normalized_count,s);
}

static Theorem select_no(Theorem no,Symbol c,Symbol a,Symbol b){
 return logic_eq_transitive(under(get_thm(no)->x,proof_symm(ite_swap(c,b,a))),select_yes(no,b,a));
}
static Theorem test_value(Theorem fact,Symbol c,bool yes){
 Symbol g=get_thm(fact)->x;
 Theorem t=under(g,logic_proposition(c));
 return logic_eq_transitive(t,yes?select_yes(fact,boolean.True,boolean.False):select_no(fact,c,boolean.True,boolean.False));
}
static Theorem cases(Symbol g,Symbol c,Theorem yes,Theorem no){
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(c))),yes,no);
}
static Theorem object_binary(Symbol op,Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 Theorem first=fol_object_congruence(a,term(op,context.Bvar0,ctx_lift(y.x)));
 return logic_eq_transitive(first,fol_object_congruence(b,term(op,ctx_lift(x.y),context.Bvar0)));
}
static Theorem sum_increment(ConcatProof*p,Symbol a,Symbol b,Theorem na,Theorem nb,bool left){
 CountProof*c=&p->c;Symbol g=get_thm(na)->x,sum=term(p->sum,a,b);
 Theorem t;
 if(left){
  t=under(g,exact(law(c->s,"int-add-comm",true,unary(c->su,a),b)));
  t=logic_eq_transitive(t,fol_object_congruence(successor(c,a,na),term(p->sum,ctx_lift(b),context.Bvar0)));
  t=logic_eq_transitive(t,sum_step(p,b,a,nb,na));
  t=logic_eq_transitive(t,under(g,proof_diagonal_congruence(c->succ,exact(law(c->s,"int-add-comm",true,b,a)))));
 }else{
  t=fol_object_congruence(successor(c,b,nb),term(p->sum,ctx_lift(a),context.Bvar0));
  t=logic_eq_transitive(t,sum_step(p,a,b,na,nb));
 }
 return logic_eq_transitive(t,logic_eq_symmetry(successor(c,sum,natural_sum(p,a,b,na,nb))));
}
/* One generic two-counter step. A loop has a single orientation. Otherwise
 * matching one orientation excludes the other, so at most one counter grows.
 * The false first-orientation branch keeps the other test symbolic. */
static ConcatProof *edge_active;
static Theorem edge_update_derive(Symbol unused,Symbol query,Symbol entry,Symbol counts){
 (void)unused;ConcatProof*p=edge_active;CountProof*c=&p->c;
 Symbol a=unary(boolean.P0,counts),b=unary(boolean.P1,counts),
  q0=unary(boolean.P0,query),q1=unary(boolean.P1,query),
  q=term(boolean.Pair,q0,q1),r=term(boolean.Pair,q1,q0),v=key_projection(entry,true),
  e=eq_value(q0,q1),f=eq_value(v,q),h=eq_value(v,r),either=term(boolean.Or,f,h),
  g=both(unary(c->nat,a),unary(c->nat,b)),sum=term(p->sum,a,b),
  before=ite(e,a,sum),lhs=update(c,either,before),
  after=term(p->sum,update(c,f,a),update(c,h,b)),rhs=ite(e,update(c,f,a),after);
 Symbol ge=both(g,e);Theorem loop=logic_extract(ge,e);
 Theorem fq=fol_object_congruence(loop,eq_value(ctx_lift(v),term(boolean.Pair,context.Bvar0,ctx_lift(q1))));
 Theorem fr=fol_object_congruence(loop,eq_value(ctx_lift(v),term(boolean.Pair,ctx_lift(q1),context.Bvar0)));
 Theorem same=logic_eq_transitive(fr,logic_eq_symmetry(fq));
 Theorem disj=fol_object_congruence(same,term(boolean.Or,ctx_lift(f),context.Bvar0));
 disj=logic_eq_transitive(disj,under(ge,bool_or_idempotent(f)));
 Theorem lt=fol_object_congruence(select_yes(loop,a,sum),update(c,ctx_lift(either),context.Bvar0));
 lt=logic_eq_transitive(lt,fol_object_congruence(disj,update(c,context.Bvar0,ctx_lift(a))));
 Theorem yes=logic_eq_transitive(lt,logic_eq_symmetry(select_yes(loop,update(c,f,a),after)));
 Symbol ne=unary(boolean.Not,e),gn=both(g,ne),gf=both(gn,f),nf=unary(boolean.Not,f),gf0=both(gn,nf);
 /* f && h implies equal endpoints, by projecting q=r. */
 Symbol gh=both(gf,h);
 Theorem qr=logic_eq_transitive(logic_eq_symmetry(logic_extract(gh,f)),logic_extract(gh,h));
 Theorem ep=fol_object_congruence(qr,unary(boolean.P0,context.Bvar0));
 ep=fol_align_conclusion(ep,e);ep=logic_curry(ep);
 ep=logic_rewrite(ep,bool_implies_contrapositive(h,e));
 Theorem noth=logic_apply(ep,logic_extract(gf,ne));
 Theorem cv=test_value(logic_extract(gf,f),f,true),dv=test_value(noth,h,false);
 Theorem ortrue=logic_eq_congruence(boolean.Or,cv,dv);
 ortrue=logic_eq_transitive(ortrue,under(gf,bool_evaluate(term(boolean.Or,boolean.True,boolean.False))));
 lt=fol_object_congruence(select_no(logic_extract(gf,ne),e,a,sum),update(c,ctx_lift(either),context.Bvar0));
 lt=logic_eq_transitive(lt,fol_object_congruence(ortrue,update(c,context.Bvar0,ctx_lift(sum))));
 lt=logic_eq_transitive(lt,under(gf,ite_true(unary(c->su,sum),sum)));
 Theorem rt=select_no(logic_extract(gf,ne),e,update(c,f,a),after);
 rt=logic_eq_transitive(rt,object_binary(p->sum,select_yes(logic_extract(gf,f),unary(c->su,a),a),select_no(noth,h,unary(c->su,b),b)));
 rt=logic_eq_transitive(rt,sum_increment(p,a,b,logic_extract(gf,unary(c->nat,a)),logic_extract(gf,unary(c->nat,b)),true));
 Theorem first=logic_eq_transitive(lt,logic_eq_symmetry(rt));
 /* If f is false, distribute just the remaining symbolic test h. */
 cv=test_value(logic_extract(gf0,nf),f,false);
 Theorem orh=fol_object_congruence(cv,term(boolean.Or,context.Bvar0,ctx_lift(h)));
 orh=logic_eq_transitive(orh,under(gf0,chain(bool_or_commutative(boolean.False,h),bool_or_false(h))));
 lt=fol_object_congruence(select_no(logic_extract(gf0,ne),e,a,sum),update(c,ctx_lift(either),context.Bvar0));
 lt=logic_eq_transitive(lt,fol_object_congruence(orh,update(c,context.Bvar0,ctx_lift(sum))));
 rt=select_no(logic_extract(gf0,ne),e,update(c,f,a),after);
 rt=logic_eq_transitive(rt,fol_object_congruence(select_no(logic_extract(gf0,nf),f,unary(c->su,a),a),term(p->sum,context.Bvar0,ctx_lift(update(c,h,b)))));
 rt=logic_eq_transitive(rt,under(gf0,fol_ite_argument(p->sum,h,unary(c->su,b),b,a,true)));
 Theorem inc=sum_increment(p,a,b,logic_extract(gf0,unary(c->nat,a)),logic_extract(gf0,unary(c->nat,b)),false);
 rt=logic_eq_transitive(rt,fol_object_congruence(inc,ite(ctx_lift(h),context.Bvar0,ctx_lift(sum))));
 Theorem second=logic_eq_transitive(lt,logic_eq_symmetry(rt));
 Theorem result=cases(g,e,yes,cases(gn,f,first,second));
 return fol_align_conclusion(result,eq_value(lhs,rhs));
}
static Theorem edge_update(ConcatProof*p,Symbol query,Symbol entry,Symbol a,Symbol b,Theorem na,Theorem nb){
 const ProofRecipe recipe={.library=true,.name="fourcolor unordered edge count step.v1",.arity=3,.parameter=p->sum,.derive_for=edge_update_derive};
 ConcatProof*saved=edge_active;edge_active=p;
 Theorem t=proof_recipe_apply(&recipe,query,entry,term(boolean.Pair,a,b));edge_active=saved;
 return use(proof_equation(t),bool_implications_conjoin(na,nb));
}
static Theorem edge_row(CountProof*q,Symbol n,Symbol entry,Symbol query,Theorem pairs){
 Symbol v=key_projection(entry,true),a=key_projection(query,true),
  b=term(boolean.Pair,unary(boolean.P1,query),unary(boolean.P0,query));
 Theorem forward=chain(eq_symmetric_values(v,a),proof_equation(proof_template_instantiate(pairs,query,entry)));
 Theorem backward=chain(eq_symmetric_values(v,b),proof_equation(proof_template_instantiate(pairs,b,entry)));
 ThmBody conjunction=view(get_thm(backward)->f,boolean.And);
 backward=chain(backward,proof_equation(proof_instantiate(boolean.commutative,conjunction.x,conjunction.y)));
 return chain(opened(q->row,n,term(boolean.Pair,query,X)),proof_symm(proof_congruence(boolean.Or,forward,backward)));
}
static Theorem build_edge_count(void*data){
 DefinitionState*s=data;ConcatProof cp={.c=count_setup(s)};CountProof*p=&cp.c,q=*p;
 cp.sum=require_integer_add(s);cp.closed=count_closed(p);
 q.count=four_color_encoding_require(s,AD_EDGE_MATCH_COUNT);q.row=four_color_encoding_require(s,AD_EDGE_MATCH_ROW);
 Symbol nx=unary(p->norm,X),u=term(q.count,nx,Y);char name[32];
 snprintf(name,sizeof(name),"%u-step",SC_OPS+AD_EDGE_MATCH_COUNT);
 q.step=four_color_structural_law(s,name,term(q.count,unary(p->su,X),Y),update(&q,term(q.row,nx,Y),u));
 snprintf(name,sizeof(name),"%u-zero",SC_OPS+AD_EDGE_MATCH_COUNT);
 q.zero=four_color_structural_law(s,name,term(q.count,boolean.False,Y),boolean.False);
 Symbol keys=four_color_ordered_require(s,OT_EDGE_KEYS),mapped=unary(keys,X),map=require_list_map(s),
  body=key_projection(context.Bvar0,true),tl=require_to_list(s),graph=require_graph_apply(s),
  size=unary(p->len,X),left=term(boolean.Pair,Y,X),qa=key_projection(Y,true),
  qb=term(boolean.Pair,unary(boolean.P1,Y),unary(boolean.P0,Y)),
  da=term(boolean.Pair,mapped,qa),db=term(boolean.Pair,mapped,qb),e=eq_value(unary(boolean.P0,Y),unary(boolean.P1,Y));
 (void)list_truth(s,"list-map-value",X,body);(void)list_truth(s,"list-map-valid",X,body);
 (void)list_equation(s,"list-map-length",X,body);(void)list_truth(s,"list-index-induction",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);(void)law(s,"nat-member",false,X,Y);
 const char*ar[]={"natural-add-interval","int-natural","to-int-identity","int-add-zero-right","int-succ-natural","int-add-succ-right","int-add-comm"};
 for(size_t i=0;i<sizeof(ar)/sizeof(*ar);++i)(void)law(s,ar[i],true,X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem size_number=list_truth(s,"list-length-natural",X,Y);
 Theorem pairs=four_color_structural_law(s,"encoding-eq-pairs",eq_value(key_projection(X,true),key_projection(Y,true)),
  both(eq_value(unary(boolean.P0,X),unary(boolean.P0,Y)),eq_value(unary(boolean.P1,X),unary(boolean.P1,Y))));
 FolFold folds[8],extra[6];size_t nf=count_folds(p,folds);
 FolOperator ops[]={{q.count,0,2},{q.row,0,2},{map,2,2},{tl,0,1},{graph,0,2},{cp.sum,0,2}};fol_operators_begin(extra,6,ops);
 Theorem kd=opened(keys,X,X),length=chain(proof_diagonal_congruence(p->len,kd),list_equation(s,"list-map-length",X,body));
 Theorem valid=use(list_truth(s,"to-list-identity",term(map,X,body),Y),logic_from_truth(boolean.True,list_truth(s,"list-map-valid",X,body)));
 Theorem fixed=chain(proof_diagonal_congruence(tl,kd),exact(logic_close(valid)));
 Symbol k=context.Bvar0,ca=term(p->count,k,ctx_lift(da)),cb=term(p->count,k,ctx_lift(db)),
  predicate=eq_value(term(q.count,k,ctx_lift(left)),ite(ctx_lift(e),ca,term(cp.sum,ca,cb)));
 Theorem rule=list_truth(s,"list-index-induction",X,predicate);
 ThmBody imp=view(get_thm(rule)->f,boolean.Impl),prem=view(imp.x,boolean.And);
 Theorem zero=proof_equation(proof_template_instantiate(q.zero,X,left));
 Theorem za=proof_equation(proof_template_instantiate(p->zero,X,da)),zb=proof_equation(proof_template_instantiate(p->zero,X,db));
 Theorem zs=chain(proof_congruence(cp.sum,za,zb),exact(logic_close(sum_zero(&cp,boolean.False,logic_from_truth(boolean.True,law(s,"nat-zero",false,X,Y))))));
 Theorem target=chain(ite_rewrite(proof_refl(e),za,zs),ite_diagonal(e,boolean.False));
 zero=chain(zero,proof_symm(target));
 Theorem base=under(boolean.True,zero);
 base=logic_rewrite_reverse(base,chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate)));
 base=fol_align_conclusion(base,prem.x);
 Symbol all=prem.y,n=fol_witness(all,false);
 ThmBody st=view(get_thm(fol_evaluate(n,fol_body(all,false)))->f,boolean.Impl),ih=view(st.y,boolean.Impl);
 Symbol g=both(both(boolean.True,st.x),ih.x);
 Theorem bound=logic_extract(g,st.x),hyp=logic_extract(g,ih.x);
 Theorem number=use(law(s,"nat-member",false,size,n),bool_implications_conjoin(logic_from_truth(g,size_number),bound));
 number=fol_align_conclusion(number,unary(p->nat,n));
 Theorem value=projected_value(p,mapped,body,n,number,bound,length,fixed,true,false);
 Symbol entry=term(p->at,X,n),v=key_projection(entry,true),f=eq_value(v,qa),h=eq_value(v,qb),either=term(boolean.Or,f,h),
  a=term(p->count,n,da),b=term(p->count,n,db),acc=term(q.count,n,left);
 Theorem t=step_at(&q,n,left,number),row=edge_row(&q,n,entry,Y,pairs);
 t=logic_eq_transitive(t,under(g,ite_rewrite(row,proof_refl(unary(p->su,acc)),proof_refl(acc))));
 hyp=fol_align_conclusion(hyp,eq_value(acc,ite(e,a,term(cp.sum,a,b))));
 t=logic_eq_transitive(t,fol_object_congruence(hyp,update(p,ctx_lift(either),context.Bvar0)));
 Theorem na=count_number(p,cp.closed,n,da,number),nb=count_number(p,cp.closed,n,db,number);
 t=logic_eq_transitive(t,edge_update(&cp,Y,entry,a,b,na,nb));
 Theorem fa=logic_eq_argument(equality_axioms.Eq,value,qa,false),fb=logic_eq_argument(equality_axioms.Eq,value,qb,false);
 fa=logic_eq_transitive(under(g,opened(p->row,n,da)),fa);fb=logic_eq_transitive(under(g,opened(p->row,n,db)),fb);
 Theorem sa=logic_eq_transitive(step_at(p,n,da,number),fol_object_congruence(fa,update(p,context.Bvar0,ctx_lift(a))));
 Theorem sb=logic_eq_transitive(step_at(p,n,db,number),fol_object_congruence(fb,update(p,context.Bvar0,ctx_lift(b))));
 sa=logic_eq_symmetry(sa);sb=logic_eq_symmetry(sb);
 Theorem branches=logic_eq_congruence(boolean.Pair,sa,object_binary(cp.sum,sa,sb));
 t=logic_eq_transitive(t,logic_eq_argument(conditional.Ite,branches,e,true));
 t=fol_align_conclusion(t,ih.y);
 Theorem steps=fol_all_intro(all,logic_curry(logic_curry(t)));
 Theorem result=use(rule,bool_implications_conjoin(base,steps));
 result=logic_rewrite(result,chain(ite_round_definition(ctx_let(size,predicate)),fol_evaluate(size,predicate)));
 a=term(p->count,size,da);b=term(p->count,size,db);
 result=fol_align_conclusion(result,eq_value(term(q.count,size,left),ite(e,a,term(cp.sum,a,b))));
 Theorem out=chain(opened(four_color_ordered_require(s,OT_EDGE_COUNT),X,Y),exact(logic_close(result)));
 Symbol full=four_color_structure_require(s,SC_LIST_COUNT),af=term(full,mapped,qa),bf=term(full,mapped,qb);
 Theorem ae=chain(opened(full,mapped,qa),proof_congruence(p->count,length,proof_refl(da)));
 Theorem be=chain(opened(full,mapped,qb),proof_congruence(p->count,length,proof_refl(db)));
 out=chain(out,ite_rewrite(proof_refl(e),proof_symm(ae),proof_congruence(cp.sum,proof_symm(ae),proof_symm(be))));
 Theorem sn=logic_from_truth(boolean.True,size_number);
 na=count_number(p,cp.closed,size,da,sn);nb=count_number(p,cp.closed,size,db,sn);
 na=logic_rewrite(na,proof_diagonal_congruence(p->nat,proof_symm(ae)));nb=logic_rewrite(nb,proof_diagonal_congruence(p->nat,proof_symm(be)));
 Theorem bridge=use(four_color_add_natural(s,af,bf),na);
 bridge=logic_eq_transitive(bridge,fol_object_congruence(normal(p,bf,nb),term(cp.sum,ctx_lift(af),context.Bvar0)));
 out=chain(out,ite_rewrite(proof_refl(e),proof_refl(af),proof_symm(exact(logic_close(bridge)))));
 fol_operators_end(extra,6);fol_operators_end(folds,nf);return out;
}
Theorem four_color_projected_edge_count(DefinitionState*s,Symbol lhs,Symbol rhs){
 return lemma_require("lemma.fourcolor.projected-edge-count.v1",(ThmBody){lhs,rhs,X,Y},build_edge_count,s);
}

/* A natural sum at most one has a zero summand. The successor case needs
 * only the existing zero-test theorem, not an order theory. */
typedef struct {ConcatProof p;Theorem zeros,step,nonzero,equal_successors;} SmallSum;
static SmallSum *small_sum_active;
static Symbol small_count(Symbol su,Symbol a){return term(boolean.Or,eq_value(a,boolean.False),eq_value(a,unary(su,boolean.False)));}
static Theorem count_eq_chain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem count_apply(Theorem rule,Theorem fact){return logic_apply(rule,fol_align_conclusion(fact,view(get_thm(rule)->y,boolean.Impl).x));}
static Theorem count_rewrite(Theorem fact,Theorem eq){return logic_eq_rewrite(fol_align_conclusion(fact,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);}
static Theorem add_number(ConcatProof*p,Symbol a,Symbol b,Theorem na,Theorem nb){
 CountProof*c=&p->c;
 Theorem bridge=use(four_color_add_natural(c->s,a,b),na);
 bridge=count_eq_chain(bridge,fol_object_congruence(normal(c,b,nb),term(p->sum,ctx_lift(a),context.Bvar0)));
 Theorem number=natural_sum(p,a,b,na,nb);
 return count_rewrite(number,fol_object_congruence(logic_eq_symmetry(bridge),unary(c->nat,context.Bvar0)));
}
static Symbol small_sum_claim(SmallSum*p,Symbol n,Symbol y){
 CountProof*c=&p->p.c;Symbol total=term(p->p.add,n,y);
 return term(boolean.Impl,unary(c->nat,y),term(boolean.Impl,small_count(c->su,total),term(boolean.Or,eq_value(n,boolean.False),eq_value(y,boolean.False))));
}
static Theorem small_sum_step(Symbol n,Theorem number,Theorem hypothesis){
 (void)hypothesis;SmallSum*p=small_sum_active;CountProof*c=&p->p.c;
 Symbol sn=unary(c->succ,n),old=term(p->p.add,n,Y),sum=term(p->p.add,sn,Y),ny=unary(c->nat,Y),sm=small_count(c->su,sum),
  g=both(both(get_thm(number)->x,ny),sm),z=boolean.False,one=unary(c->su,z),want=term(boolean.Or,eq_value(sn,z),eq_value(Y,z));
 number=logic_weaken(g,number);Theorem yn=logic_extract(g,ny);
 Theorem step=fol_object_congruence(logic_eq_symmetry(successor(c,n,number)),term(p->p.add,context.Bvar0,ctx_lift(Y)));
 step=count_eq_chain(step,under(g,proof_equation(proof_template_instantiate(p->step,n,Y))));
 step=count_eq_chain(step,fol_object_congruence(normal(c,n,number),unary(c->su,term(p->p.add,context.Bvar0,ctx_lift(Y)))));
 Symbol ga=both(g,eq_value(sum,z)),gb=both(g,eq_value(sum,one));
 Theorem no=fol_object_congruence(logic_weaken(ga,step),eq_value(context.Bvar0,ctx_lift(z)));
 no=count_eq_chain(no,under(ga,proof_equation(proof_template_instantiate(p->nonzero,old,Y))));
 Theorem bad=count_rewrite(logic_extract(ga,eq_value(sum,z)),no);
 bad=logic_contradiction(bad,logic_from_truth(ga,proof_symm(bool_evaluate(unary(boolean.Not,z)))),want);
 Theorem to_one=count_eq_chain(logic_eq_symmetry(logic_weaken(gb,step)),logic_extract(gb,eq_value(sum,one)));
 Theorem eqstep=proof_equation(proof_template_instantiate(p->equal_successors,old,z));
 to_one=logic_rewrite(to_one,eqstep);
 Theorem oldn=add_number(&p->p,n,Y,logic_weaken(gb,number),logic_weaken(gb,yn));
 Theorem normalization=fol_object_congruence(normal(c,old,oldn),eq_value(context.Bvar0,ctx_lift(unary(c->norm,z))));
 normalization=count_eq_chain(normalization,under(gb,proof_congruence(equality_axioms.Eq,proof_refl(old),four_color_structural_law(c->s,"nat-normal-zero",unary(c->norm,z),z))));
 to_one=count_rewrite(to_one,normalization);
 Theorem zero=at_natural(p->zeros,n,logic_weaken(gb,number));
 Theorem parts=count_rewrite(to_one,zero);Theorem yz=logic_and_right(parts);
 yz=count_rewrite(yz,fol_object_congruence(normal(c,Y,logic_weaken(gb,yn)),eq_value(context.Bvar0,ctx_lift(z))));
 Theorem good=logic_or_intro(yz,eq_value(sn,z),true);
 return logic_curry(logic_curry(logic_or_cases(logic_extract(g,sm),bad,good)));
}
static Theorem build_small_sum(void*data){
 DefinitionState*s=data;SmallSum p={.p={.c=count_setup(s)}};CountProof*c=&p.p.c;
 p.p.add=four_color_structure_require(s,SC_ADD);p.p.sum=require_integer_add(s);Symbol z=boolean.False;
 p.zeros=sum_zero_law(c,p.p.add);
 p.step=four_color_structural_law(s,"add-successor",term(p.p.add,unary(c->su,X),Y),unary(c->su,term(p.p.add,unary(c->norm,X),Y)));
 p.nonzero=four_color_structural_law(s,"eq-successor-zero",eq_value(unary(c->su,X),z),z);
 p.equal_successors=four_color_structural_law(s,"eq-successors",eq_value(unary(c->su,X),unary(c->su,Y)),eq_value(unary(c->norm,X),unary(c->norm,Y)));
 (void)four_color_add_natural(s,X,Y);(void)law(s,"natural-add-interval",true,X,Y);
 FolFold folds[9],extra[2];size_t nf=count_folds(c,folds);FolOperator ops[]={{p.p.add,0,2},{p.p.sum,0,2}};fol_operators_begin(extra,2,ops);
 Symbol g=both(unary(c->nat,Y),small_count(c->su,term(p.p.add,z,Y)));
 Theorem base=logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(z))),eq_value(Y,z),false);
 base=proof_equation(logic_curry(base));
 SmallSum*saved=small_sum_active;small_sum_active=&p;
 Theorem all=arithmetic_natural_induction(s,small_sum_claim(&p,context.Bvar0,ctx_lift(Y)),base,small_sum_step,c->norm);small_sum_active=saved;
 fol_operators_end(extra,2);fol_operators_end(folds,nf);return proof_equation(all);
}
static Theorem small_sum_law(CountProof*c,Symbol add){
 SmallSum p={.p={.c=*c,.add=add}};Symbol formula=quant_all_implies(unary(c->nat,context.Bvar0),small_sum_claim(&p,context.Bvar0,ctx_lift(Y)));
 return lemma_require("lemma.fourcolor.arithmetic.small-sum.v1",(ThmBody){boolean.True,formula,X,Y},build_small_sum,c->s);
}
/* X=(left,right), Y=query. A concatenated count 0/1 excludes overlap. */
static Theorem build_small_concat(void*data){
 DefinitionState*s=data;CountProof p=count_setup(s);Symbol cat=require_list_concat(s),full=four_color_structure_require(s,SC_LIST_COUNT),
  absent=four_color_list_absent_require(s),add=four_color_structure_require(s,SC_ADD),a=boolean.P0,b=boolean.P1,word=term(cat,a,b),
  u=term(full,a,Y),v=term(full,b,Y),count=term(full,word,Y),g=small_count(p.su,count);
 Theorem counted=four_color_list_count_concat(s,count,term(add,u,v)),closed=count_closed(&p),small=small_sum_law(&p,add);
 FolFold folds[9],extra[4];size_t nf=count_folds(&p,folds);FolOperator ops[]={{cat,0,2},{full,0,2},{add,0,2},{absent,0,2}};fol_operators_begin(extra,4,ops);
 Theorem na=count_number(&p,closed,unary(p.len,a),term(boolean.Pair,a,Y),logic_from_truth(g,list_truth(s,"list-length-natural",a,Y)));
 Theorem nb=count_number(&p,closed,unary(p.len,b),term(boolean.Pair,b,Y),logic_from_truth(g,list_truth(s,"list-length-natural",b,Y)));
 na=logic_rewrite(na,proof_diagonal_congruence(p.nat,proof_symm(opened(full,a,Y))));
 nb=logic_rewrite(nb,proof_diagonal_congruence(p.nat,proof_symm(opened(full,b,Y))));
 Theorem rule=at_natural(proof_equation(proof_template_instantiate(small,X,v)),u,na);rule=count_apply(rule,nb);
 Theorem premise=logic_rewrite(logic_assume(g),proof_congruence(boolean.Or,proof_congruence(equality_axioms.Eq,counted,proof_refl(boolean.False)),proof_congruence(equality_axioms.Eq,counted,proof_refl(unary(p.su,boolean.False)))));
 Theorem out=count_apply(rule,premise);
 out=logic_rewrite(out,proof_congruence(boolean.Or,proof_symm(absent_view(absent,full,a,Y)),proof_symm(absent_view(absent,full,b,Y))));
 fol_operators_end(extra,4);fol_operators_end(folds,nf);return proof_equation(out);
}
Theorem four_color_concat_small_disjoint(DefinitionState*s){
 Symbol cat=require_list_concat(s),full=four_color_structure_require(s,SC_LIST_COUNT),absent=four_color_list_absent_require(s),su=require_natural_successor(s),
  count=term(full,term(cat,boolean.P0,boolean.P1),Y),no=term(boolean.Or,term(absent,boolean.P0,Y),term(absent,boolean.P1,Y)),formula=term(boolean.Impl,small_count(su,count),no);
 return lemma_require("lemma.fourcolor.count.small-concat-disjoint.v1",(ThmBody){boolean.True,formula,X,Y},build_small_concat,s);
}

/* Generic right-concatenation interface: no ordered-summary dependency. */
typedef struct {ConcatProof p;Theorem absent_concat;Symbol full;} RightConcat;
static RightConcat *right_concat_active;
static Symbol right_disjoint(RightConcat*p,Symbol data){
 Symbol b=context.Bvar0,a=unary(boolean.P0,data),c=unary(boolean.P1,data);
 return quant_all(term(boolean.Or,term(p->p.c.absent,ctx_lift(a),b),term(p->p.c.absent,ctx_lift(c),b)));
}
static Symbol right_prefix(RightConcat*p,Symbol n,Symbol word,Symbol data,Symbol disjoint){
 Symbol a=unary(boolean.P0,data),b=unary(boolean.P1,data),cat=term(p->p.cat,a,b),
  whole=term(p->p.c.count,n,term(boolean.Pair,word,cat)),
  left=term(p->p.c.count,n,term(boolean.Pair,word,a)),right=term(p->p.c.count,n,term(boolean.Pair,word,b));
 return term(boolean.Impl,disjoint,eq_value(whole,term(p->p.sum,left,right)));
}
static Theorem count_true(Theorem fact){
 Symbol g=get_thm(fact)->x,c=get_thm(fact)->y;
 return logic_equivalence(logic_curry(logic_from_truth(both(g,c),proof_refl(boolean.True))),logic_curry(logic_weaken(both(g,boolean.True),fact)));
}
static Theorem sum_update_right(ConcatProof*p,Symbol test,Symbol a,Symbol b,Theorem na,Theorem nb){
 CountProof*c=&p->c;Symbol g=get_thm(na)->x,total=term(p->sum,a,b);
 Theorem inc=fol_object_congruence(successor(c,b,nb),term(p->sum,ctx_lift(a),context.Bvar0));
 inc=count_eq_chain(inc,sum_step(p,a,b,na,nb));
 inc=count_eq_chain(inc,logic_eq_symmetry(successor(c,total,natural_sum(p,a,b,na,nb))));
 Theorem t=under(g,fol_ite_argument(p->sum,test,unary(c->su,b),b,a,true));
 return count_eq_chain(t,fol_object_congruence(inc,ite(ctx_lift(test),context.Bvar0,ctx_lift(total))));
}
static Theorem sum_update(ConcatProof*p,Symbol test,Symbol a,Symbol b,Theorem na,Theorem nb,bool left){
 if(!left)return sum_update_right(p,test,a,b,na,nb);
 CountProof*c=&p->c;Symbol g=get_thm(na)->x;
 Theorem t=logic_from_truth(g,law(c->s,"int-add-comm",true,update(c,test,a),b));
 t=count_eq_chain(t,sum_update_right(p,test,b,a,nb,na));
 return count_eq_chain(t,under(g,ite_rewrite(proof_refl(test),proof_diagonal_congruence(c->su,exact(law(c->s,"int-add-comm",true,b,a))),exact(law(c->s,"int-add-comm",true,b,a)))));
}
static Theorem inactive_update(CountProof*c,Theorem missing,Symbol acc){
 Symbol a=get_thm(missing)->y,g=get_thm(missing)->x;
 Theorem t=under(g,ite_swap(a,unary(c->su,acc),acc));
 return count_eq_chain(t,select_yes(missing,acc,unary(c->su,acc)));
}
static Theorem right_concat_step(Symbol n,Theorem number,Theorem hypothesis){
 RightConcat*r=right_concat_active;ConcatProof*p=&r->p;CountProof*c=&p->c;
 Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),cat=term(p->cat,a,b),dis=right_disjoint(r,Y),
  g=both(get_thm(number)->x,dis),da=term(boolean.Pair,X,a),db=term(boolean.Pair,X,b),dc=term(boolean.Pair,X,cat),
  ca=term(c->count,n,da),cb=term(c->count,n,db),total=term(p->sum,ca,cb),value=term(c->at,X,n),
  ma=term(c->absent,a,value),mb=term(c->absent,b,value),test=unary(boolean.Not,both(ma,mb));
 number=logic_weaken(g,number);
 hypothesis=fol_align_conclusion(hypothesis,right_prefix(r,n,X,Y,dis));
 Theorem prior=count_apply(logic_weaken(g,hypothesis),logic_extract(g,dis));
 Theorem t=step_at(c,n,dc,number),row=row_view(c,n,X,cat);
 Theorem catrow=proof_equation(proof_template_instantiate(r->absent_concat,Y,value));
 row=chain(row,proof_diagonal_congruence(boolean.Not,catrow));
 t=count_eq_chain(t,under(g,ite_rewrite(row,proof_refl(unary(c->su,term(c->count,n,dc))),proof_refl(term(c->count,n,dc)))));
 t=count_eq_chain(t,fol_object_congruence(prior,update(c,ctx_lift(test),context.Bvar0)));
 Theorem la=step_at(c,n,da,number),lb=step_at(c,n,db,number);
 la=count_eq_chain(la,under(g,ite_rewrite(row_view(c,n,X,a),proof_refl(unary(c->su,ca)),proof_refl(ca))));
 lb=count_eq_chain(lb,under(g,ite_rewrite(row_view(c,n,X,b),proof_refl(unary(c->su,cb)),proof_refl(cb))));
 Theorem right=object_binary(p->sum,la,lb);
 Theorem na=count_number(c,p->closed,n,da,number),nb=count_number(c,p->closed,n,db,number);
 Theorem alternatives=fol_all_eliminate(logic_extract(g,dis),value);alternatives=fol_align_conclusion(alternatives,term(boolean.Or,ma,mb));
 Theorem results[2];
 for(unsigned side=0;side<2;++side){
  Symbol absent=side?mb:ma,other=side?ma:mb,h=both(g,absent);
  Theorem truth=count_true(logic_extract(h,absent));
  Symbol body=unary(boolean.Not,side?both(ctx_lift(ma),context.Bvar0):both(context.Bvar0,ctx_lift(mb)));
  Theorem condition=fol_object_congruence(truth,body);
  Symbol changed=unary(boolean.Not,side?both(ma,boolean.True):both(boolean.True,mb));
  condition=count_eq_chain(condition,under(h,boolean_equation(changed,unary(boolean.Not,other),1,&other)));
  Theorem l=count_eq_chain(logic_weaken(h,t),fol_object_congruence(condition,update(c,context.Bvar0,ctx_lift(total))));
  Theorem rr=logic_weaken(h,right),inactive=inactive_update(c,logic_extract(h,absent),side?cb:ca);
  Symbol change=side?term(p->sum,ctx_lift(update(c,unary(boolean.Not,ma),ca)),context.Bvar0):term(p->sum,context.Bvar0,ctx_lift(update(c,unary(boolean.Not,mb),cb)));
  rr=count_eq_chain(rr,fol_object_congruence(inactive,change));
  rr=count_eq_chain(rr,sum_update(p,unary(boolean.Not,other),ca,cb,logic_weaken(h,na),logic_weaken(h,nb),side!=0));
  results[side]=count_eq_chain(l,logic_eq_symmetry(rr));
 }
 return logic_curry(logic_or_cases(alternatives,results[0],results[1]));
}
static Theorem build_right_concat(void*data){
 DefinitionState*s=data;RightConcat r={.p={.c=count_setup_for(s,true,false,false)}};ConcatProof*p=&r.p;CountProof*c=&p->c;
 p->cat=require_list_concat(s);p->sum=require_integer_add(s);p->add=four_color_structure_require(s,SC_ADD);p->closed=count_closed(c);r.full=four_color_ordered_require(s,OT_INTERSECTION);
 Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),cat=term(p->cat,a,b),z=boolean.False,dis=right_disjoint(&r,Y),
  da=term(boolean.Pair,X,a),db=term(boolean.Pair,X,b),dc=term(boolean.Pair,X,cat);
 r.absent_concat=four_color_list_absent_concat(s,term(c->absent,term(p->cat,boolean.P0,boolean.P1),Y),both(term(c->absent,boolean.P0,Y),term(c->absent,boolean.P1,Y)),false);
 const char*deps[]={"natural-add-interval","int-natural","to-int-identity","int-add-zero-right","int-succ-natural","int-add-succ-right","int-add-comm","to-nat-closed"};
 for(size_t i=0;i<sizeof deps/sizeof*deps;++i)(void)law(s,deps[i],true,X,Y);
 (void)four_color_add_natural(s,X,Y);
 FolFold folds[9],extra[4];size_t nf=count_folds(c,folds);FolOperator ops[]={{p->cat,0,2},{p->sum,0,2},{p->add,0,2},{r.full,0,2}};fol_operators_begin(extra,4,ops);
 Theorem lc=proof_equation(proof_template_instantiate(c->zero,X,dc)),la=proof_equation(proof_template_instantiate(c->zero,X,da)),lb=proof_equation(proof_template_instantiate(c->zero,X,db));
 Theorem zero_sum=exact(logic_close(sum_zero(p,z,logic_from_truth(boolean.True,law(s,"nat-zero",false,X,Y)))));
 Theorem sum=chain(proof_congruence(p->sum,la,lb),zero_sum);
 Theorem base=proof_equation(logic_from_truth(dis,proof_equation(eq_introduce(chain(lc,proof_symm(sum))))));
 Symbol k=context.Bvar0,predicate=right_prefix(&r,k,ctx_lift(X),ctx_lift(Y),ctx_lift(dis));
 RightConcat*saved=right_concat_active;right_concat_active=&r;
 Theorem all=arithmetic_natural_induction(s,predicate,base,right_concat_step,c->norm);right_concat_active=saved;
 Theorem at=at_natural(all,unary(c->len,X),logic_from_truth(dis,list_truth(s,"list-length-natural",X,Y)));at=count_apply(at,logic_assume(dis));
 Symbol va=term(r.full,X,a),vb=term(r.full,X,b);
 Theorem out=count_eq_chain(under(dis,opened(r.full,X,cat)),at);
 out=count_eq_chain(out,under(dis,proof_congruence(p->sum,proof_symm(opened(r.full,X,a)),proof_symm(opened(r.full,X,b)))));
 Theorem na=count_number(c,p->closed,unary(c->len,X),da,logic_from_truth(dis,list_truth(s,"list-length-natural",X,Y))),nb=count_number(c,p->closed,unary(c->len,X),db,logic_from_truth(dis,list_truth(s,"list-length-natural",X,Y)));
 na=logic_rewrite(na,proof_diagonal_congruence(c->nat,proof_symm(opened(r.full,X,a))));nb=logic_rewrite(nb,proof_diagonal_congruence(c->nat,proof_symm(opened(r.full,X,b))));
 Theorem bridge=use(four_color_add_natural(s,va,vb),na);bridge=count_eq_chain(bridge,fol_object_congruence(normal(c,vb,nb),term(p->sum,ctx_lift(va),context.Bvar0)));
 out=count_eq_chain(out,logic_eq_symmetry(bridge));fol_operators_end(extra,4);fol_operators_end(folds,nf);return proof_equation(out);
}
Theorem four_color_intersection_disjoint_right(DefinitionState*s){
 RightConcat r={.p={.c={.absent=four_color_list_absent_require(s)},.cat=require_list_concat(s)}};
 Symbol whole=four_color_ordered_require(s,OT_INTERSECTION),add=four_color_structure_require(s,SC_ADD),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),
  formula=term(boolean.Impl,right_disjoint(&r,Y),eq_value(term(whole,X,term(r.p.cat,a,b)),term(add,term(whole,X,a),term(whole,X,b))));
 return lemma_require("lemma.fourcolor.intersection.disjoint-right.v1",(ThmBody){boolean.True,formula,X,Y},build_right_concat,s);
}
