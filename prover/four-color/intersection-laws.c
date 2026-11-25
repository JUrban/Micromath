#include <string.h>
#include "internal.h"
#include "structural-laws.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/four-color/bulk-tables.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/logic/ite-rewrite.h"

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem chain(Theorem a,Theorem b){
 ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t){
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem law(DefinitionState*s,const char*name,bool arithmetic,Symbol a,Symbol b){
 const DefinitionChallenge*c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 Symbol f=definition_require(s,&c->recipe);
 t=chain(proof_equation(t),opened(f,X,Y));return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem use(Theorem t,Theorem fact){
 ThmBody p=view(get_thm(t)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,t),fol_align_conclusion(fact,p.x));
}
typedef struct {
 DefinitionState*s;Symbol inter,row,count,countrow,full,absent,at,len,cons,su,succ,norm,nat;
 Theorem step,zero;
} Inter;
static Inter setup(DefinitionState*s,bool recurrence){
 Inter p={.s=s};p.inter=four_color_structure_require(s,SC_INTER);p.row=four_color_structure_require(s,SC_INTER_ROW);
 p.count=four_color_structure_require(s,SC_COUNT);p.countrow=four_color_structure_require(s,SC_COUNT_ROW);
 p.full=four_color_structure_require(s,SC_LIST_COUNT);p.absent=four_color_list_absent_require(s);
 p.at=four_color_structure_require(s,SC_AT);p.len=require_list_length(s);p.cons=require_list_cons(s);
 p.su=require_natural_successor(s);p.succ=require_successor(s);p.norm=require_to_nat(s);p.nat=require_natural(s);
 if(recurrence){
 Symbol nx=unary(p.norm,X),si=term(p.inter,nx,Y);
 p.step=four_color_structural_law(s,"6-step",term(p.inter,unary(p.su,X),Y),ite(term(p.row,nx,Y),unary(p.su,si),si));
 p.zero=four_color_structural_law(s,"6-zero",term(p.inter,boolean.False,Y),boolean.False);
 }
 return p;
}
static size_t folds(Inter*p,FolFold*f){
 FolOperator ops[]={{p->inter,0,2},{p->row,0,2},{p->count,0,2},{p->countrow,0,2},
  {p->full,0,2},{p->absent,0,2},{p->at,0,2},{p->len,0,1},{p->cons,0,2},
  {p->su,0,1},{p->succ,0,1},{p->norm,0,1},{p->nat,0,1}};
 fol_operators_begin(f,13,ops);return 13;
}
/* A singleton has one occurrence iff its element equals the query. This
 * exact row equation works even outside the left list's domain. */
static Theorem singleton_absent(Inter*p,Symbol a,Symbol b){
 Symbol z=boolean.False,single=term(p->cons,a,z),e=eq_value(a,b),one=unary(p->su,z);
 Theorem empty=four_color_structural_law(p->s,"list-count-empty",term(p->full,z,Y),z);
 Theorem counted=four_color_structural_law(p->s,"list-count-cons",
  term(p->full,term(p->cons,boolean.P0,boolean.P1),Y),
  ite(eq_value(boolean.P0,Y),unary(p->su,term(p->full,boolean.P1,Y)),term(p->full,boolean.P1,Y)));
 counted=proof_equation(proof_template_instantiate(counted,pair(a,z),b));
 empty=proof_equation(proof_template_instantiate(empty,X,b));
 counted=chain(counted,ite_rewrite(proof_refl(e),proof_diagonal_congruence(p->su,empty),empty));
 Theorem t=opened(p->absent,single,b);
 t=chain(t,proof_congruence(equality_axioms.Eq,counted,proof_refl(z)));
 t=chain(t,fol_ite_argument(equality_axioms.Eq,e,one,z,z,false));
 Theorem nonzero=four_color_structural_law(p->s,"eq-successor-zero",eq_value(unary(p->su,X),z),z);
 nonzero=proof_equation(proof_template_instantiate(nonzero,z,Y));
 t=chain(t,ite_rewrite(proof_refl(e),nonzero,proof_equation_symm(eq_reflexive(z))));
 t=chain(t,proof_symm(ite_swap(e,boolean.True,z)));
 return chain(t,proof_symm(logic_proposition(neg(e))));
}
static Theorem singleton_left(Inter*p,Symbol lhs){
 Symbol z=boolean.False,word=term(p->cons,X,z),data=pair(word,Y),one=unary(p->su,z);
 Theorem length=list_equation(p->s,"list-cons-length",X,z);
 length=chain(length,proof_diagonal_congruence(p->su,list_equation(p->s,"list-length-empty",X,Y)));
 Symbol whole=four_color_ordered_require(p->s,OT_INTERSECTION);
 Theorem t=opened(whole,word,Y);t=chain(t,proof_congruence(p->inter,length,proof_refl(data)));
 t=chain(t,proof_equation(proof_template_instantiate(p->step,z,data)));
 Theorem nz=four_color_structural_law(p->s,"nat-normal-zero",unary(p->norm,z),z);
 Theorem acc=chain(proof_congruence(p->inter,nz,proof_refl(data)),proof_equation(proof_template_instantiate(p->zero,X,data)));
 Theorem row=chain(proof_congruence(p->row,nz,proof_refl(data)),opened(p->row,z,data));
 Theorem head=four_color_structural_law(p->s,"at-head",term(p->at,term(p->cons,X,Y),z),X);
 head=proof_equation(proof_template_instantiate(head,X,z));
 Theorem missing=opened(p->absent,Y,term(p->at,word,z));
 missing=chain(missing,proof_congruence(equality_axioms.Eq,opened(p->full,Y,term(p->at,word,z)),proof_refl(z)));
 row=chain(row,proof_diagonal_congruence(boolean.Not,proof_symm(missing)));
 row=chain(row,proof_diagonal_congruence(boolean.Not,proof_congruence(p->absent,proof_refl(Y),head)));
 t=chain(t,ite_rewrite(row,proof_diagonal_congruence(p->su,acc),acc));
 t=chain(t,ite_swap(term(p->absent,Y,X),one,z));
 return chain(fol_equal(lhs,get_thm(t)->out),t);
}
static Theorem singleton_row(Inter*p,Symbol n,Symbol a,Symbol b){
 Symbol word=term(p->cons,b,boolean.False),value=term(p->at,a,n);
 Theorem t=opened(p->row,n,pair(a,word));
 Theorem missing=opened(p->absent,word,value);
 missing=chain(missing,proof_congruence(equality_axioms.Eq,opened(p->full,word,value),proof_refl(boolean.False)));
 t=chain(t,proof_diagonal_congruence(boolean.Not,proof_symm(missing)));
 t=chain(t,proof_diagonal_congruence(boolean.Not,singleton_absent(p,b,value)));
 t=chain(t,proof_equation_symm(proof_instantiate(boolean.involution,eq_value(b,value),Y)));
 t=chain(t,eq_symmetric_values(b,value));
 return chain(t,proof_symm(opened(p->countrow,n,pair(a,b))));
}
/* Equal row functions imply identical recursion bodies. No induction or
 * per-index replay is needed for the singleton-right scan. */
static Theorem singleton_right(Inter*p,Symbol lhs){
 Symbol whole=four_color_ordered_require(p->s,OT_INTERSECTION),z=boolean.False,
  word=term(p->cons,Y,z),length=unary(p->len,X),data=pair(X,word),rec=require_natural_recursion(p->s);
 Theorem t=opened(whole,X,word),scan=opened(p->inter,length,data),count=opened(p->count,length,pair(X,Y));
 ThmBody l=view(get_thm(scan)->f,rec),r=view(get_thm(count)->f,rec);
 Symbol b=context.Bvar0,index=unary(boolean.P0,b),acc=unary(boolean.P1,b),
  a=ctx_lift(X),y=ctx_lift(Y);
 Theorem rows=singleton_row(p,index,a,y);
 Theorem body=ite_rewrite(rows,proof_refl(unary(p->su,acc)),proof_refl(acc));
 body=chain(fol_equal(l.y,get_thm(body)->out),body);
 Theorem data_lift=chain(opened(context.Lift,pair(X,Y),pair(X,Y)),fol_compose(pair(X,Y),context.Tail));
 data_lift=chain(data_lift,fol_equal(get_thm(data_lift)->f,pair(a,y)));
 Theorem right_body=ite_rewrite(proof_congruence(p->countrow,proof_refl(index),data_lift),
   proof_refl(unary(p->su,acc)),proof_refl(acc));
 right_body=chain(fol_equal(r.y,get_thm(right_body)->out),right_body);
 body=chain(body,proof_symm(right_body));
 t=chain(t,scan);t=chain(t,proof_congruence(rec,fol_equal(l.x,r.x),body));
 t=chain(t,proof_symm(count));
 /* fullCount predates learning listLength's unary convention and can retain
  * its explicit listLength(X,X) application. Use that definition equation. */
 ThmBody full=view(p->full,p->count);
 Theorem length_alias=full.x==length?proof_refl(length):proof_equation(theory_node(full.x).definition);
 Theorem finish=proof_congruence(p->count,length_alias,proof_refl(full.y));
 t=chain(t,proof_symm(finish));
 return chain(fol_equal(lhs,get_thm(t)->out),t);
}
static Theorem normal(Inter*p,Symbol n,Theorem number){return use(law(p->s,"to-nat-identity",true,n,Y),number);}
static Theorem successor(Inter*p,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x;
 Theorem t=under(g,opened(p->su,n,n));
 return logic_eq_transitive(t,fol_object_congruence(normal(p,n,number),unary(p->succ,context.Bvar0)));
}
static Theorem step_at(Inter*p,Symbol n,Symbol data,Theorem number){
 Symbol g=get_thm(number)->x,b=context.Bvar0,free=ctx_lift(data);
 Theorem index=fol_object_congruence(successor(p,n,number),term(p->inter,b,free));
 Theorem t=logic_eq_transitive(logic_eq_symmetry(index),under(g,proof_equation(proof_template_instantiate(p->step,n,data))));
 Symbol acc=term(p->inter,b,free),row=term(p->row,b,free);
 return logic_eq_transitive(t,fol_object_congruence(normal(p,n,number),ite(row,unary(p->su,acc),acc)));
}
static Theorem select_yes(Theorem yes,Symbol a,Symbol b){
 Symbol c=get_thm(yes)->y;
 Theorem selected=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 Theorem rule=proof_equation(eq_conditional_intro(c,ite(c,a,b),a,selected));
 return use(rule,logic_rewrite(yes,logic_proposition(c)));
}
/* Below the left list's length its observed element is present in that same
 * list. Bounded induction counts every such row, including duplicates. */
static Theorem same_list(Inter*p,Symbol lhs,Theorem occurrence){
 DefinitionState*s=p->s;Symbol z=boolean.False,size=unary(p->len,X),data=pair(X,X),k=context.Bvar0,
  lt=four_color_structure_require(s,SC_LT);
 Theorem size_number=list_truth(s,"list-length-natural",X,Y);
 Theorem size_normal=exact(logic_close(normal(p,size,logic_from_truth(boolean.True,size_number))));
 Symbol predicate=eq_value(term(p->inter,k,ctx_lift(data)),k);
 Theorem rule=list_truth(s,"list-index-induction",X,predicate);
 ThmBody imp=view(get_thm(rule)->f,boolean.Impl),prem=view(imp.x,boolean.And);
 Theorem zero=proof_equation(proof_template_instantiate(p->zero,X,data));
 Theorem base=logic_from_truth(boolean.True,proof_equation(eq_introduce(zero)));
 base=logic_rewrite_reverse(base,chain(ite_round_definition(ctx_let(z,predicate)),fol_evaluate(z,predicate)));
 base=fol_align_conclusion(base,prem.x);
 Symbol all=prem.y,n=fol_witness(all,false);
 ThmBody st=view(get_thm(fol_evaluate(n,fol_body(all,false)))->f,boolean.Impl),ih=view(st.y,boolean.Impl);
 Symbol g=both(both(boolean.True,st.x),ih.x);
 Theorem bound=logic_extract(g,st.x),hyp=logic_extract(g,ih.x);
 Theorem number=use(law(s,"nat-member",false,size,n),bool_implications_conjoin(logic_from_truth(g,size_number),bound));
 number=fol_align_conclusion(number,unary(p->nat,n));
 Symbol absent=term(p->absent,X,term(p->at,X,n));
 Theorem comparison=chain(opened(lt,n,size),proof_congruence(sets.In,proof_refl(n),size_normal));
 Theorem yes=logic_rewrite_reverse(bound,comparison);
 Theorem at=proof_equation(proof_template_instantiate(occurrence,X,n));
 Theorem missing_zero=logic_eq_transitive(under(g,at),select_yes(yes,z,absent));
 // Convert absence=0 into the exact row value True.
 Theorem row=opened(p->row,n,data),absent_def=opened(p->absent,X,term(p->at,X,n));
 absent_def=chain(absent_def,proof_congruence(equality_axioms.Eq,opened(p->full,X,term(p->at,X,n)),proof_refl(z)));
 row=chain(row,proof_diagonal_congruence(boolean.Not,proof_symm(absent_def)));
 Theorem row_true=logic_eq_transitive(under(g,row),fol_object_congruence(missing_zero,neg(context.Bvar0)));
 row_true=logic_eq_transitive(row_true,under(g,bool_evaluate(neg(z))));
 Symbol acc=term(p->inter,n,data);
 Theorem t=step_at(p,n,data,number);
 t=logic_eq_transitive(t,fol_object_congruence(row_true,ite(context.Bvar0,ctx_lift(unary(p->su,acc)),ctx_lift(acc))));
 t=logic_eq_transitive(t,under(g,ite_true(unary(p->su,acc),acc)));
 hyp=fol_align_conclusion(hyp,eq_value(acc,n));
 t=logic_eq_transitive(t,fol_object_congruence(hyp,unary(p->su,context.Bvar0)));
 t=logic_eq_transitive(t,successor(p,n,number));
 t=fol_align_conclusion(t,ih.y);
 Theorem steps=fol_all_intro(all,logic_curry(logic_curry(t)));
 Theorem result=use(rule,bool_implications_conjoin(base,steps));
 result=logic_rewrite(result,chain(ite_round_definition(ctx_let(size,predicate)),fol_evaluate(size,predicate)));
 result=fol_align_conclusion(result,eq_value(term(p->inter,size,data),size));
 Theorem out=chain(opened(four_color_ordered_require(s,OT_INTERSECTION),X,X),exact(logic_close(result)));
 return chain(fol_equal(lhs,get_thm(out)->out),out);
}
bool four_color_intersection_law_available(const char*name){
 return !strcmp(name,"intersection-same")||!strcmp(name,"intersection-singleton-left")||!strcmp(name,"intersection-singleton-right");
}
Theorem four_color_intersection_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();Inter p=setup(s,strcmp(name,"intersection-singleton-right")!=0);Theorem occurrence=0;
 if(!strcmp(name,"intersection-same")){
  (void)list_truth(s,"list-index-induction",X,Y);
  (void)law(s,"nat-member",false,X,Y);(void)law(s,"to-nat-identity",true,X,Y);
  Symbol missing=term(p.absent,X,term(p.at,X,Y)),lt=four_color_structure_require(s,SC_LT);
  occurrence=four_color_structural_law(s,"list-present-at",missing,ite(term(lt,Y,unary(p.len,X)),boolean.False,missing));
 }
 FolFold f[13];size_t nf=folds(&p,f);
 Theorem t=!strcmp(name,"intersection-same")?same_list(&p,lhs,occurrence):!strcmp(name,"intersection-singleton-left")?singleton_left(&p,lhs):singleton_right(&p,lhs);
 t=chain(t,fol_equal(get_thm(t)->f,rhs));fol_operators_end(f,nf);
 return theory_scratch_return(mark,t);
}

/* Reindexing the right list changes only the membership test. Its counts are
 * already preserved by the checked permutation interface, so a second
 * independent intersection assumption is unnecessary. The one prefix
 * induction is shared by every graph and query; concrete scans are unchanged. */
typedef struct {Inter p;Symbol check;Theorem counts;} Reindex;
static Reindex *reindex_active;
static Symbol first(Symbol x){return unary(boolean.P0,x);}
static Symbol second(Symbol x){return unary(boolean.P1,x);}
static Symbol reindex_guard(Reindex*r){return ite_round(unary(r->check,X));}
static Symbol reindex_formula(Reindex*r,Symbol n,Symbol data,Symbol left){
 Inter*p=&r->p;Symbol a=first(data),b=first(second(data));
 return term(boolean.Impl,ite_round(unary(r->check,data)),
  eq_value(term(p->inter,n,pair(left,a)),term(p->inter,n,pair(left,b))));
}
static Theorem row_count(Inter*p,Symbol n,Symbol left,Symbol right){
 Symbol value=term(p->at,left,n);
 Theorem t=opened(p->row,n,pair(left,right)),full=opened(p->full,right,value);
 Theorem missing=proof_diagonal_congruence(boolean.Not,
   proof_congruence(equality_axioms.Eq,proof_symm(full),proof_refl(boolean.False)));
 return chain(t,missing);
}
static Theorem reindex_step(Symbol n,Theorem number,Theorem hypothesis){
 Reindex*r=reindex_active;Inter*p=&r->p;
 Symbol c=reindex_guard(r),g=get_thm(number)->x,h=both(g,c),a=first(X),b=first(second(X)),
  left=pair(Y,a),right=pair(Y,b),value=term(p->at,Y,n),
  ca=term(p->full,a,value),cb=term(p->full,b,value),
  acc=term(p->inter,n,left),row=term(p->row,n,right);
 Theorem instance=proof_equation(proof_template_instantiate(r->counts,X,value));
 Theorem count=eq_conditional_intro(unary(r->check,X),cb,ca,
     chain(fol_equal(ite(unary(r->check,X),cb,ca),get_thm(instance)->f),proof_symm(instance)));
 count=logic_eq_symmetry(use(proof_equation(count),logic_extract(h,c)));
 Theorem rows=fol_object_congruence(count,neg(eq_value(context.Bvar0,boolean.False)));
 rows=logic_rewrite(rows,proof_congruence(equality_axioms.Eq,
       proof_symm(row_count(p,n,Y,a)),proof_symm(row_count(p,n,Y,b))));
 Theorem hyp=logic_apply(logic_weaken(h,hypothesis),logic_extract(h,c));
 hyp=fol_align_conclusion(hyp,eq_value(acc,term(p->inter,n,right)));
 Theorem t=step_at(p,n,left,logic_weaken(h,number));
 t=logic_eq_transitive(t,fol_object_congruence(rows,
       ite(context.Bvar0,ctx_lift(unary(p->su,acc)),ctx_lift(acc))));
 t=logic_eq_transitive(t,fol_object_congruence(hyp,
       ite(ctx_lift(row),unary(p->su,context.Bvar0),context.Bvar0)));
 t=logic_eq_transitive(t,logic_eq_symmetry(step_at(p,n,right,logic_weaken(h,number))));
 return logic_curry(t);
}
const char *four_color_reindex_law_premise(const char*name){
 return !strcmp(name,"sorted-view-inter-right")?"sorted-view-count":NULL;
}
Theorem four_color_reindex_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs,Theorem counts){
 ScratchMark mark=theory_scratch_mark();
 theory_require(four_color_reindex_law_premise(name)!=NULL,"reindex specialization kind");
 Reindex r={.p=setup(s,true),.check=four_color_sorted_view_require(s,SV_CHECK),.counts=counts};Inter*p=&r.p;
 (void)law(s,"nat-weak-induction",false,X,Y);(void)law(s,"to-nat-identity",true,X,Y);
 (void)list_truth(s,"list-length-natural",Y,Y);
 FolFold scopes[13];size_t nf=folds(p,scopes);FolFold check;fol_fold_begin(&check,r.check);
 Symbol a=first(X),b=first(second(X)),c=reindex_guard(&r),
  left=pair(Y,a),right=pair(Y,b);
 Theorem za=proof_equation(proof_template_instantiate(p->zero,X,left)),
         zb=proof_equation(proof_template_instantiate(p->zero,X,right));
 Theorem base=proof_equation(under(c,chain(za,proof_symm(zb))));
 Symbol v=context.Bvar0,predicate=reindex_formula(&r,v,ctx_lift(X),ctx_lift(Y));
 Reindex*saved=reindex_active;reindex_active=&r;
 Theorem all=arithmetic_natural_induction_rounded(s,predicate,base,reindex_step,p->norm);reindex_active=saved;
 Symbol size=unary(p->len,Y);
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,all),size);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",Y,Y));
 at=fol_apply_bounded(at,number,NULL);
 at=fol_align_conclusion(at,reindex_formula(&r,size,X,Y));
 Theorem result=proof_equation(logic_close(at));
 ThmBody implication=view(get_thm(result)->f,boolean.Impl);
 result=proof_as_application(result,boolean.Impl,implication.x,implication.y);
 Symbol whole=four_color_ordered_require(s,OT_INTERSECTION);
 result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,
    proof_symm(opened(whole,Y,a)),proof_symm(opened(whole,Y,b))));
 result=proof_symm(eq_conditional_select(logic_eq_symmetry(result)));
 result=chain(result,ite_round_condition(unary(r.check,X),term(whole,Y,b),term(whole,Y,a)));
 result=chain(fol_equal(lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_fold_end(&check);fol_operators_end(scopes,nf);
 return theory_scratch_return(mark,result);
}
