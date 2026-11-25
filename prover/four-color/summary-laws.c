#include <string.h>
#include "structural-laws.h"
#include "internal.h"
#include "order-internal.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/lemma-store.h"

const char *four_color_summary_law_premise(const char *name) {
 const char *suffix=NULL;
 if(!strncmp(name,"sorted-summary-",15))suffix=name+15;
 else if(!strncmp(name,"ordered-1-",10)||!strncmp(name,"ordered-2-",10))suffix=name+10;
 if(!suffix)return NULL;
 if(!strcmp(suffix,"empty"))return "summary-fold-empty";
 if(!strcmp(suffix,"singleton"))return "summary-fold-singleton";
 if(!strcmp(suffix,"concat"))return "summary-fold-concat";
 return NULL;
}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol let(Symbol a,Symbol b){return term(context.Let,a,b);}
static Theorem choose(Symbol guard,Theorem yes,Theorem no){
 return proof_congruence(conditional.Ite,proof_refl(guard),proof_congruence(boolean.Pair,yes,no));
}
Theorem four_color_summary_associative(DefinitionState*s,Symbol lhs,Symbol rhs){
 (void)s;ScratchMark mark=theory_scratch_mark();
 Symbol a=p0(X),b=p0(p1(X)),c=p1(p1(X));
 Symbol ab=let(pair(p1(p1(a)),p0(p1(b))),Y),bc=let(pair(p1(p1(b)),p0(p1(c))),Y);
 Symbol atoms[]={p0(a),p0(b),p0(c),ab,bc};
 Symbol left=both(both(atoms[0],both(atoms[1],ab)),both(atoms[2],bc)),
  right=both(atoms[0],both(both(atoms[1],both(atoms[2],bc)),ab)),
  ends=pair(p0(p1(a)),p1(p1(c)));
 Symbol suffix=both(atoms[2],bc);
 Theorem flags=proof_equation(proof_instantiate3(boolean.associative,atoms[0],both(atoms[1],ab),suffix));
 Theorem middle=proof_equation(proof_instantiate3(boolean.associative,atoms[1],ab,suffix));
 Theorem exchange=proof_equation(proof_instantiate(boolean.commutative,ab,suffix));
 middle=proof_trans(middle,proof_congruence(boolean.And,proof_refl(atoms[1]),exchange));
 middle=proof_trans(middle,proof_equation_symm(proof_instantiate3(boolean.associative,atoms[1],suffix,ab)));
 flags=proof_trans(flags,proof_congruence(boolean.And,proof_refl(atoms[0]),middle));
 Theorem out=fol_equal(lhs,pair(left,ends));
 out=proof_trans(out,proof_congruence(boolean.Pair,flags,proof_refl(ends)));
 out=proof_trans(out,fol_equal(pair(right,ends),rhs));
 return theory_scratch_return(mark,out);
}
/* Interpret just the one boundary comparison. Generic recursion remains folded;
 * concrete lists and their elements are never visited by this compiler. */
static Theorem join_instance(DefinitionState*s,unsigned kind,Symbol a,Symbol b,Symbol lessbody){
 Symbol generic=four_color_summary_require(s,GS_JOIN),concrete=four_color_ordered_summary_require(s,kind,OS_JOIN);
 Theorem out=opened(generic,pair(a,b),lessbody);
 ThmBody expression=view(get_thm(out)->f,boolean.Pair),flags=view(expression.x,boolean.And),rest=view(flags.y,boolean.And);
 ThmBody test=view(rest.y,context.Let);
 Symbol less=kind==OK_NAT?four_color_structure_require(s,SC_LT):four_color_ordered_require(s,kind==OK_EDGE?OT_EDGE_LESS:OT_NAME_LESS);
 FolOperator op={less,0,2};FolFold scope;fol_operators_begin(&scope,1,&op);
 Theorem evaluate=fol_value(test.x,test.y);
 Theorem flag=proof_congruence(boolean.And,proof_refl(flags.x),proof_congruence(boolean.And,proof_refl(rest.x),evaluate));
 out=proof_trans(out,proof_congruence(boolean.Pair,flag,proof_refl(expression.y)));
 Theorem target=opened(concrete,a,b);
 out=proof_trans(out,fol_equal(get_thm(out)->f,get_thm(target)->f));
 out=proof_trans(out,proof_symm(target));fol_operators_end(&scope,1);
 return out;
}
Theorem four_color_summary_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs,Theorem law){
 ScratchMark mark=theory_scratch_mark();const char *parent=four_color_summary_law_premise(name);
 theory_require(parent!=NULL,"summary specialization kind");
 unsigned kind=!strncmp(name,"sorted-",7)?OK_NAT:name[8]=='1'?OK_EDGE:OK_NAME;
 ThmBody call=*get_thm(theory_node(lhs).definition);
 Theorem out=opened(call.f,call.x,call.y);
 ThmBody fold=view(get_thm(out)->f,four_color_summary_require(s,GS_FOLD));
 ThmBody model=view(fold.y,boolean.Pair);
 bool empty=!strcmp(parent,"summary-fold-empty"),single=!strcmp(parent,"summary-fold-singleton");
 Symbol arg=boolean.False;ThmBody node={0};
 if(!empty){node=view(call.x,single?require_list_cons(s):require_list_concat(s));arg=single?node.x:pair(node.x,node.y);}
 Theorem instance=proof_equation(proof_template_instantiate(law,arg,fold.y));
 out=proof_trans(out,fol_equal(get_thm(out)->f,get_thm(instance)->out));out=proof_trans(out,instance);
 if(single){
  Symbol leaf=kind==OK_NAT?four_color_numeric_range_require(s,NR_LEAF):0;
  FolFold scope;FolOperator op={leaf,0,1};if(leaf)fol_operators_begin(&scope,1,&op);
  Theorem value=fol_value(node.x,model.x);
  out=proof_trans(out,fol_equal(get_thm(out)->f,get_thm(value)->out));out=proof_trans(out,value);
  if(leaf)fol_operators_end(&scope,1);
 }else if(!empty){
  Theorem a=proof_symm(opened(call.f,node.x,node.x)),b=proof_symm(opened(call.f,node.y,node.y));
  Symbol av=get_thm(a)->f,bv=get_thm(b)->f,generic=four_color_summary_require(s,GS_JOIN);
  Theorem joined=proof_congruence(generic,proof_congruence(boolean.Pair,a,b),proof_refl(model.y));
  joined=proof_trans(joined,join_instance(s,kind,av,bv,model.y));
  Symbol length=require_list_length(s),ga=term(equality_axioms.Eq,unary(length,node.x),boolean.False),gb=term(equality_axioms.Eq,unary(length,node.y),boolean.False);
  Theorem branches=choose(ga,b,choose(gb,a,joined));
  FolFold scope;fol_fold_begin(&scope,fold.f);
  out=proof_trans(out,fol_equal(get_thm(out)->f,get_thm(branches)->out));out=proof_trans(out,branches);
  fol_fold_end(&scope);
 }
 out=proof_trans(out,fol_equal(get_thm(out)->f,rhs));out=proof_equation(out);
 ThmBody result=*get_thm(out);theory_require(result.out==lhs&&result.f==rhs&&result.x==X&&result.y==Y,"summary specialization exact endpoints");
 return theory_scratch_return(mark,out);
}

/* The seeded recurrence engine is shared by the adjacent and numeric-range
 * algebras. Its mode is scoped around synchronous construction and never used
 * as evidence: each algebra supplies its own checked associativity theorem. */
static bool sf_numeric;
static Symbol sf_fold_symbol(DefinitionState*s){return sf_numeric?four_color_numeric_range_require(s,NR_RANGE):four_color_summary_require(s,GS_FOLD);}
static Symbol sf_join_symbol(DefinitionState*s){return sf_numeric?four_color_numeric_range_require(s,NR_JOIN):four_color_summary_require(s,GS_JOIN);}
static Symbol sf_fold_apply(Symbol f,Symbol word,Symbol model){return sf_numeric?unary(f,word):term(f,word,model);}
static Theorem sf_open_fold(Symbol f,Symbol word,Symbol model){return opened(f,word,sf_numeric?word:model);}
static Symbol sf_combine(Symbol j,Symbol a,Symbol b,Symbol model){return sf_numeric?term(j,a,b):term(j,pair(a,b),model);}
static Theorem sf_combine_congruence(Symbol j,Theorem a,Theorem b,Symbol model){
 return sf_numeric?proof_congruence(j,a,b):proof_congruence(j,proof_congruence(boolean.Pair,a,b),proof_refl(model));
}
static Symbol sf_leaf(DefinitionState*s,Symbol value,Symbol model){return sf_numeric?unary(four_color_numeric_range_require(s,NR_LEAF),value):let(value,model);}
/* The seeded fold's concatenation prefix is independent of the right word.
 * Only indices below length(left) are observed. Keep recursion and the model
 * folded: neither a concrete list scan nor a comparator property is needed. */
static Theorem sf_chain(Theorem a,Theorem b){
 ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem sf_exact(Theorem t){
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem sf_under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem sf_use(Theorem rule,Theorem fact){
 ThmBody r=view(get_thm(rule)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,r.x));
}
static Theorem sf_eq_chain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,sf_under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem sf_law(DefinitionState*s,const char*name,bool arith,Symbol a,Symbol b){
 const DefinitionChallenge*c=arith?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arith?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 Symbol f=definition_require(s,&c->recipe);
 t=sf_chain(proof_equation(t),opened(f,X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem sf_normal(DefinitionState*s,Symbol n,Theorem number){return sf_use(sf_law(s,"to-nat-identity",true,n,Y),number);}
static Theorem sf_successor(DefinitionState*s,Symbol n,Theorem number){
 Theorem out=sf_under(get_thm(number)->x,opened(require_natural_successor(s),n,n));
 return sf_eq_chain(out,fol_object_congruence(sf_normal(s,n,number),unary(require_successor(s),context.Bvar0)));
}
static Theorem sf_selected(Theorem yes,Symbol a,Symbol b){
 Symbol c=get_thm(yes)->y;
 Theorem t=sf_chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 return sf_use(proof_equation(eq_conditional_intro(c,ite(c,a,b),a,t)),logic_rewrite(yes,logic_proposition(c)));
}
static Theorem sf_left_access(DefinitionState*s,Symbol n,Theorem number,Theorem bound){
 Symbol g=get_thm(number)->x,a=boolean.P0,b=boolean.P1,len=require_list_length(s),size=unary(len,a),
  at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),sub=four_color_structure_require(s,SC_SUB),
  norm=require_to_nat(s),word=term(require_list_concat(s),a,b),ny=unary(norm,Y),nn=unary(norm,n);
 Theorem access=four_color_structural_law(s,"at-concat",term(at,word,Y),
  ite(term(lt,ny,size),term(at,a,ny),term(at,b,term(sub,ny,size))));
 access=proof_equation(proof_template_instantiate(access,X,n));
 Theorem sizefixed=sf_exact(logic_close(sf_normal(s,size,logic_from_truth(boolean.True,list_truth(s,"list-length-natural",a,Y)))));
 Theorem condition=sf_chain(opened(lt,nn,size),proof_congruence(sets.In,proof_refl(nn),sizefixed));
 Theorem ce=sf_eq_chain(sf_under(g,condition),fol_object_congruence(sf_normal(s,n,number),set_in(context.Bvar0,ctx_lift(size))));
 Theorem yes=logic_eq_rewrite(bound,logic_eq_symmetry(ce));
 Theorem out=sf_eq_chain(sf_under(g,access),sf_selected(yes,term(at,a,nn),term(at,b,term(sub,nn,size))));
 return sf_eq_chain(out,fol_object_congruence(sf_normal(s,n,number),term(at,ctx_lift(a),context.Bvar0)));
}
static ThmBody sf_run(DefinitionState*s,Symbol word){
 Theorem t=sf_open_fold(sf_fold_symbol(s),word,Y);
 ThmBody choice=view(get_thm(t)->f,conditional.Ite),branches=view(choice.y,boolean.Pair);
 return view(branches.y,require_natural_recursion(s));
}
typedef struct {Theorem natural,value,step;} SeededCount;
/* Positive list length: its fold count is a natural predecessor, and its
 * successor is the length. Shared by the prefix, suffix and final assembly. */
static SeededCount sf_count(DefinitionState*s,Symbol size,Theorem number,Theorem positive){
 Symbol g=get_thm(number)->x,norm=require_to_nat(s),nat=require_natural(s),su=require_natural_successor(s),
  sub=four_color_structure_require(s,SC_SUB),pred=unary(sets.Bigunion,size),z=boolean.False,one=unary(su,z);
 Theorem predecessor=sf_use(sf_law(s,"nat-predecessor",false,size,Y),bool_implications_conjoin(number,positive));
 Theorem np=logic_and_left(predecessor),psize=logic_and_right(predecessor),normalized=sf_normal(s,pred,np);
 Theorem snsize=sf_eq_chain(sf_successor(s,pred,np),psize);
 Theorem normalzero=four_color_structural_law(s,"nat-normal-zero",unary(norm,z),z);
 Theorem subtract=four_color_structural_law(s,"subtract-successors",term(sub,unary(su,X),unary(su,Y)),term(sub,unary(norm,X),unary(norm,Y)));
 Theorem subzero=four_color_structural_law(s,"subtract-zero",term(sub,X,z),unary(norm,X));
 Theorem value=fol_object_congruence(logic_eq_symmetry(snsize),term(sub,context.Bvar0,ctx_lift(one)));
 Theorem reduction=proof_equation(proof_template_instantiate(subtract,pred,z));
 reduction=sf_chain(reduction,proof_congruence(sub,proof_refl(unary(norm,pred)),normalzero));
 value=sf_eq_chain(value,sf_under(g,reduction));
 value=sf_eq_chain(value,fol_object_congruence(normalized,term(sub,context.Bvar0,ctx_lift(z))));
 value=sf_eq_chain(value,sf_under(g,proof_equation(proof_template_instantiate(subzero,pred,Y))));
 value=sf_eq_chain(value,normalized);
 Theorem nc=logic_eq_rewrite(np,logic_eq_symmetry(fol_object_congruence(value,unary(nat,context.Bvar0))));
 Theorem step=sf_eq_chain(fol_object_congruence(value,unary(su,context.Bvar0)),snsize);
 return (SeededCount){nc,value,step};
}
typedef struct {DefinitionState*s;Symbol lhs,rhs;} SummaryRequest;
static Theorem sf_prefix_build(void*data){
 SummaryRequest*r=data;DefinitionState*s=r->s;Symbol lhs=r->lhs,rhs=r->rhs;
 ScratchMark mark=theory_scratch_mark();
 Symbol a=boolean.P0,b=boolean.P1,z=boolean.False,cat=require_list_concat(s),len=require_list_length(s),
  size=unary(len,a),norm=require_to_nat(s),nat=require_natural(s),su=require_natural_successor(s),succ=require_successor(s),
  rec=require_natural_recursion(s),sub=four_color_structure_require(s,SC_SUB),at=four_color_structure_require(s,SC_AT),
  lt=four_color_structure_require(s,SC_LT),join=sf_join_symbol(s),big=sets.Bigunion,
  pred=unary(big,size),g=unary(boolean.Not,eq_value(size,z));
 const char*names[]={"nat-predecessor","nat-member","nat-successor","ordinal-successor-comparison","nat-zero"};
 for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)sf_law(s,names[i],false,X,Y);
 (void)sf_law(s,"to-nat-identity",true,X,Y);(void)sf_law(s,"nat-recursion-congruence",true,X,Y);
 Theorem zero_inside=four_color_zero_successor_member(s,pred);
 Theorem nsize=logic_from_truth(g,list_truth(s,"list-length-natural",a,Y));
 FolOperator ops[]={{cat,0,2},{len,0,1},{norm,0,1},{nat,0,1},{su,0,1},{succ,0,1},
  {rec,2,2},{sub,0,2},{at,0,2},{lt,0,2},{join,sf_numeric?0:2,2},{big,0,1}};
 FolFold folds[12];fol_operators_begin(folds,12,ops);
 ThmBody ra=sf_run(s,a),rc=sf_run(s,term(cat,a,b)),args=view(ra.x,boolean.Pair),cargs=view(rc.x,boolean.Pair);
 Symbol count=args.y,seed=args.x,cseed=cargs.x;
 SeededCount cp=sf_count(s,size,nsize,logic_assume(g));
 Theorem count_eq=cp.value,nc=cp.natural,fixed=sf_normal(s,count,nc);
 Theorem np=logic_eq_rewrite(nc,fol_object_congruence(count_eq,unary(nat,context.Bvar0)));
 Theorem snsize=sf_eq_chain(fol_object_congruence(logic_eq_symmetry(count_eq),unary(su,context.Bvar0)),cp.step);
 Theorem psize=sf_eq_chain(logic_eq_symmetry(sf_successor(s,pred,np)),snsize);
 // The two seeds access index zero in the same nonempty left word.
 Theorem zb=logic_from_truth(g,proof_symm(zero_inside));
 zb=logic_eq_rewrite(zb,fol_object_congruence(snsize,set_in(ctx_lift(z),context.Bvar0)));
 Theorem zn=logic_from_truth(g,sf_law(s,"nat-zero",false,X,Y));
 Theorem seeds=fol_object_congruence(sf_left_access(s,z,zn,zb),sf_leaf(s,context.Bvar0,ctx_comp(p0(Y),ctx_keep(context.Tail))));
 seeds=fol_align_conclusion(seeds,eq_value(cseed,seed));
 Theorem rule=sf_law(s,"nat-recursion-congruence",true,pair(cseed,count),pair(rc.y,ra.y));
 ThmBody implication=view(get_thm(rule)->f,boolean.Impl);
 Symbol all=implication.x,w=fol_witness(all,false),k=p0(w),v=p1(w);
 ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,row.x);
 Theorem bound=logic_extract(h,row.x);
 bound=logic_eq_rewrite(bound,fol_object_congruence(logic_weaken(h,fixed),set_in(ctx_lift(k),context.Bvar0)));
 bound=logic_eq_rewrite(bound,fol_object_congruence(logic_weaken(h,count_eq),set_in(ctx_lift(k),context.Bvar0)));
 Theorem nk=sf_use(sf_law(s,"nat-member",false,pred,k),bool_implications_conjoin(logic_weaken(h,np),bound));
 nk=fol_align_conclusion(nk,unary(nat,k));
 Theorem ok=logic_and_left(logic_rewrite(nk,opened(nat,k,k)));
 Theorem op=logic_and_left(logic_rewrite(logic_weaken(h,np),opened(nat,pred,pred)));
 Theorem compare=sf_use(sf_law(s,"ordinal-successor-comparison",false,k,pred),bool_implications_conjoin(ok,op));
 bound=logic_eq_rewrite(bound,logic_eq_symmetry(compare));
 Symbol index=unary(su,k);
 Theorem sk=sf_successor(s,k,nk);
 bound=logic_eq_rewrite(bound,fol_object_congruence(logic_eq_symmetry(sk),set_in(context.Bvar0,ctx_lift(unary(succ,pred)))));
 bound=logic_eq_rewrite(bound,fol_object_congruence(logic_weaken(h,psize),set_in(ctx_lift(index),context.Bvar0)));
 Theorem ni=sf_use(sf_law(s,"nat-successor",false,k,Y),nk);
 ni=logic_eq_rewrite(ni,fol_object_congruence(logic_eq_symmetry(sk),unary(nat,context.Bvar0)));
 Theorem leaves=fol_object_congruence(sf_left_access(s,index,ni,bound),sf_leaf(s,context.Bvar0,ctx_comp(p0(Y),ctx_keep(context.Tail))));
 Symbol updated=sf_combine(join,ctx_lift(v),context.Bvar0,ctx_comp(p1(Y),ctx_keep(context.Tail)));
 Theorem rows=fol_object_congruence(leaves,updated);
 Theorem va=fol_value(pair(k,v),rc.y),vb=fol_value(pair(k,v),ra.y);
 rows=fol_align_conclusion(rows,eq_value(get_thm(va)->f,get_thm(vb)->f));
 rows=logic_rewrite(rows,proof_congruence(equality_axioms.Eq,proof_symm(va),proof_symm(vb)));
 rows=fol_align_conclusion(rows,row.y);
 rows=fol_all_intro(all,logic_curry(rows));
 Theorem out=sf_use(rule,rows);
 Symbol body=term(rec,pair(ctx_lift(cseed),context.Bvar0),ctx_comp(rc.y,ctx_keep(context.Tail)));
 Theorem lfixed=fol_object_congruence(fixed,body);
 body=term(rec,pair(ctx_lift(cseed),context.Bvar0),ctx_comp(ra.y,ctx_keep(context.Tail)));
 Theorem rfixed=fol_object_congruence(fixed,body);
 out=sf_eq_chain(logic_eq_symmetry(lfixed),out);out=sf_eq_chain(out,rfixed);
 body=term(rec,pair(context.Bvar0,ctx_lift(count)),ctx_comp(ra.y,ctx_keep(context.Tail)));
 out=sf_eq_chain(out,fol_object_congruence(seeds,body));
 ThmBody branches=view(view(rhs,conditional.Ite).y,boolean.Pair);
 out=fol_align_conclusion(out,eq_value(lhs,branches.x));
 Theorem result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(out))));
 fol_operators_end(folds,12);
 result=sf_chain(result,fol_equal(get_thm(result)->f,rhs));
 return theory_scratch_return(mark,result);
}

Theorem four_color_summary_prefix(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();
 ThmBody a=sf_run(s,boolean.P0),c=sf_run(s,term(require_list_concat(s),boolean.P0,boolean.P1)),
  av=view(a.x,boolean.Pair),cv=view(c.x,boolean.Pair);
 Symbol l=term(c.f,pair(cv.x,av.y),c.y),g=unary(boolean.Not,eq_value(unary(require_list_length(s),boolean.P0),boolean.False));
 SummaryRequest r={s,l,ite(g,a.out,l)};
 Theorem t=lemma_require(sf_numeric?"lemma.fourcolor.range.prefix.v1":"lemma.fourcolor.summary.prefix.v1",(ThmBody){r.lhs,r.rhs,X,Y},sf_prefix_build,&r);
 t=sf_chain(fol_equal(lhs,r.lhs),t);t=sf_chain(t,fol_equal(r.rhs,rhs));
 return theory_scratch_return(mark,t);
}

/* Suffix induction is algebraic: one recurrence step and one associative join.
 * It is independent of concrete list lengths and of the leaf/comparator model. */
typedef struct {
 DefinitionState*s;Symbol cat,len,rec,su,succ,sum,add,nat,norm,join,at,guard,count,seed,body,cseed,cbody,bseed,bbody,left;
 SeededCount count_laws;Theorem prefix,at_right,assoc;
} SummarySuffix;
static SummarySuffix *sf_active;
static Symbol sf_rebase(Symbol body){return ctx_comp(body,ctx_keep(context.Tail));}
static Symbol sf_rec(SummarySuffix*p,Symbol seed,Symbol n,Symbol body){return term(p->rec,pair(seed,n),body);}
static Theorem sf_rec_step(SummarySuffix*p,Symbol seed,Symbol n,Symbol body,Theorem number){
 Theorem t=sf_use(sf_law(p->s,"nat-recursion-successor",false,pair(seed,n),body),number);
 ThmBody e=view(get_thm(t)->y,equality_axioms.Eq),call=view(e.y,context.Let);
 return sf_eq_chain(t,sf_under(get_thm(number)->x,fol_value(call.x,call.y)));
}
static Theorem sf_nat_sum(SummarySuffix*p,Symbol a,Symbol b,Theorem na,Theorem nb){
 return logic_and_left(sf_use(sf_law(p->s,"natural-add-interval",true,a,b),bool_implications_conjoin(na,nb)));
}
static Theorem sf_sum_zero(SummarySuffix*p,Symbol a,Theorem na){
 Theorem integer=sf_use(sf_law(p->s,"int-natural",true,a,Y),na);
 Theorem norm=sf_use(sf_law(p->s,"to-int-identity",true,a,Y),integer);
 return sf_eq_chain(logic_from_truth(get_thm(na)->x,sf_law(p->s,"int-add-zero-right",true,a,Y)),norm);
}
static Theorem sf_sum_step(SummarySuffix*p,Symbol a,Symbol b,Theorem na,Theorem nb,bool left){
 Symbol g=get_thm(na)->x,total=term(p->sum,a,b),moving=left?a:b;
 Theorem ns=sf_nat_sum(p,a,b,na,nb),next=sf_use(sf_law(p->s,"int-succ-natural",true,moving,Y),left?na:nb);
 Symbol ctx=left?term(p->sum,context.Bvar0,ctx_lift(b)):term(p->sum,ctx_lift(a),context.Bvar0);
 Theorem t=fol_object_congruence(logic_eq_symmetry(next),ctx);
 t=sf_eq_chain(t,logic_from_truth(g,sf_law(p->s,left?"int-add-succ-left":"int-add-succ-right",true,a,b)));
 return sf_eq_chain(t,sf_use(sf_law(p->s,"int-succ-natural",true,total,Y),ns));
}
/* At the next step after the prefix, the concatenation index is len(a)+n. */
static Theorem sf_suffix_access(SummarySuffix*p,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x,a=boolean.P0,b=boolean.P1,size=unary(p->len,a),word=term(p->cat,a,b),sum=term(p->sum,p->count,n);
 Theorem nc=logic_weaken(g,p->count_laws.natural),ns=sf_nat_sum(p,p->count,n,nc,number);
 Theorem index=sf_eq_chain(sf_successor(p->s,sum,ns),logic_eq_symmetry(sf_sum_step(p,p->count,n,nc,number,true)));
 Theorem sizeeq=sf_eq_chain(logic_eq_symmetry(sf_successor(p->s,p->count,nc)),logic_weaken(g,p->count_laws.step));
 index=sf_eq_chain(index,fol_object_congruence(sizeeq,term(p->sum,context.Bvar0,ctx_lift(n))));
 Theorem nsize=logic_from_truth(g,list_truth(p->s,"list-length-natural",a,Y));
 Theorem bridge=sf_use(four_color_add_natural(p->s,size,n),nsize);
 bridge=sf_eq_chain(bridge,fol_object_congruence(sf_normal(p->s,n,number),term(p->sum,ctx_lift(size),context.Bvar0)));
 index=sf_eq_chain(index,logic_eq_symmetry(bridge));
 Theorem out=fol_object_congruence(index,term(p->at,ctx_lift(word),context.Bvar0));
 out=sf_eq_chain(out,sf_under(g,proof_equation(proof_template_instantiate(p->at_right,X,n))));
 return fol_object_congruence(out,sf_leaf(p->s,context.Bvar0,sf_rebase(p0(Y))));
}
static Theorem sf_suffix_step(Symbol n,Theorem number,Theorem hypothesis){
 SummarySuffix*p=sf_active;DefinitionState*s=p->s;
 Theorem ih=logic_uncurry(hypothesis);Symbol g=get_thm(ih)->x;number=logic_weaken(g,number);
 Symbol sn=unary(p->succ,n),sum=term(p->sum,p->count,n),
  old=sf_rec(p,p->cseed,unary(p->succ,sum),p->cbody),right=sf_rec(p,p->bseed,n,p->bbody),
  leaf=sf_leaf(s,term(p->at,boolean.P1,unary(p->su,n)),p0(Y));
 Theorem nc=logic_weaken(g,p->count_laws.natural),ns=sf_nat_sum(p,p->count,n,nc,number);
 Theorem nsn=sf_use(sf_law(s,"nat-successor",false,n,Y),number);
 Symbol body_context=term(p->rec,pair(ctx_lift(p->cseed),unary(p->succ,context.Bvar0)),sf_rebase(p->cbody));
 Theorem out=fol_object_congruence(sf_sum_step(p,p->count,n,nc,number,false),body_context);
 out=sf_eq_chain(out,sf_rec_step(p,p->cseed,unary(p->succ,sum),p->cbody,sf_use(sf_law(s,"nat-successor",false,sum,Y),ns)));
 Theorem access=sf_suffix_access(p,sn,nsn);
 // Re-express the row's successor(sum) index as count+successor(n).
 Theorem row_index=fol_object_congruence(logic_eq_symmetry(sf_sum_step(p,p->count,n,nc,number,false)),
  sf_leaf(s,term(p->at,ctx_lift(term(p->cat,boolean.P0,boolean.P1)),unary(p->su,context.Bvar0)),sf_rebase(p0(Y))));
 access=sf_eq_chain(row_index,access);
 access=sf_eq_chain(access,fol_object_congruence(logic_eq_symmetry(sf_successor(s,n,number)),sf_leaf(s,term(p->at,ctx_lift(boolean.P1),context.Bvar0),sf_rebase(p0(Y)))));
 out=sf_eq_chain(out,fol_object_congruence(access,sf_combine(p->join,ctx_lift(old),context.Bvar0,sf_rebase(p1(Y)))));
 out=sf_eq_chain(out,fol_object_congruence(ih,sf_combine(p->join,context.Bvar0,ctx_lift(leaf),sf_rebase(p1(Y)))));
 Theorem associative;
 if(sf_numeric){
  Theorem na=four_color_range_prefix_normalized(s,boolean.P0,p->count,nc),
   nb=four_color_range_prefix_normalized(s,boolean.P1,n,number);
  Symbol norm=require_to_nat(s),lf=four_color_numeric_range_require(s,NR_LEAF),value=unary(lf,X),
   normalized=pair(p0(value),pair(unary(norm,p0(p1(value))),unary(norm,p1(p1(value)))));
  Theorem lc=four_color_range_law(s,"numeric-range-leaf-normalized",normalized,value);
  lc=proof_equation(proof_template_instantiate(lc,term(p->at,boolean.P1,unary(p->su,n)),Y));
  associative=four_color_range_associative_at(s,p->left,right,leaf,na,nb,sf_under(g,lc));
 }else associative=sf_under(g,proof_equation(proof_template_instantiate(p->assoc,pair(p->left,pair(right,leaf)),p1(Y))));
 out=sf_eq_chain(out,associative);
 Theorem end=sf_rec_step(p,p->bseed,n,p->bbody,number);
 end=fol_object_congruence(end,sf_combine(p->join,ctx_lift(p->left),context.Bvar0,sf_rebase(p1(Y))));
 out=sf_eq_chain(out,logic_eq_symmetry(end));
 return logic_curry(out);
}
/* Return forall n. natural(n) -> (nonempty(left) -> the suffix invariant). */
static Theorem sf_suffix(SummarySuffix*p){
 DefinitionState*s=p->s;Symbol z=boolean.False,g=p->guard;
 Theorem zero=logic_from_truth(g,sf_law(s,"nat-zero",false,X,Y));
 Symbol body_context=term(p->rec,pair(ctx_lift(p->cseed),unary(p->succ,context.Bvar0)),sf_rebase(p->cbody));
 Theorem base=fol_object_congruence(sf_sum_zero(p,p->count,p->count_laws.natural),body_context);
 base=sf_eq_chain(base,sf_rec_step(p,p->cseed,p->count,p->cbody,p->count_laws.natural));
 Theorem access=sf_suffix_access(p,z,zero);
 Theorem row_index=fol_object_congruence(logic_eq_symmetry(sf_sum_zero(p,p->count,p->count_laws.natural)),
  sf_leaf(s,term(p->at,ctx_lift(term(p->cat,boolean.P0,boolean.P1)),unary(p->su,context.Bvar0)),sf_rebase(p0(Y))));
 access=sf_eq_chain(row_index,access);
 Symbol previous=sf_rec(p,p->cseed,p->count,p->cbody);
 base=sf_eq_chain(base,fol_object_congruence(access,sf_combine(p->join,ctx_lift(previous),context.Bvar0,sf_rebase(p1(Y)))));
 base=sf_eq_chain(base,fol_object_congruence(p->prefix,sf_combine(p->join,context.Bvar0,ctx_lift(p->bseed),sf_rebase(p1(Y)))));
 Theorem rz=sf_exact(sf_law(s,"nat-recursion-zero",false,p->bseed,p->bbody));
 Theorem end=sf_combine_congruence(p->join,proof_refl(p->left),rz,p1(Y));
 base=sf_eq_chain(base,sf_under(g,proof_symm(end)));
 Symbol k=context.Bvar0,sum=term(p->sum,ctx_lift(p->count),k),
  l=sf_rec(p,ctx_lift(p->cseed),unary(p->succ,sum),sf_rebase(p->cbody)),
  r=sf_combine(p->join,ctx_lift(p->left),sf_rec(p,ctx_lift(p->bseed),k,sf_rebase(p->bbody)),sf_rebase(p1(Y))),
  predicate=term(boolean.Impl,ctx_lift(g),eq_value(l,r));
 SummarySuffix*saved=sf_active;sf_active=p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(base),sf_suffix_step,p->sum);sf_active=saved;
 return all;
}

static Theorem sf_suffix_build(void*data){
 SummaryRequest*r=data;DefinitionState*s=r->s;Symbol lhs=r->lhs,rhs=r->rhs;
 ScratchMark mark=theory_scratch_mark();SummarySuffix p={.s=s};
 p.cat=require_list_concat(s);p.len=require_list_length(s);p.rec=require_natural_recursion(s);
 p.su=require_natural_successor(s);p.succ=require_successor(s);p.sum=require_integer_add(s);
 p.add=four_color_structure_require(s,SC_ADD);p.nat=require_natural(s);p.norm=require_to_nat(s);
 p.join=sf_join_symbol(s);p.at=four_color_structure_require(s,SC_AT);
 Symbol a=boolean.P0,b=boolean.P1,size=unary(p.len,a),z=boolean.False;
 p.guard=unary(boolean.Not,eq_value(size,z));
 const char*ar[]={"natural-add-interval","int-natural","to-int-identity","int-add-zero-right","int-succ-natural","int-add-succ-right","int-add-succ-left"};
 for(size_t i=0;i<sizeof(ar)/sizeof(*ar);++i)(void)sf_law(s,ar[i],true,X,Y);
 (void)sf_law(s,"nat-recursion-successor",false,X,Y);(void)sf_law(s,"nat-recursion-zero",false,X,Y);
 (void)sf_law(s,"nat-weak-induction",false,X,Y);(void)four_color_add_natural(s,X,Y);
 p.at_right=four_color_structural_law(s,"at-concat-right",term(p.at,term(p.cat,a,b),term(p.add,size,Y)),term(p.at,b,Y));
 Symbol aa=p0(X),bb=p0(p1(X)),cc=p1(p1(X)),j=p.join;
 Symbol left=sf_combine(j,sf_combine(j,aa,bb,Y),cc,Y),right=sf_combine(j,aa,sf_combine(j,bb,cc,Y),Y);
 if(!sf_numeric)p.assoc=four_color_summary_associative(s,left,right);
 FolOperator ops[]={{p.cat,0,2},{p.len,0,1},{p.rec,2,2},{p.su,0,1},{p.succ,0,1},{p.sum,0,2},
  {p.add,0,2},{p.nat,0,1},{p.norm,0,1},{p.join,sf_numeric?0:2,2},{p.at,0,2},{sets.Bigunion,0,1},
  {four_color_structure_require(s,SC_SUB),0,2},{four_color_structure_require(s,SC_LT),0,2}};
 FolFold folds[14];fol_operators_begin(folds,14,ops);
 ThmBody ra=sf_run(s,a),rb=sf_run(s,b),rc=sf_run(s,term(p.cat,a,b)),
  av=view(ra.x,boolean.Pair),bv=view(rb.x,boolean.Pair),cv=view(rc.x,boolean.Pair);
 p.count=av.y;p.seed=av.x;p.body=ra.y;p.bseed=bv.x;p.bbody=rb.y;p.cseed=cv.x;p.cbody=rc.y;
 p.left=sf_rec(&p,p.seed,p.count,p.body);
 Symbol initial=sf_rec(&p,p.cseed,p.count,p.cbody);
 Theorem prefix=four_color_summary_prefix(s,initial,ite(p.guard,p.left,initial));
 Theorem conditional_rule=proof_equation(eq_conditional_intro(p.guard,p.left,initial,proof_symm(prefix)));
 p.prefix=logic_eq_symmetry(sf_use(conditional_rule,logic_rewrite(logic_assume(p.guard),logic_proposition(p.guard))));
 p.count_laws=sf_count(s,size,logic_from_truth(p.guard,list_truth(s,"list-length-natural",a,Y)),logic_assume(p.guard));
 Theorem all=sf_suffix(&p);
 // Pack left, right and the requested suffix index into the single X input.
 all=proof_equation(proof_template_instantiate(all,pair(p0(X),p0(p1(X))),Y));
 Symbol n=p1(p1(X)),positive=unary(boolean.Not,eq_value(unary(p.len,p0(X)),z)),
  guard=both(positive,unary(p.nat,n));
 Theorem result=fol_all_eliminate(logic_from_truth(guard,all),n);
 ThmBody implication=view(get_thm(result)->y,boolean.Impl);
 result=logic_apply(result,fol_align_conclusion(logic_extract(guard,unary(p.nat,n)),implication.x));
 implication=view(get_thm(result)->y,boolean.Impl);
 result=logic_apply(result,fol_align_conclusion(logic_extract(guard,positive),implication.x));
 ThmBody branches=view(view(rhs,conditional.Ite).y,boolean.Pair);
 result=fol_align_conclusion(result,eq_value(lhs,branches.x));
 result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(result))));
 fol_operators_end(folds,14);
 result=sf_chain(result,fol_equal(get_thm(result)->f,rhs));
 return theory_scratch_return(mark,result);
}

Theorem four_color_summary_suffix(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();Symbol a=boolean.P0,b=p0(p1(X)),n=p1(p1(X));
 ThmBody ar=sf_run(s,a),br=sf_run(s,b),cr=sf_run(s,term(require_list_concat(s),a,b)),
  ac=view(ar.x,boolean.Pair),bc=view(br.x,boolean.Pair),cc=view(cr.x,boolean.Pair);
 Symbol l=term(cr.f,pair(cc.x,unary(require_successor(s),term(require_integer_add(s),ac.y,n))),cr.y),
  r=sf_combine(sf_join_symbol(s),ar.out,term(br.f,pair(bc.x,n),br.y),p1(Y)),
  g=both(unary(boolean.Not,eq_value(unary(require_list_length(s),a),boolean.False)),unary(require_natural(s),n));
 SummaryRequest request={s,l,ite(g,r,l)};
 Theorem t=lemma_require(sf_numeric?"lemma.fourcolor.range.suffix.v1":"lemma.fourcolor.summary.suffix.v1",(ThmBody){request.lhs,request.rhs,X,Y},sf_suffix_build,&request);
 t=sf_chain(fol_equal(lhs,request.lhs),t);t=sf_chain(t,fol_equal(request.rhs,rhs));
 return theory_scratch_return(mark,t);
}

static Theorem sf_at_normal(DefinitionState*s,Symbol word,Symbol n){
 Symbol at=four_color_structure_require(s,SC_AT),list=require_to_list(s),nw=unary(list,word);
 Theorem t=opened(at,nw,n),u=opened(at,word,n);
 ThmBody choice=view(get_thm(t)->f,conditional.Ite),test=view(choice.x,sets.In),branches=view(choice.y,boolean.Pair),value=view(branches.x,require_graph_apply(s));
 Theorem condition=proof_congruence(sets.In,proof_refl(test.x),list_equation(s,"list-length-normalized",word,Y));
 Theorem result=proof_congruence(value.f,list_equation(s,"to-list-idempotent",word,Y),proof_refl(value.y));
 t=sf_chain(t,ite_rewrite(condition,result,proof_refl(branches.y)));
 return sf_chain(t,proof_symm(u));
}
/* The fold depends on the normalized list only. Keep the step folded except
 * for its one accessor; transport its argument normalization once. */
static Theorem sf_fold_normal(DefinitionState*s,Symbol word,Symbol model){
 Symbol fold=sf_fold_symbol(s),nw=unary(require_to_list(s),word);
 Theorem t=sf_open_fold(fold,nw,model),u=sf_open_fold(fold,word,model);
 ThmBody lc=view(get_thm(t)->f,conditional.Ite),rc=view(get_thm(u)->f,conditional.Ite),
  lb=view(lc.y,boolean.Pair),rb=view(rc.y,boolean.Pair),
  lr=view(lb.y,require_natural_recursion(s)),rr=view(rb.y,lr.f),la=view(lr.x,boolean.Pair),
  seed=view(la.x,sf_numeric?four_color_numeric_range_require(s,NR_LEAF):context.Let),sub=view(la.y,four_color_structure_require(s,SC_SUB));
 Theorem length=list_equation(s,"list-length-normalized",word,Y);
 Theorem condition=proof_congruence(equality_axioms.Eq,length,proof_refl(boolean.False));
 Theorem seed_access=sf_at_normal(s,word,boolean.False);
 Theorem first=sf_numeric?proof_diagonal_congruence(seed.f,seed_access):proof_congruence(context.Let,seed_access,proof_refl(seed.y));
 Theorem count=proof_congruence(sub.f,length,proof_refl(sub.y));
 ThmBody step=view(lr.y,sf_join_symbol(s));
 ThmBody args=sf_numeric?step:view(step.x,boolean.Pair);
 ThmBody next=view(args.y,sf_numeric?four_color_numeric_range_require(s,NR_LEAF):context.Let),
  access=view(next.x,four_color_structure_require(s,SC_AT));
 Theorem norm=sf_at_normal(s,ctx_lift(word),access.y);
 norm=sf_chain(fol_equal(access.out,get_thm(norm)->out),norm);
 Theorem row=sf_numeric?proof_diagonal_congruence(next.f,norm):proof_congruence(context.Let,norm,proof_refl(next.y));
 row=sf_combine_congruence(step.f,proof_refl(args.x),row,step.y);
 row=sf_chain(row,fol_equal(get_thm(row)->f,rr.y));
 Theorem run=proof_congruence(lr.f,proof_congruence(boolean.Pair,first,count),row);
 t=sf_chain(t,ite_rewrite(condition,proof_refl(lb.x),run));
 return sf_chain(t,proof_symm(u));
}
static Theorem sf_select_no(Theorem no,Symbol condition,Symbol a,Symbol b){
 Theorem t=sf_under(get_thm(no)->x,proof_symm(ite_swap(condition,b,a)));
 return sf_eq_chain(t,sf_selected(no,b,a));
}
/* Degenerate concatenations reduce to the normalized remaining list. */
static Theorem sf_empty_concat(DefinitionState*s,bool left,Theorem empty){
 Symbol g=get_thm(empty)->x,a=boolean.P0,b=boolean.P1,list=require_to_list(s),cat=require_list_concat(s),fold=sf_fold_symbol(s);
 Theorem normal=sf_under(g,proof_symm(list_equation(s,"list-concat-normalized",a,b)));
 Theorem zero=list_empty_from_length(s,left?a:b,empty);
 Symbol body=left?term(cat,context.Bvar0,ctx_lift(unary(list,b))):term(cat,ctx_lift(unary(list,a)),context.Bvar0);
 normal=sf_eq_chain(normal,fol_object_congruence(zero,body));
 Symbol remaining=left?b:a;
 normal=sf_eq_chain(normal,sf_under(g,list_equation(s,left?"list-concat-empty-left":"list-concat-empty-right",unary(list,remaining),Y)));
 normal=sf_eq_chain(normal,sf_under(g,list_equation(s,"to-list-idempotent",remaining,Y)));
 normal=fol_object_congruence(normal,sf_fold_apply(fold,context.Bvar0,sf_rebase(Y)));
 return sf_eq_chain(normal,sf_under(g,sf_fold_normal(s,remaining,Y)));
}

Theorem four_color_summary_concat(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();SummarySuffix p={.s=s};
 p.cat=require_list_concat(s);p.len=require_list_length(s);p.rec=require_natural_recursion(s);
 p.su=require_natural_successor(s);p.succ=require_successor(s);p.sum=require_integer_add(s);
 p.nat=require_natural(s);p.norm=require_to_nat(s);p.join=sf_join_symbol(s);
 Symbol fold=sf_fold_symbol(s),sub=four_color_structure_require(s,SC_SUB),
  a=boolean.P0,b=boolean.P1,z=boolean.False,word=term(p.cat,a,b),la=unary(p.len,a),lb=unary(p.len,b),
  za=eq_value(la,z),zb=eq_value(lb,z),ga=unary(boolean.Not,za),gb=unary(boolean.Not,zb),g=both(ga,gb);
 // Prepare the reusable suffix theorem on its independent triple of inputs.
 ThmBody ar=sf_run(s,a),br=sf_run(s,p0(p1(X))),cr=sf_run(s,term(p.cat,a,p0(p1(X)))),
  ac=view(ar.x,boolean.Pair),bc=view(br.x,boolean.Pair),cc=view(cr.x,boolean.Pair);
 Symbol n=p1(p1(X)),sl=sf_rec(&p,cc.x,unary(p.succ,term(p.sum,ac.y,n)),cr.y),
  sr=sf_combine(p.join,ar.out,sf_rec(&p,bc.x,n,br.y),p1(Y)),sg=both(ga,unary(p.nat,n));
 Theorem suffix=four_color_summary_suffix(s,sl,ite(sg,sr,sl));
 const char*ls[]={"list-concat-length","list-concat-normalized","list-concat-empty-left","list-concat-empty-right","list-length-normalized","to-list-idempotent"};
 for(size_t i=0;i<sizeof(ls)/sizeof(*ls);++i)(void)list_equation(s,ls[i],X,Y);
 (void)list_empty_from_length(s,X,logic_assume(eq_value(unary(p.len,X),z)));
 FolOperator ops[]={{p.cat,0,2},{p.len,0,1},{p.rec,2,2},{p.su,0,1},{p.succ,0,1},{p.sum,0,2},
  {p.nat,0,1},{p.norm,0,1},{p.join,sf_numeric?0:2,2},{four_color_structure_require(s,SC_AT),0,2},
  {sets.Bigunion,0,1},{sub,0,2},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{fold,sf_numeric?0:2,sf_numeric?1:2}};
 FolFold folds[15];fol_operators_begin(folds,15,ops);
 ar=sf_run(s,a);br=sf_run(s,b);cr=sf_run(s,word);
 ac=view(ar.x,boolean.Pair);bc=view(br.x,boolean.Pair);cc=view(cr.x,boolean.Pair);
 Theorem na=logic_from_truth(g,list_truth(s,"list-length-natural",a,Y)),nb=logic_from_truth(g,list_truth(s,"list-length-natural",b,Y));
 SeededCount ca=sf_count(s,la,na,logic_extract(g,ga)),cb=sf_count(s,lb,nb,logic_extract(g,gb));
 Theorem ea=sf_eq_chain(logic_eq_symmetry(sf_successor(s,ac.y,ca.natural)),ca.step),
  eb=sf_eq_chain(logic_eq_symmetry(sf_successor(s,bc.y,cb.natural)),cb.step);
 Theorem nbs=sf_use(sf_law(s,"nat-successor",false,bc.y,Y),cb.natural);
 Theorem length=sf_under(g,list_equation(s,"list-concat-length",a,b));
 length=sf_eq_chain(length,fol_object_congruence(logic_eq_symmetry(ea),term(p.sum,context.Bvar0,ctx_lift(lb))));
 length=sf_eq_chain(length,fol_object_congruence(logic_eq_symmetry(eb),term(p.sum,ctx_lift(unary(p.succ,ac.y)),context.Bvar0)));
 length=sf_eq_chain(length,sf_sum_step(&p,ac.y,unary(p.succ,bc.y),ca.natural,nbs,true));
 length=sf_eq_chain(length,fol_object_congruence(sf_sum_step(&p,ac.y,bc.y,ca.natural,cb.natural,false),unary(p.succ,context.Bvar0)));
 Symbol total=term(p.sum,ac.y,bc.y),q=unary(p.succ,total);
 Theorem nt=sf_nat_sum(&p,ac.y,bc.y,ca.natural,cb.natural),nq=sf_use(sf_law(s,"nat-successor",false,total,Y),nt);
 Theorem size=sf_eq_chain(length,logic_eq_symmetry(sf_successor(s,q,nq)));
 // The total seeded count is q: subtracting one from succ(q) is q.
 Symbol one=unary(p.su,z);
 Theorem count=fol_object_congruence(size,term(sub,context.Bvar0,ctx_lift(one)));
 Theorem reduction=four_color_structural_law(s,"subtract-successors",term(sub,unary(p.su,X),unary(p.su,Y)),term(sub,unary(p.norm,X),unary(p.norm,Y)));
 reduction=proof_equation(proof_template_instantiate(reduction,q,z));
 reduction=sf_chain(reduction,proof_congruence(sub,proof_refl(unary(p.norm,q)),four_color_structural_law(s,"nat-normal-zero",unary(p.norm,z),z)));
 count=sf_eq_chain(count,sf_under(g,reduction));
 count=sf_eq_chain(count,fol_object_congruence(sf_normal(s,q,nq),term(sub,context.Bvar0,ctx_lift(z))));
 Theorem subzero=four_color_structural_law(s,"subtract-zero",term(sub,X,z),unary(p.norm,X));
 count=sf_eq_chain(count,sf_under(g,proof_equation(proof_template_instantiate(subzero,q,Y))));
 count=sf_eq_chain(count,sf_normal(s,q,nq));
 // Select the concatenation's nonempty branch with checked nonzeroness.
 Theorem notzero=four_color_structural_law(s,"eq-successor-zero",eq_value(unary(p.su,X),z),z);
 notzero=proof_equation(proof_template_instantiate(notzero,q,Y));
 Theorem ce=sf_eq_chain(fol_object_congruence(size,eq_value(context.Bvar0,ctx_lift(z))),sf_under(g,notzero));
 Theorem nonempty=logic_eq_rewrite(logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,z)))),
  logic_eq_symmetry(fol_object_congruence(ce,unary(boolean.Not,context.Bvar0))));
 Theorem opened_c=sf_open_fold(fold,word,Y);ThmBody choice=view(get_thm(opened_c)->f,conditional.Ite),branches=view(choice.y,boolean.Pair);
 Theorem out=sf_eq_chain(sf_under(g,opened_c),sf_select_no(nonempty,choice.x,branches.x,branches.y));
 out=sf_eq_chain(out,fol_object_congruence(count,term(p.rec,pair(ctx_lift(cc.x),context.Bvar0),sf_rebase(cr.y))));
 suffix=proof_equation(proof_template_instantiate(suffix,pair(a,pair(b,bc.y)),Y));
 ThmBody sel=view(get_thm(suffix)->f,conditional.Ite),sp=view(sel.y,boolean.Pair);
 Theorem cond=proof_equation(eq_conditional_intro(sel.x,sp.x,sp.y,proof_symm(suffix)));
 Theorem valid=bool_implications_conjoin(logic_extract(g,ga),cb.natural);
 valid=logic_rewrite(fol_align_conclusion(valid,sel.x),logic_proposition(sel.x));
 out=sf_eq_chain(out,logic_eq_symmetry(sf_use(cond,valid)));
 // Replace raw runs by the nonempty folds of the two operands.
 Theorem oa=sf_open_fold(fold,a,Y),ob=sf_open_fold(fold,b,Y);
 ThmBody ia=view(get_thm(oa)->f,conditional.Ite),ib=view(get_thm(ob)->f,conditional.Ite),ba=view(ia.y,boolean.Pair),bb=view(ib.y,boolean.Pair);
 Theorem av=sf_eq_chain(sf_under(g,oa),sf_select_no(logic_extract(g,ga),ia.x,ba.x,ba.y)),
  bv=sf_eq_chain(sf_under(g,ob),sf_select_no(logic_extract(g,gb),ib.x,bb.x,bb.y));
 Theorem joined=fol_object_congruence(logic_eq_symmetry(av),sf_combine(p.join,context.Bvar0,ctx_lift(br.out),sf_rebase(p1(Y))));
 joined=sf_eq_chain(joined,fol_object_congruence(logic_eq_symmetry(bv),sf_combine(p.join,ctx_lift(sf_fold_apply(fold,a,Y)),context.Bvar0,sf_rebase(p1(Y)))));
 out=sf_eq_chain(out,joined);
 Symbol fa=sf_fold_apply(fold,a,Y),fb=sf_fold_apply(fold,b,Y),j=sf_combine(p.join,fa,fb,p1(Y));
 Theorem selected=sf_select_no(logic_extract(g,ga),za,fb,ite(zb,fa,j));
 selected=sf_eq_chain(selected,sf_select_no(logic_extract(g,gb),zb,fa,j));
 out=sf_eq_chain(out,logic_eq_symmetry(selected));
 // Empty operands: normalization plus list extensionality, no fold induction.
 Symbol hg=both(ga,zb);
 Theorem emptyb=sf_empty_concat(s,false,logic_extract(hg,zb));
 Theorem tail=sf_select_no(logic_extract(hg,ga),za,fb,ite(zb,fa,j));
 tail=sf_eq_chain(tail,sf_selected(logic_extract(hg,zb),fa,j));
 emptyb=sf_eq_chain(emptyb,logic_eq_symmetry(tail));
 emptyb=fol_align_conclusion(emptyb,eq_value(lhs,rhs));
 out=fol_align_conclusion(out,eq_value(lhs,rhs));
 Theorem combined=logic_or_cases(logic_from_truth(ga,proof_symm(bool_or_complement(zb))),emptyb,out);
 Symbol topa=both(boolean.True,za),topb=both(boolean.True,ga);
 Theorem emptya=sf_empty_concat(s,true,logic_extract(topa,za));
 emptya=sf_eq_chain(emptya,logic_eq_symmetry(sf_selected(logic_extract(topa,za),fb,ite(zb,fa,j))));
 emptya=fol_align_conclusion(emptya,eq_value(lhs,rhs));
 Theorem result=logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(za))),emptya,logic_weaken(topb,combined));
 result=sf_exact(logic_close(result));
 fol_operators_end(folds,15);
 result=sf_chain(fol_equal(lhs,get_thm(result)->out),result);result=sf_chain(result,fol_equal(get_thm(result)->f,rhs));
 return theory_scratch_return(mark,result);
}

Theorem four_color_numeric_range_concat(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();bool saved=sf_numeric;sf_numeric=true;
 Symbol range=sf_fold_symbol(s),join=sf_join_symbol(s),cat=require_list_concat(s),len=require_list_length(s),
  a=boolean.P0,b=boolean.P1,fa=unary(range,a),fb=unary(range,b),
  l=unary(range,term(cat,a,b)),r=ite(eq_value(unary(len,a),boolean.False),fb,
   ite(eq_value(unary(len,b),boolean.False),fa,term(join,fa,fb)));
 FolOperator leaf={four_color_numeric_range_require(s,NR_LEAF),0,1};FolFold scope;fol_operators_begin(&scope,1,&leaf);
 Theorem out=four_color_summary_concat(s,l,r);
 out=proof_equation(proof_template_instantiate(out,pair(X,Y),Y));
 out=sf_chain(fol_equal(lhs,get_thm(out)->out),out);out=sf_chain(out,fol_equal(get_thm(out)->f,rhs));
 fol_operators_end(&scope,1);sf_numeric=saved;return theory_scratch_return(mark,out);
}

/* Endpoint observations of an arbitrary adjacent summary. No assumption about
 * the leaf's shape, its flag, or the comparator is needed. Observe the two
 * projections separately: reconstructing p1(leaf) would require pair eta. */
static Symbol sf_ends(Symbol value){return pair(p0(p1(value)),p1(p1(value)));}
typedef struct {DefinitionState*s;Symbol rec,at,join,nat,su,succ,seed,body;} SummaryEndpoints;
static SummaryEndpoints *sf_endpoints_active;
static Symbol sf_endpoint_run(SummaryEndpoints*p,Symbol n){return term(p->rec,pair(p->seed,n),p->body);}
static Symbol sf_endpoint_leaf(SummaryEndpoints*p,Symbol n){return let(term(p->at,X,n),p0(Y));}
static Theorem sf_endpoints_step(Symbol n,Theorem number,Theorem hypothesis){
 SummaryEndpoints*p=sf_endpoints_active;DefinitionState*s=p->s;Symbol g=get_thm(number)->x;
 Theorem step=sf_use(sf_law(s,"nat-recursion-successor",false,pair(p->seed,n),p->body),number);
 ThmBody e=view(get_thm(step)->y,equality_axioms.Eq),call=view(e.y,context.Let);
 step=sf_eq_chain(step,sf_under(g,fol_value(call.x,call.y)));
 Symbol previous=sf_endpoint_run(p,n),leaf=sf_endpoint_leaf(p,unary(p->su,n));
 Symbol joined=term(p->join,pair(previous,leaf),p1(Y));
 step=fol_align_conclusion(step,eq_value(sf_endpoint_run(p,unary(p->succ,n)),joined));
 Theorem out=fol_object_congruence(step,sf_ends(context.Bvar0));
 Theorem join=opened(p->join,pair(previous,leaf),p1(Y));
 Theorem projections=proof_congruence(boolean.Pair,
   proof_diagonal_congruence(boolean.P0,proof_diagonal_congruence(boolean.P1,join)),
   proof_diagonal_congruence(boolean.P1,proof_diagonal_congruence(boolean.P1,join)));
 Symbol observed=pair(p0(p1(previous)),p1(p1(leaf)));
 projections=sf_chain(projections,fol_equal(get_thm(projections)->f,observed));
 out=sf_eq_chain(out,sf_under(g,projections));
 hypothesis=fol_align_conclusion(hypothesis,eq_value(sf_ends(previous),pair(p0(p1(p->seed)),p1(p1(sf_endpoint_leaf(p,n))))));
 Theorem low=fol_object_congruence(hypothesis,p0(context.Bvar0));
 low=fol_align_conclusion(low,eq_value(p0(p1(previous)),p0(p1(p->seed))));
 out=sf_eq_chain(out,fol_object_congruence(low,pair(context.Bvar0,ctx_lift(p1(p1(leaf))))));
 Symbol nextbody=pair(ctx_lift(p0(p1(p->seed))),p1(p1(let(term(p->at,ctx_lift(X),context.Bvar0),sf_rebase(p0(Y))))));
 return sf_eq_chain(out,fol_object_congruence(sf_successor(s,n,number),nextbody));
}
static Symbol sf_endpoints_formula(DefinitionState*s){
 bool saved=sf_numeric;sf_numeric=false;ThmBody run=sf_run(s,p0(X));sf_numeric=saved;
 ThmBody args=view(run.x,boolean.Pair);Symbol n=p1(X),value=term(run.f,pair(args.x,n),run.y),
  leaf=let(term(four_color_structure_require(s,SC_AT),p0(X),n),p0(Y)),
  expected=pair(p0(p1(args.x)),p1(p1(leaf)));
 return term(boolean.Impl,unary(require_natural(s),n),eq_value(sf_ends(value),expected));
}
static Theorem sf_endpoints_build(void*data){
 DefinitionState*s=data;ScratchMark mark=theory_scratch_mark();
 SummaryEndpoints p={.s=s,.rec=require_natural_recursion(s),.at=four_color_structure_require(s,SC_AT),
  .join=four_color_summary_require(s,GS_JOIN),.nat=require_natural(s),.su=require_natural_successor(s),.succ=require_successor(s)};
 (void)sf_law(s,"nat-recursion-zero",false,X,Y);(void)sf_law(s,"nat-recursion-successor",false,X,Y);
 (void)sf_law(s,"nat-weak-induction",false,X,Y);(void)sf_law(s,"to-nat-identity",true,X,Y);
 FolOperator ops[]={{p.rec,2,2},{p.at,0,2},{p.join,2,2},{p.nat,0,1},{p.su,0,1},{p.succ,0,1},{require_to_nat(s),0,1}};
 FolFold folds[7];fol_operators_begin(folds,7,ops);
 bool saved_mode=sf_numeric;sf_numeric=false;ThmBody run=sf_run(s,X);sf_numeric=saved_mode;
 ThmBody args=view(run.x,boolean.Pair);p.seed=args.x;p.body=run.y;
 Theorem zero=sf_exact(sf_law(s,"nat-recursion-zero",false,p.seed,p.body));
 Theorem base=proof_congruence(boolean.Pair,
  proof_diagonal_congruence(boolean.P0,proof_diagonal_congruence(boolean.P1,zero)),
  proof_diagonal_congruence(boolean.P1,proof_diagonal_congruence(boolean.P1,zero)));
 Symbol b=context.Bvar0,r=term(p.rec,pair(ctx_lift(p.seed),b),sf_rebase(p.body)),
  leaf=let(term(p.at,ctx_lift(X),b),sf_rebase(p0(Y))),
  predicate=eq_value(sf_ends(r),pair(ctx_lift(p0(p1(p.seed))),p1(p1(leaf))));
 SummaryEndpoints*saved=sf_endpoints_active;sf_endpoints_active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(base)),sf_endpoints_step,require_to_nat(s));
 sf_endpoints_active=saved;
 all=proof_equation(proof_template_instantiate(all,p0(X),Y));
 Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),p1(X));
 result=fol_align_conclusion(result,sf_endpoints_formula(s));
 result=proof_equation(logic_close(result));fol_operators_end(folds,7);
 return theory_scratch_return(mark,result);
}
Theorem four_color_summary_endpoint_law(DefinitionState*s){
 Symbol formula=sf_endpoints_formula(s);
 return lemma_require("lemma.fourcolor.summary.endpoints.v1",(ThmBody){boolean.True,formula,X,Y},sf_endpoints_build,s);
}
Theorem four_color_summary_endpoints(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();Theorem t=four_color_summary_endpoint_law(s);
 ThmBody formula=view(get_thm(t)->f,boolean.Impl);
 Theorem fact=sf_use(t,logic_assume(formula.x));
 t=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(fact))));
 t=sf_chain(fol_equal(lhs,get_thm(t)->out),t);t=sf_chain(t,fol_equal(get_thm(t)->f,rhs));
 return theory_scratch_return(mark,t);
}

/* Numeric strict sortedness is exactly the successful adjacent fold, with an
 * explicit empty-list case. One prefix induction relates its flag to the
 * defining bounded universal; the endpoint lemma supplies the previous value. */
typedef struct {
 DefinitionState*s;Symbol rec,at,join,leaf,nat,norm,su,succ,sub,lt,len,fold,sorted,model,seed,body,row;
 Theorem endpoints,subtract,subtract_zero,successor_nonzero;
} NumericSummary;
static NumericSummary *sf_numeric_summary_active;
static Symbol ns_all(NumericSummary*p,Symbol n){return quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),p->row);}
static Symbol ns_run(NumericSummary*p,Symbol n){return term(p->rec,pair(p->seed,n),p->body);}
static Theorem ns_all_step(NumericSummary*p,Symbol n){
 Symbol b=context.Bvar0;
 Theorem t=proof_congruence(quantifiers.AllImpl,
  proof_congruence(sets.In,proof_refl(b),proof_diagonal_congruence(context.Lift,opened(p->succ,n,n))),proof_refl(p->row));
 t=sf_chain(t,proof_equation(set_all_insert(n,n,p->row)));
 Theorem row=sf_chain(ite_round_definition(ctx_let(n,p->row)),fol_evaluate(n,p->row));
 return sf_chain(t,proof_congruence(boolean.And,proof_refl(ns_all(p,n)),row));
}
static Theorem ns_row_successor(NumericSummary*p,Symbol n,Theorem number){
 DefinitionState*s=p->s;Symbol g=get_thm(number)->x,sn=unary(p->succ,n),one=unary(p->su,boolean.False),
  next=term(p->at,X,sn),prev=term(p->at,X,n),flag=eq_value(next,unary(p->norm,next));
 Theorem successor=sf_successor(s,n,number);
 Theorem sub=fol_object_congruence(logic_eq_symmetry(successor),term(p->sub,context.Bvar0,ctx_lift(one)));
 sub=sf_eq_chain(sub,sf_under(g,proof_equation(proof_template_instantiate(p->subtract,n,boolean.False))));
 Theorem zero=four_color_structural_law(s,"nat-normal-zero",unary(p->norm,boolean.False),boolean.False);
 sub=sf_eq_chain(sub,sf_under(g,proof_congruence(p->sub,proof_refl(unary(p->norm,n)),zero)));
 sub=sf_eq_chain(sub,sf_under(g,proof_equation(proof_template_instantiate(p->subtract_zero,unary(p->norm,n),Y))));
 sub=sf_eq_chain(sub,sf_under(g,sf_exact(sf_law(s,"to-nat-idempotent",true,n,Y))));
 sub=sf_eq_chain(sub,sf_normal(s,n,number));
 Theorem nonzero=fol_object_congruence(logic_eq_symmetry(successor),eq_value(context.Bvar0,ctx_lift(boolean.False)));
 nonzero=sf_eq_chain(nonzero,sf_under(g,proof_equation(proof_template_instantiate(p->successor_nonzero,n,Y))));
 Theorem row=fol_evaluate(sn,p->row);Symbol rowvalue=get_thm(row)->f,target=both(flag,term(p->lt,prev,next));
 Theorem out=sf_under(g,proof_refl(rowvalue));
 Symbol compare=term(p->lt,term(p->at,X,term(p->sub,sn,one)),next);
 out=sf_eq_chain(out,fol_object_congruence(nonzero,both(ctx_lift(flag),term(boolean.Or,context.Bvar0,ctx_lift(compare)))));
 Symbol atoms[]={flag,compare};
 Theorem simplify=boolean_equation(both(flag,term(boolean.Or,boolean.False,compare)),both(flag,compare),2,atoms);
 out=sf_eq_chain(out,sf_under(g,simplify));
 out=sf_eq_chain(out,fol_object_congruence(sub,both(ctx_lift(flag),term(p->lt,term(p->at,ctx_lift(X),context.Bvar0),ctx_lift(next)))));
 return fol_align_conclusion(out,eq_value(rowvalue,target));
}
/* All previous entries are natural. Use just the last instance to remove the
 * normalization in the boundary comparison, not a second traversal. */
static Theorem ns_boundary(NumericSummary*p,Symbol n){
 Symbol prev=term(p->at,X,n),next=term(p->at,X,unary(p->succ,n)),
  all=ns_all(p,unary(p->succ,n)),nf=eq_value(next,unary(p->norm,next)),
  normcmp=term(p->lt,unary(p->norm,prev),unary(p->norm,next)),cmp=term(p->lt,prev,next),
  guard=both(all,nf),left=both(all,both(nf,normcmp)),right=both(all,both(nf,cmp));
 Theorem membership=sf_exact(sf_law(p->s,"successor-membership",false,n,n));
 ThmBody rhs=view(get_thm(membership)->f,boolean.Or);
 membership=sf_chain(membership,proof_congruence(boolean.Or,proof_refl(rhs.x),proof_equation_symm(eq_reflexive(n))));
 membership=sf_chain(membership,bool_or_true(rhs.x));
 Theorem row=fol_all_eliminate(logic_extract(guard,all),n);
 row=logic_apply(row,logic_from_truth(guard,proof_symm(membership)));
 Theorem natural=logic_and_left(row),other=logic_extract(guard,nf);
 natural=fol_align_conclusion(natural,eq_value(prev,unary(p->norm,prev)));
 Theorem compare=fol_object_congruence(logic_eq_symmetry(natural),term(p->lt,context.Bvar0,ctx_lift(unary(p->norm,next))));
 compare=sf_eq_chain(compare,fol_object_congruence(logic_eq_symmetry(other),term(p->lt,ctx_lift(prev),context.Bvar0)));
 Theorem forward=logic_eq_rewrite(logic_extract(left,normcmp),sf_use(proof_equation(compare),bool_implications_conjoin(logic_extract(left,all),logic_extract(left,nf))));
 forward=bool_implications_conjoin(logic_extract(left,all),bool_implications_conjoin(logic_extract(left,nf),forward));
 Theorem backward=logic_eq_rewrite(logic_extract(right,cmp),logic_eq_symmetry(sf_use(proof_equation(compare),bool_implications_conjoin(logic_extract(right,all),logic_extract(right,nf)))));
 backward=bool_implications_conjoin(logic_extract(right,all),bool_implications_conjoin(logic_extract(right,nf),backward));
 return bool_implies_antisymm(forward,backward);
}
static Theorem ns_prefix_step(Symbol n,Theorem number,Theorem hypothesis){
 NumericSummary*p=sf_numeric_summary_active;DefinitionState*s=p->s;Symbol g=get_thm(number)->x,
  sn=unary(p->succ,n),previous=ns_run(p,n),next=term(p->at,X,sn),prev=term(p->at,X,n),
  flag=eq_value(next,unary(p->norm,next)),all=ns_all(p,sn);
 Theorem step=sf_use(sf_law(s,"nat-recursion-successor",false,pair(p->seed,n),p->body),number);
 ThmBody e=view(get_thm(step)->y,equality_axioms.Eq),call=view(e.y,context.Let);
 FolOperator leafop={p->leaf,0,1};FolFold leafscope;fol_operators_begin(&leafscope,1,&leafop);
 step=sf_eq_chain(step,sf_under(g,fol_value(call.x,call.y)));
 fol_operators_end(&leafscope,1);
 step=fol_object_congruence(step,p0(context.Bvar0));
 ThmBody update=view(view(get_thm(step)->y,equality_axioms.Eq).y,boolean.P0),join=view(update.x,p->join);
 Theorem jo=opened(p->join,join.x,join.y);
 jo=proof_diagonal_congruence(boolean.P0,jo);
 // Keep the recurrence folded while exposing just the leaf and comparator.
 Symbol rawnext=term(p->at,X,unary(p->su,n)),rawflag=eq_value(rawnext,unary(p->norm,rawnext)),
  rawcmp=term(p->lt,p1(p1(previous)),unary(p->norm,rawnext)),raw=both(p0(previous),both(rawflag,rawcmp));
 jo=sf_chain(jo,fol_equal(get_thm(jo)->f,raw));step=sf_eq_chain(step,sf_under(g,jo));
 Symbol replaceindex=both(ctx_lift(p0(previous)),both(eq_value(term(p->at,ctx_lift(X),context.Bvar0),unary(p->norm,term(p->at,ctx_lift(X),context.Bvar0))),
   term(p->lt,ctx_lift(p1(p1(previous))),unary(p->norm,term(p->at,ctx_lift(X),context.Bvar0)))));
 step=sf_eq_chain(step,fol_object_congruence(sf_successor(s,n,number),replaceindex));
 Theorem ends=proof_equation(proof_template_instantiate(p->endpoints,pair(X,n),p->model));
 ends=sf_use(ends,number);ends=fol_object_congruence(ends,p1(context.Bvar0));
 ends=fol_align_conclusion(ends,eq_value(p1(p1(previous)),unary(p->norm,prev)));
 step=sf_eq_chain(step,fol_object_congruence(ends,both(ctx_lift(p0(previous)),both(ctx_lift(flag),term(p->lt,context.Bvar0,ctx_lift(unary(p->norm,next)))))));
 hypothesis=fol_align_conclusion(hypothesis,eq_value(p0(previous),all));
 step=sf_eq_chain(step,fol_object_congruence(hypothesis,both(context.Bvar0,ctx_lift(both(flag,term(p->lt,unary(p->norm,prev),unary(p->norm,next)))))));
 step=sf_eq_chain(step,sf_under(g,ns_boundary(p,n)));
 Theorem row=ns_row_successor(p,n,number);
 step=sf_eq_chain(step,fol_object_congruence(logic_eq_symmetry(row),both(ctx_lift(all),context.Bvar0)));
 return sf_eq_chain(step,sf_under(g,proof_symm(ns_all_step(p,sn))));
}
static Theorem ns_prefix_build(void*data){
 NumericSummary*p=data;DefinitionState*s=p->s;Symbol z=boolean.False,b=context.Bvar0;
 Theorem zero=sf_exact(sf_law(s,"nat-recursion-zero",false,p->seed,p->body));
 Theorem base=proof_diagonal_congruence(boolean.P0,zero);
 Symbol first=term(p->at,X,z),flag=eq_value(first,unary(p->norm,first));
 base=sf_chain(base,fol_equal(get_thm(base)->f,flag));
 Theorem empty=proof_equation(set_all_empty(p->row)),row=proof_refl(get_thm(fol_evaluate(z,p->row))->f);
 Symbol compare=term(p->lt,term(p->at,X,term(p->sub,z,unary(p->su,z))),first);
 row=sf_chain(row,fol_equal(get_thm(row)->f,both(flag,term(boolean.Or,eq_value(z,z),compare))));
 row=sf_chain(row,proof_congruence(boolean.And,proof_refl(flag),proof_congruence(boolean.Or,proof_equation_symm(eq_reflexive(z)),proof_refl(compare))));
 Symbol atoms[]={flag,compare};
 row=sf_chain(row,boolean_equation(get_thm(row)->f,flag,2,atoms));
 Theorem quant=ns_all_step(p,z);
 quant=sf_chain(quant,proof_congruence(boolean.And,empty,proof_refl(get_thm(row)->out)));
 quant=sf_chain(quant,proof_congruence(boolean.And,proof_refl(boolean.True),row));
 quant=sf_chain(quant,boolean_equation(get_thm(quant)->f,flag,1,&flag));
 base=sf_chain(base,proof_symm(quant));
 Symbol run=term(p->rec,pair(ctx_lift(p->seed),b),sf_rebase(p->body)),
  allbody=ctx_comp(p->row,ctx_keep(context.Tail)),
  all=quant_all_implies(set_in(context.Bvar0,ctx_lift(unary(p->succ,b))),allbody),predicate=eq_value(p0(run),all);
 NumericSummary*saved=sf_numeric_summary_active;sf_numeric_summary_active=p;
 Theorem universal=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(base)),ns_prefix_step,p->norm);
 sf_numeric_summary_active=saved;
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,universal),Y);
 Symbol formula=term(boolean.Impl,unary(p->nat,Y),eq_value(p0(ns_run(p,Y)),ns_all(p,unary(p->succ,Y))));
 return proof_equation(logic_close(fol_align_conclusion(at,formula)));
}
static Theorem ns_sorted_summary_derive(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();NumericSummary p={.s=s};
 p.rec=require_natural_recursion(s);p.at=four_color_structure_require(s,SC_AT);p.join=four_color_summary_require(s,GS_JOIN);
 p.leaf=four_color_numeric_range_require(s,NR_LEAF);p.nat=require_natural(s);p.norm=require_to_nat(s);
 p.su=require_natural_successor(s);p.succ=require_successor(s);p.sub=four_color_structure_require(s,SC_SUB);
 p.lt=four_color_structure_require(s,SC_LT);p.len=require_list_length(s);p.fold=four_color_summary_require(s,GS_FOLD);
 p.sorted=four_color_numeric_sorted_require(s);p.model=four_color_summary_model(s,OK_NAT);
 p.endpoints=four_color_summary_endpoint_law(s);
 p.subtract=four_color_structural_law(s,"subtract-successors",term(p.sub,unary(p.su,X),unary(p.su,Y)),term(p.sub,unary(p.norm,X),unary(p.norm,Y)));
 p.subtract_zero=four_color_structural_law(s,"subtract-zero",term(p.sub,X,boolean.False),unary(p.norm,X));
 p.successor_nonzero=four_color_structural_law(s,"eq-successor-zero",eq_value(unary(p.su,X),boolean.False),boolean.False);
 (void)sf_law(s,"nat-weak-induction",false,X,Y);(void)sf_law(s,"nat-recursion-zero",false,X,Y);
 (void)sf_law(s,"nat-recursion-successor",false,X,Y);(void)sf_law(s,"successor-membership",false,X,Y);
 (void)sf_law(s,"nat-predecessor",false,X,Y);(void)sf_law(s,"to-nat-identity",true,X,Y);
 FolOperator ops[]={{p.rec,2,2},{p.at,0,2},{p.join,2,2},{p.nat,0,1},{p.norm,0,1},
  {p.su,0,1},{p.succ,0,1},{p.sub,0,2},{p.lt,0,2},{p.len,0,1}};
 FolFold folds[10];fol_operators_begin(folds,10,ops);
 Theorem definition=opened(p.sorted,X,X),fold=opened(p.fold,X,p.model);
 ThmBody all=view(get_thm(definition)->f,quantifiers.AllImpl),choice=view(get_thm(fold)->f,conditional.Ite),branches=view(choice.y,boolean.Pair),
  run=view(branches.y,p.rec),args=view(run.x,boolean.Pair);
 p.row=all.y;p.seed=args.x;p.body=run.y;
 Symbol formula=term(boolean.Impl,unary(p.nat,Y),eq_value(p0(ns_run(&p,Y)),ns_all(&p,unary(p.succ,Y))));
 Theorem prefix=lemma_require("lemma.fourcolor.summary.numeric-prefix.v1",(ThmBody){boolean.True,formula,X,Y},ns_prefix_build,&p);
 Symbol z=boolean.False,size=unary(p.len,X),empty=eq_value(size,z),nonempty=unary(boolean.Not,empty),
  summary=unary(four_color_sorted_summary_require(s,NS_SUMMARY),X),flag=p0(summary);
 Theorem summaryview=sf_chain(opened(four_color_sorted_summary_require(s,NS_SUMMARY),X,X),fold);
 SeededCount count=sf_count(s,size,logic_from_truth(nonempty,list_truth(s,"list-length-natural",X,Y)),logic_assume(nonempty));
 Theorem raw=sf_use(proof_equation(proof_template_instantiate(prefix,X,args.y)),count.natural);
 Theorem end=sf_eq_chain(logic_eq_symmetry(sf_successor(s,args.y,count.natural)),count.step);
 Symbol b=context.Bvar0,allbody=quant_all_implies(set_in(b,ctx_lift(b)),sf_rebase(p.row));
 raw=sf_eq_chain(raw,fol_object_congruence(end,allbody));
 raw=sf_eq_chain(raw,sf_under(nonempty,proof_symm(definition)));
 Theorem value=sf_eq_chain(sf_under(nonempty,summaryview),sf_select_no(logic_assume(nonempty),empty,branches.x,branches.y));
 value=sf_eq_chain(fol_object_congruence(value,p0(b)),raw);
 Theorem rhsequality=sf_chain(ite_boolean_or(empty,flag),proof_congruence(boolean.Or,proof_symm(logic_proposition(empty)),proof_refl(flag)));
 rhsequality=sf_chain(rhsequality,fol_equal(get_thm(rhsequality)->f,rhs));
 Theorem no=sf_eq_chain(sf_select_no(logic_assume(nonempty),empty,boolean.True,flag),value);
 no=sf_eq_chain(sf_under(nonempty,proof_symm(rhsequality)),no);no=logic_eq_symmetry(no);
 // Empty lists satisfy the bounded universal, without inspecting any entry.
 Theorem yes=sf_under(empty,definition);
 yes=sf_eq_chain(yes,fol_object_congruence(logic_assume(empty),allbody));
 yes=sf_eq_chain(yes,sf_under(empty,proof_equation(set_all_empty(p.row))));
 Theorem right=sf_eq_chain(sf_selected(logic_assume(empty),boolean.True,flag),sf_under(empty,proof_refl(boolean.True)));
 right=sf_eq_chain(sf_under(empty,proof_symm(rhsequality)),right);
 yes=sf_eq_chain(yes,logic_eq_symmetry(right));
 yes=fol_align_conclusion(yes,eq_value(lhs,rhs));no=fol_align_conclusion(no,eq_value(lhs,rhs));
 Theorem result=logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(empty))),
  logic_weaken(both(boolean.True,empty),yes),logic_weaken(both(boolean.True,nonempty),no));
 result=sf_exact(logic_close(result));fol_operators_end(folds,10);
 return theory_scratch_return(mark,result);
}

static Theorem ns_sorted_summary_build(void*data){
 SummaryRequest*r=data;return ns_sorted_summary_derive(r->s,r->lhs,r->rhs);
}
Theorem four_color_numeric_sorted_summary(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();
 Symbol sorted=four_color_numeric_sorted_require(s),summary=four_color_sorted_summary_require(s,NS_SUMMARY),len=require_list_length(s);
 fol_prove_unary(sorted);fol_prove_unary(summary);fol_prove_unary(len);
 SummaryRequest r={s,unary(sorted,X),term(boolean.Or,eq_value(unary(len,X),boolean.False),p0(unary(summary,X)))};
 Theorem t=lemma_require("lemma.fourcolor.summary.numeric-sorted.v1",(ThmBody){r.lhs,r.rhs,X,Y},ns_sorted_summary_build,&r);
 t=sf_chain(fol_equal(lhs,r.lhs),t);t=sf_chain(t,fol_equal(r.rhs,rhs));
 return theory_scratch_return(mark,t);
}

/* Couple the two raw recurrences. Successful adjacent prefixes have the same
 * range and ordered endpoints. The only order argument at a step is
 * (a=b or a<b) and b<c implies a<c; no extrema scan or integer arithmetic. */
typedef struct {
 DefinitionState*s;Symbol rec,at,leaf,rjoin,sjoin,lt,nat,norm,succ,su,len,range,summary,model;
 Symbol rseed,rbody,sseed,sbody;
} SummaryRange;
static SummaryRange *sr_active;
static Symbol sr_run(SummaryRange*p,bool sorted,Symbol n){
 return term(p->rec,pair(sorted?p->sseed:p->rseed,n),sorted?p->sbody:p->rbody);
}
static Symbol sr_weak(Symbol lt,Symbol a,Symbol b){return term(boolean.Or,eq_value(a,b),term(lt,a,b));}
static Symbol sr_claim(SummaryRange*p,Symbol r,Symbol a){
 return term(boolean.Impl,eq_value(p0(a),boolean.True),both(eq_value(r,a),sr_weak(p->lt,p0(p1(a)),p1(p1(a)))));
}
static Theorem sr_true(Theorem fact){
 Symbol g=get_thm(fact)->x,c=get_thm(fact)->y;
 Theorem forward=logic_curry(logic_from_truth(both(g,c),proof_refl(boolean.True)));
 Theorem backward=logic_curry(logic_weaken(both(g,boolean.True),fact));
 return logic_equivalence(forward,backward);
}
/* Extract an exact True conjunct from an exact True conjunction. This is
 * Boolean algebra and needs no pre-existing roundedness of either child. */
static Theorem sr_conjunct_true(Theorem equality,Symbol child){
 Symbol g=get_thm(equality)->x,whole=view(get_thm(equality)->y,equality_axioms.Eq).x;
 Theorem meet=bool_implies_meet(logic_extract(whole,child));
 Theorem moved=fol_object_congruence(equality,both(context.Bvar0,ctx_lift(child)));
 Theorem identity=boolean_equation(both(boolean.True,child),child,1,&child);
 Theorem out=sf_under(g,proof_symm(identity));
 out=sf_eq_chain(out,logic_eq_symmetry(moved));out=sf_eq_chain(out,sf_under(g,meet));
 return sf_eq_chain(out,equality);
}
static Theorem sr_weak_step(SummaryRange*p,Symbol a,Symbol b,Symbol c,Theorem weak,Theorem next){
 Symbol g=get_thm(weak)->x,e=eq_value(a,b),ab=term(p->lt,a,b),ac=term(p->lt,a,c),
  equal_guard=both(g,e),less_guard=both(g,ab);
 Theorem replace=fol_object_congruence(logic_eq_symmetry(logic_extract(equal_guard,e)),term(p->lt,context.Bvar0,ctx_lift(c)));
 Theorem equal=logic_eq_rewrite(logic_weaken(equal_guard,next),replace);
 Theorem trans=four_color_natural_order_rule(p->s,p->lt,pair(a,pair(b,c)),true);
 Theorem less=sf_use(trans,bool_implications_conjoin(logic_extract(less_guard,ab),logic_weaken(less_guard,next)));
 equal=fol_align_conclusion(equal,ac);less=fol_align_conclusion(less,ac);
 return logic_or_cases(weak,equal,less);
}
static Theorem sr_step_value(SummaryRange*p,bool sorted,Symbol n,Theorem number){
 Symbol seed=sorted?p->sseed:p->rseed,body=sorted?p->sbody:p->rbody,g=get_thm(number)->x;
 Theorem step=sf_use(sf_law(p->s,"nat-recursion-successor",false,pair(seed,n),body),number);
 ThmBody eq=view(get_thm(step)->y,equality_axioms.Eq),call=view(eq.y,context.Let);
 FolOperator leafop={p->leaf,0,1};FolFold fold;fol_operators_begin(&fold,1,&leafop);
 step=sf_eq_chain(step,sf_under(g,fol_value(call.x,call.y)));fol_operators_end(&fold,1);
 return step;
}
static Theorem sr_prefix_step(Symbol n,Theorem number,Theorem hypothesis){
 SummaryRange*p=sr_active;Symbol sn=unary(p->succ,n),old=sr_run(p,true,n),
  next=sr_run(p,true,sn),rn=sr_run(p,false,n),good=eq_value(p0(next),boolean.True),g=both(get_thm(number)->x,good);
 number=logic_weaken(g,number);
 Theorem a=sr_step_value(p,true,n,number),r=sr_step_value(p,false,n,number);
 Symbol item=term(p->at,X,unary(p->su,n)),v=unary(p->norm,item),lf=eq_value(item,v),
  lo=p0(p1(old)),hi=p1(p1(old)),cmp=term(p->lt,hi,v),
  flags=both(p0(old),both(lf,cmp)),joined=pair(flags,pair(lo,v));
 ThmBody av=view(get_thm(a)->y,equality_axioms.Eq),aj=view(av.y,p->sjoin);
 Theorem ajoin=opened(p->sjoin,aj.x,aj.y);
 ajoin=sf_chain(ajoin,fol_equal(get_thm(ajoin)->f,joined));
 a=sf_eq_chain(a,sf_under(g,ajoin));
 Theorem observed=fol_object_congruence(a,p0(context.Bvar0));
 observed=fol_align_conclusion(observed,eq_value(p0(next),flags));
 Theorem flags_true=sf_eq_chain(logic_eq_symmetry(observed),logic_extract(g,good));
 Theorem facts=logic_eq_rewrite(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(flags_true));
 Theorem oldgood=sr_conjunct_true(flags_true,p0(old)),tail=logic_and_right(facts),larger=logic_and_right(tail);
 
 hypothesis=fol_align_conclusion(hypothesis,sr_claim(p,rn,old));
 
 Theorem ih=logic_apply(logic_weaken(g,hypothesis),oldgood);
 ih=fol_align_conclusion(ih,both(eq_value(rn,old),sr_weak(p->lt,lo,hi)));
 Theorem ordered=sr_weak_step(p,lo,hi,v,logic_and_right(ih),larger);
 // The range update agrees with the adjacent update under this boundary test.
 ThmBody rv=view(get_thm(r)->y,equality_axioms.Eq),rj=view(rv.y,p->rjoin);
 r=sf_eq_chain(r,fol_object_congruence(logic_and_left(ih),term(p->rjoin,context.Bvar0,ctx_lift(rj.y))));
 Symbol lowselect=ite(term(p->lt,lo,v),lo,v),highselect=ite(cmp,v,hi),f=both(p0(old),lf),
  raw=pair(f,pair(lowselect,highselect));
 Theorem rjoin=opened(p->rjoin,old,rj.y);rjoin=sf_chain(rjoin,fol_equal(get_thm(rjoin)->f,raw));
 r=sf_eq_chain(r,sf_under(g,rjoin));
 Theorem low=sf_selected(ordered,lo,v),high=sf_selected(larger,v,hi);
 r=sf_eq_chain(r,fol_object_congruence(low,pair(ctx_lift(f),pair(context.Bvar0,ctx_lift(highselect)))));
 r=sf_eq_chain(r,fol_object_congruence(high,pair(ctx_lift(f),pair(ctx_lift(lo),context.Bvar0))));
 // The comparison is rounded, so its truth removes it from the stored flag.
 Theorem clean=fol_object_congruence(sr_true(larger),pair(both(ctx_lift(p0(old)),both(ctx_lift(lf),context.Bvar0)),ctx_lift(pair(lo,v))));
 Symbol atoms[]={p0(old),lf};
 Theorem flag=boolean_equation(both(p0(old),both(lf,boolean.True)),f,2,atoms);
 clean=sf_eq_chain(clean,sf_under(g,proof_congruence(boolean.Pair,flag,proof_refl(pair(lo,v)))));
 Theorem exact=sf_eq_chain(r,logic_eq_symmetry(sf_eq_chain(a,clean)));
 // Retain the ordered-endpoint invariant for the next extension.
 Theorem weak=logic_or_intro(ordered,eq_value(lo,v),true);
 Theorem bounds=fol_object_congruence(a,sr_weak(p->lt,p0(p1(context.Bvar0)),p1(p1(context.Bvar0))));
 bounds=fol_align_conclusion(bounds,eq_value(sr_weak(p->lt,p0(p1(next)),p1(p1(next))),sr_weak(p->lt,lo,v)));
 weak=logic_eq_rewrite(weak,logic_eq_symmetry(bounds));
 return logic_curry(bool_implications_conjoin(exact,weak));
}
static Theorem sr_prefix_build(void*data){
 SummaryRange*p=data;DefinitionState*s=p->s;Symbol z=boolean.False,b=context.Bvar0;
 Theorem rz=sf_exact(sf_law(s,"nat-recursion-zero",false,p->rseed,p->rbody)),
  sz=sf_exact(sf_law(s,"nat-recursion-zero",false,p->sseed,p->sbody));
 
 Theorem same=sf_chain(rz,fol_equal(p->rseed,p->sseed));same=sf_chain(same,proof_symm(sz));
 Symbol a=sr_run(p,true,z),g=eq_value(p0(a),boolean.True),item=term(p->at,X,z),v=unary(p->norm,item);
 Theorem lo=proof_diagonal_congruence(boolean.P0,proof_diagonal_congruence(boolean.P1,sz)),
  hi=proof_diagonal_congruence(boolean.P1,proof_diagonal_congruence(boolean.P1,sz));
 lo=sf_chain(lo,fol_equal(get_thm(lo)->f,v));hi=sf_chain(hi,fol_equal(get_thm(hi)->f,v));
 Theorem diagonal=sf_chain(lo,proof_symm(hi));
 Theorem weak=logic_or_intro(sf_under(g,diagonal),term(p->lt,p0(p1(a)),p1(p1(a))),false);
 Theorem base=bool_implications_conjoin(sf_under(g,same),weak);
 Symbol rb=term(p->rec,pair(ctx_lift(p->rseed),b),sf_rebase(p->rbody)),
  sb=term(p->rec,pair(ctx_lift(p->sseed),b),sf_rebase(p->sbody)),predicate=sr_claim(p,rb,sb);
 SummaryRange*saved=sr_active;sr_active=p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(base),sr_prefix_step,p->norm);sr_active=saved;
 Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),Y);
 Symbol formula=term(boolean.Impl,unary(p->nat,Y),sr_claim(p,sr_run(p,false,Y),sr_run(p,true,Y)));
 return proof_equation(logic_close(fol_align_conclusion(result,formula)));
}
Theorem four_color_range_from_sorted(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();SummaryRange p={.s=s};
 p.rec=require_natural_recursion(s);p.at=four_color_structure_require(s,SC_AT);p.leaf=four_color_numeric_range_require(s,NR_LEAF);
 p.rjoin=four_color_numeric_range_require(s,NR_JOIN);p.sjoin=four_color_summary_require(s,GS_JOIN);
 p.lt=four_color_structure_require(s,SC_LT);p.nat=require_natural(s);p.norm=require_to_nat(s);p.succ=require_successor(s);
 p.su=require_natural_successor(s);p.len=require_list_length(s);p.range=four_color_numeric_range_require(s,NR_RANGE);
 p.summary=four_color_sorted_summary_require(s,NS_SUMMARY);p.model=four_color_summary_model(s,OK_NAT);
 (void)sf_law(s,"nat-recursion-zero",false,X,Y);(void)sf_law(s,"nat-recursion-successor",false,X,Y);
 (void)sf_law(s,"nat-weak-induction",false,X,Y);(void)sf_law(s,"nat-predecessor",false,X,Y);
 (void)sf_law(s,"to-nat-identity",true,X,Y);
 (void)four_color_natural_order_rule(s,p.lt,X,true);
 Symbol sorted=unary(four_color_numeric_sorted_require(s),X),empty_size=eq_value(unary(p.len,X),boolean.False);
 Theorem sorted_law=four_color_numeric_sorted_summary(s,sorted,term(boolean.Or,empty_size,p0(unary(p.summary,X))));
 FolOperator ops[]={{p.rec,2,2},{p.at,0,2},{p.rjoin,0,2},{p.sjoin,2,2},{p.lt,0,2},{p.nat,0,1},
  {p.norm,0,1},{p.succ,0,1},{p.su,0,1},{p.len,0,1},{four_color_structure_require(s,SC_SUB),0,2}};
 FolFold folds[11];fol_operators_begin(folds,11,ops);
 Theorem rv=opened(p.range,X,X),sv=sf_chain(opened(p.summary,X,X),opened(four_color_summary_require(s,GS_FOLD),X,p.model));
 ThmBody ri=view(get_thm(rv)->f,conditional.Ite),si=view(get_thm(sv)->f,conditional.Ite),
  rp=view(ri.y,boolean.Pair),sp=view(si.y,boolean.Pair),rr=view(rp.y,p.rec),ss=view(sp.y,p.rec),
  ra=view(rr.x,boolean.Pair),sa=view(ss.x,boolean.Pair);
 p.rseed=ra.x;p.rbody=rr.y;p.sseed=sa.x;p.sbody=ss.y;
 Symbol formula=term(boolean.Impl,unary(p.nat,Y),sr_claim(&p,sr_run(&p,false,Y),sr_run(&p,true,Y)));
 Theorem prefix=lemma_require("lemma.fourcolor.summary.range-prefix.v1",(ThmBody){boolean.True,formula,X,Y},sr_prefix_build,&p);
 Symbol summary=unary(p.summary,X),g=p0(summary),empty=si.x,nonempty=unary(boolean.Not,empty),rawflag=p0(sp.y);
 Theorem flag=proof_diagonal_congruence(boolean.P0,sv);
 flag=sf_chain(flag,fol_ite_argument(boolean.P0,empty,sp.x,sp.y,sp.x,false));
 flag=sf_chain(flag,ite_rewrite(proof_refl(empty),fol_equal(p0(sp.x),boolean.False),proof_refl(rawflag)));
 flag=sf_chain(flag,proof_symm(ite_swap(empty,rawflag,boolean.False)));
 flag=sf_chain(flag,ite_boolean_and(nonempty,rawflag));
 flag=sf_chain(flag,proof_congruence(boolean.And,proof_symm(logic_proposition(nonempty)),proof_refl(rawflag)));
 Theorem facts=logic_rewrite(logic_assume(g),flag),nonzero=logic_and_left(facts);
 SeededCount count=sf_count(s,unary(p.len,X),logic_from_truth(g,list_truth(s,"list-length-natural",X,Y)),nonzero);
 Theorem result=sf_use(proof_equation(proof_template_instantiate(prefix,X,sa.y)),count.natural);
 // The existing characterization makes this concrete numeric flag a
 // proposition. Do not unfold recursion merely to establish roundedness.
 Theorem negative=sr_true(nonzero);
 Theorem empty_false=fol_object_congruence(negative,unary(boolean.Not,context.Bvar0));
 Theorem involution=proof_equation(proof_instantiate(boolean.involution,empty,Y));
 empty_false=sf_eq_chain(sf_under(g,involution),empty_false);
 empty_false=sf_eq_chain(empty_false,sf_under(g,bool_evaluate(unary(boolean.Not,boolean.True))));
 Theorem sorted_flag=sf_under(g,sorted_law);
 sorted_flag=sf_eq_chain(sorted_flag,fol_object_congruence(empty_false,term(boolean.Or,context.Bvar0,ctx_lift(g))));
 Symbol atom=g;sorted_flag=sf_eq_chain(sorted_flag,sf_under(g,boolean_equation(term(boolean.Or,boolean.False,g),g,1,&atom)));
 Theorem sorted_truth=logic_eq_rewrite(logic_assume(g),logic_eq_symmetry(sorted_flag));
 Theorem good=sf_eq_chain(logic_eq_symmetry(sorted_flag),sr_true(sorted_truth));
 Theorem raw_eq=sf_eq_chain(sf_under(g,sv),sf_select_no(nonzero,empty,sp.x,sp.y));
 raw_eq=fol_object_congruence(raw_eq,p0(context.Bvar0));
 good=sf_eq_chain(logic_eq_symmetry(raw_eq),good);
 result=logic_and_left(logic_apply(result,good));
 Theorem rvalue=sf_eq_chain(sf_under(g,rv),sf_select_no(nonzero,empty,rp.x,rp.y)),
  svalue=sf_eq_chain(sf_under(g,sv),sf_select_no(nonzero,empty,sp.x,sp.y));
 result=sf_eq_chain(rvalue,result);result=sf_eq_chain(result,logic_eq_symmetry(svalue));
 result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(result))));
 result=sf_chain(fol_equal(lhs,get_thm(result)->out),result);result=sf_chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,11);return theory_scratch_return(mark,result);
}

static FourColorSummaryPrefix seeded_prefix_view(DefinitionState*s,Symbol word,Symbol model,Theorem nonempty,bool numeric){
 Symbol g=get_thm(nonempty)->x,size=unary(require_list_length(s),word),fold=numeric?four_color_numeric_range_require(s,NR_RANGE):four_color_summary_require(s,GS_FOLD);
 Theorem opened_fold=opened(fold,word,numeric?word:model);
 ThmBody choice=view(get_thm(opened_fold)->f,conditional.Ite),branches=view(choice.y,boolean.Pair),
  run=view(branches.y,require_natural_recursion(s)),args=view(run.x,boolean.Pair);
 SeededCount count=sf_count(s,size,logic_from_truth(g,list_truth(s,"list-length-natural",word,Y)),nonempty);
 FourColorSummaryPrefix out={.raw=branches.y,.count=args.y,.natural=count.natural};
 out.successor_length=sf_eq_chain(logic_eq_symmetry(sf_successor(s,args.y,count.natural)),count.step);
 out.value=sf_eq_chain(sf_under(g,opened_fold),sf_select_no(nonempty,choice.x,branches.x,branches.y));
 return out;
}

FourColorSummaryPrefix four_color_summary_prefix_view(DefinitionState*s,Symbol word,Symbol model,Theorem nonempty){
 return seeded_prefix_view(s,word,model,nonempty,false);
}
FourColorSummaryPrefix four_color_range_prefix_view(DefinitionState*s,Symbol word,Theorem nonempty){
 return seeded_prefix_view(s,word,Y,nonempty,true);
}
