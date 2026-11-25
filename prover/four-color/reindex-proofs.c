#include "internal.h"
#include "structural-laws.h"
#include "definitions/four-color/structure.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/four-color/ordered-trees.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/ite-rewrite.h"

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol rebase(Symbol a){return ctx_comp(a,ctx_keep(context.Tail));}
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
static Theorem apply(Theorem rule,Theorem fact){return logic_apply(rule,fol_align_conclusion(fact,view(get_thm(rule)->y,boolean.Impl).x));}
static Theorem use(Theorem rule,Theorem fact){return apply(logic_from_truth(get_thm(fact)->x,proof_equation(rule)),fact);}
static Theorem rewrite(Theorem fact,Theorem eq){return logic_eq_rewrite(fol_align_conclusion(fact,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem law(DefinitionState*s,const char*name,unsigned family,Symbol a,Symbol b){
 const DefinitionChallenge*c=family==2?cardinal_challenge(name):family?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=family==2?require_cardinal_theorem(s,c):family?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 return proof_equation(proof_template_instantiate(chain(t,opened(definition_require(s,&c->recipe),X,Y)),a,b));
}
typedef struct {
 DefinitionState*s;Symbol scan,row,check,at,lt,len,norm,nat,su,succ,rec;Theorem zero,step,prefix;
} Reindex;
static Reindex *active;
static Symbol row_value(Reindex*p,Symbol i,Symbol d){
 Symbol original=p0(d),sorted=p0(p1(d)),perm=p0(p1(p1(d))),inv=p1(p1(p1(d))),j=term(p->at,perm,i);
 return both(set_in(j,unary(p->norm,unary(p->len,original))),both(eq_value(term(p->at,inv,j),i),eq_value(term(p->at,sorted,i),term(p->at,original,j))));
}
static Symbol all_rows(Reindex*p,Symbol n,Symbol d){return quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),row_value(p,context.Bvar0,ctx_lift(d)));}
static Theorem row_view(Reindex*p,Symbol n,Symbol d){
 Theorem t=opened(p->row,n,d);ThmBody a=view(get_thm(t)->f,boolean.And),less=view(a.x,p->lt);
 t=chain(t,proof_congruence(boolean.And,opened(p->lt,less.x,less.y),proof_refl(a.y)));
 return chain(t,fol_equal(get_thm(t)->f,row_value(p,n,d)));
}
static Theorem successor(Reindex*p,Symbol n,Theorem number){
 Theorem normal=use(law(p->s,"to-nat-identity",1,n,Y),number);
 return eqchain(under(get_thm(number)->x,opened(p->su,n,n)),fol_object_congruence(normal,unary(p->succ,context.Bvar0)));
}
static Theorem prefix_step(Symbol n,Theorem number,Theorem hypothesis){
 Reindex*p=active;Symbol g=get_thm(number)->x,b=context.Bvar0,r=term(p->row,n,Y);
 Theorem t=logic_eq_symmetry(fol_object_congruence(successor(p,n,number),term(p->scan,b,ctx_lift(Y))));
 t=eqchain(t,under(g,proof_equation(proof_template_instantiate(p->step,n,Y))));
 Theorem normal=use(law(p->s,"to-nat-identity",1,n,Y),number);
 t=eqchain(t,fol_object_congruence(normal,both(term(p->scan,b,ctx_lift(Y)),term(p->row,b,ctx_lift(Y)))));
 hypothesis=fol_align_conclusion(hypothesis,eq_value(term(p->scan,n,Y),all_rows(p,n,Y)));
 t=eqchain(t,logic_eq_argument(boolean.And,hypothesis,r,false));
 t=eqchain(t,under(g,proof_congruence(boolean.And,proof_refl(all_rows(p,n,Y)),row_view(p,n,Y))));
 Symbol body=row_value(p,b,ctx_lift(Y));
 Theorem quant=proof_congruence(quantifiers.AllImpl,proof_congruence(sets.In,proof_refl(b),proof_diagonal_congruence(context.Lift,opened(p->succ,n,n))),proof_refl(body));
 quant=chain(quant,set_all_insert(n,n,body));
 Theorem evaluated=chain(ite_round_definition(ctx_let(n,body)),fol_evaluate(n,body));
 quant=chain(quant,proof_congruence(boolean.And,proof_refl(all_rows(p,n,Y)),evaluated));
 return eqchain(t,under(g,proof_symm(quant)));
}
static Theorem prefix_build(void*data){
 Reindex*p=data;Symbol body=row_value(p,context.Bvar0,ctx_lift(Y));
 Theorem base=chain(proof_equation(proof_template_instantiate(p->zero,X,Y)),proof_symm(proof_equation(set_all_empty(body))));
 Symbol b=context.Bvar0,d=ctx_lift(Y),predicate=eq_value(term(p->scan,b,d),all_rows(p,b,d));
 Reindex*saved=active;active=p;
 Theorem all=arithmetic_natural_induction(p->s,predicate,proof_equation(eq_introduce(base)),prefix_step,p->norm);active=saved;
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,all),X);
 return logic_close(fol_align_conclusion(at,term(boolean.Impl,unary(p->nat,X),eq_value(term(p->scan,X,Y),all_rows(p,X,Y)))));
}
static Reindex prepare(DefinitionState*s){
 Reindex p={.s=s,.scan=four_color_sorted_view_require(s,SV_ALL),.row=four_color_sorted_view_require(s,SV_ROW),.check=four_color_sorted_view_require(s,SV_CHECK),
  .at=four_color_structure_require(s,SC_AT),.lt=four_color_structure_require(s,SC_LT),.len=require_list_length(s),.norm=require_to_nat(s),.nat=require_natural(s),
  .su=require_natural_successor(s),.succ=require_successor(s),.rec=require_natural_recursion(s)};
 (void)law(s,"nat-weak-induction",0,X,Y);(void)law(s,"to-nat-identity",1,X,Y);
 p.zero=four_color_structural_law(s,"sorted-view-zero",term(p.scan,boolean.False,Y),boolean.True);
 Symbol n=unary(p.norm,X);
 p.step=four_color_structural_law(s,"sorted-view-step",term(p.scan,unary(p.su,X),Y),both(term(p.scan,n,Y),term(p.row,n,Y)));
 return p;
}
static Symbol permutation_body(Reindex*p,Symbol d){return term(p->at,ctx_lift(p0(p1(p1(d)))),context.Bvar0);}
static Symbol permutation_graph(Reindex*p,Symbol d){return fun_graph(p->s,unary(p->len,p0(d)),permutation_body(p,d));}
static Theorem prefix_at(Reindex*p,Symbol n,Symbol d,Theorem number){return use(proof_equation(proof_template_instantiate(p->prefix,n,d)),number);}
static Theorem checked_parts(Reindex*p,Symbol d){
 Symbol n=unary(p->len,p0(d)),g=unary(p->check,d);
 Theorem count=logic_from_truth(boolean.True,list_truth(p->s,"list-length-natural",p0(d),Y));
 Theorem scan=exact(logic_close(prefix_at(p,n,d,count)));
 Theorem t=opened(p->check,d,d);ThmBody a=view(get_thm(t)->f,boolean.And),b=view(a.y,boolean.And),c=view(b.y,boolean.And);
 t=chain(t,proof_congruence(boolean.And,proof_refl(a.x),proof_congruence(boolean.And,proof_refl(b.x),proof_congruence(boolean.And,proof_refl(c.x),scan))));
 return logic_rewrite(logic_assume(g),t);
}
static Theorem rows_at(Reindex*p,Theorem rows,Symbol d,Symbol i,Theorem member){
 Theorem t=apply(fol_all_eliminate(rows,i),member);
 return fol_align_conclusion(t,row_value(p,i,d));
}
static Symbol model_formula(Reindex*p,Symbol d){
 Symbol n=unary(p->len,p0(d)),f=permutation_graph(p,d);
 return term(boolean.Impl,unary(p->check,d),both(fun_injective(f),both(eq_value(fun_domain(f),n),eq_value(fun_image(f),n))));
}
static Theorem model_build(void*data){
 Reindex*p=data;DefinitionState*s=p->s;Symbol n=unary(p->len,p0(X)),f=permutation_graph(p,X),body=permutation_body(p,X),g=unary(p->check,X);
 Theorem parts=checked_parts(p,X),rows=logic_and_right(logic_and_right(logic_and_right(parts)));
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",p0(X),Y));
 Theorem normal=use(law(s,"to-nat-identity",1,n,Y),number);
 Symbol all=fun_graph_injectivity_predicate(n,body),w=fol_witness(all,false),a=p0(w),b=p1(w);
 ThmBody outer=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl),inner=view(outer.y,boolean.Impl);
 Symbol h=both(both(g,outer.x),inner.x);
 Theorem members=logic_extract(h,outer.x),first=rows_at(p,logic_weaken(h,rows),X,a,logic_and_left(members)),second=rows_at(p,logic_weaken(h,rows),X,b,logic_and_right(members));
 Theorem ia=logic_and_left(logic_and_right(first)),ib=logic_and_left(logic_and_right(second));
 Symbol inv=p1(p1(p1(X)));
 Theorem changed=fol_object_congruence(logic_extract(h,inner.x),term(p->at,ctx_lift(inv),context.Bvar0));
 Theorem equal=eqchain(logic_eq_symmetry(ia),changed);equal=eqchain(equal,ib);
 Theorem injective=use(proof_equation(fun_graph_injective(s,n,body)),fol_all_intro(all,logic_curry(logic_curry(equal))));
 Theorem dom=logic_from_truth(g,proof_equation(fun_graph_domain(s,n,body)));
 // The actual mapped values are bounded indices. A left inverse plus this
 // finite endomorphism domain makes surjectivity a library consequence.
 Symbol bounded=quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),set_in(ctx_let(context.Bvar0,rebase(body)),ctx_lift(n)));
 w=fol_witness(bounded,false);h=both(g,set_in(w,n));
 Theorem row=rows_at(p,logic_weaken(h,rows),X,w,logic_extract(h,set_in(w,n)));
 Theorem bound=rewrite(logic_and_left(row),logic_eq_argument(sets.In,logic_weaken(h,normal),term(p->at,p0(p1(p1(X))),w),true));
 Theorem sub=use(proof_equation(fun_graph_range_subset(s,n,body,n)),fol_all_intro(bounded,logic_curry(bound)));
 Theorem card=use(cardinal_natural_value(s,n),number);
 Theorem finite=rewrite(number,fol_object_congruence(logic_eq_symmetry(card),unary(p->nat,context.Bvar0)));
 finite=rewrite(finite,fol_object_congruence(logic_eq_symmetry(dom),unary(p->nat,unary(require_cardinality(s),context.Bvar0))));
 sub=rewrite(sub,fol_object_congruence(logic_eq_symmetry(dom),set_subset(ctx_lift(fun_image(f)),context.Bvar0)));
 Theorem onto=use(law(s,"finite-injective-endomorphism",2,f,Y),bool_implications_conjoin(finite,bool_implications_conjoin(injective,sub)));
 onto=eqchain(onto,dom);
 Theorem result=proof_equation(bool_implications_conjoin(injective,bool_implications_conjoin(dom,onto)));
 return chain(result,fol_equal(get_thm(result)->f,model_formula(p,X)));
}
static Symbol observation(Reindex*p,Symbol value,Symbol other,bool intersection){
 return intersection?unary(boolean.Not,term(four_color_list_absent_require(p->s),other,value)):eq_value(value,other);
}
static Symbol filter_body(Reindex*p,Symbol word,Symbol other,bool intersection){
 return observation(p,term(p->at,ctx_lift(word),context.Bvar0),ctx_lift(other),intersection);
}
typedef struct {Reindex*p;bool intersection;} CountRequest;
static Theorem count_cardinal_build(void*data){
 CountRequest*r=data;Reindex*p=r->p;bool inter=r->intersection;Symbol scan=four_color_structure_require(p->s,inter?SC_INTER:SC_COUNT),
  row=four_color_structure_require(p->s,inter?SC_INTER_ROW:SC_COUNT_ROW),n=unary(p->norm,X),predicate=filter_body(p,p0(Y),p1(Y),inter);
 Theorem cardinal=exact(law(p->s,"natural-filter-count",2,X,predicate)),def=opened(scan,n,Y);
 FolFold raw,absent;fol_unfold_begin(&raw,row);
 if(inter)fol_unfold_begin(&absent,four_color_list_absent_require(p->s));
 Theorem eq=chain(def,fol_equal(get_thm(def)->f,get_thm(cardinal)->f));eq=chain(eq,proof_symm(cardinal));
 if(inter)fol_fold_end(&absent);
 fol_fold_end(&raw);return eq;
}
static Theorem count_cardinal(Reindex*p,Symbol n,Symbol word,Symbol other,bool inter,Theorem number){
 Symbol scan=four_color_structure_require(p->s,inter?SC_INTER:SC_COUNT),nn=unary(p->norm,X),predicate=filter_body(p,p0(Y),p1(Y),inter),
  lhs=term(scan,nn,Y),rhs=unary(require_cardinality(p->s),set_select(nn,predicate));
 CountRequest request={p,inter};
 Theorem t=lemma_require(inter?"lemma.fourcolor.reindex.intersection-cardinality.v1":"lemma.fourcolor.reindex.count-cardinality.v1",(ThmBody){lhs,rhs,X,Y},count_cardinal_build,&request);
 t=proof_equation(proof_template_instantiate(t,n,pair(word,other)));
 Symbol g=get_thm(number)->x,body=filter_body(p,word,other,inter),b=context.Bvar0;
 Theorem norm=use(law(p->s,"to-nat-identity",1,n,Y),number);
 Theorem left=fol_object_congruence(norm,term(scan,b,ctx_lift(pair(word,other)))),
  right=fol_object_congruence(norm,unary(require_cardinality(p->s),set_select(b,rebase(body))));
 return eqchain(eqchain(logic_eq_symmetry(left),under(g,t)),right);
}
/* The predicate-filter transport is common to occurrence and intersection
 * counters. Only the Boolean observation at a value changes. */
static Theorem filters_equal(Reindex*p,Symbol d,Symbol other,bool inter,Theorem rows){
 Symbol g=get_thm(rows)->x,n=unary(p->len,p0(d)),f=permutation_graph(p,d),map=permutation_body(p,d),
  original=filter_body(p,p0(d),other,inter),sorted=filter_body(p,p0(p1(d)),other,inter),
  pulled=ctx_let(fun_apply(ctx_lift(f),context.Bvar0),rebase(original)),a=set_select(n,pulled),b=set_select(n,sorted);
 Theorem included[2];
 for(unsigned reverse=0;reverse<2;++reverse){
  Symbol source=reverse?b:a,target=reverse?a:b,i=set_subset_witness(source,target),h=both(g,set_in(i,source));
  Theorem members=logic_rewrite(logic_extract(h,set_in(i,source)),set_select_membership(i,n,reverse?sorted:pulled));
  Theorem member=logic_and_left(members),pred=logic_and_right(members),row=rows_at(p,logic_weaken(h,rows),d,i,member);
  Theorem mapped=use(proof_equation(fun_graph_value(p->s,n,map,i)),member);
  ThmBody eq=view(get_thm(mapped)->y,equality_axioms.Eq),call=view(eq.y,context.Let);
  mapped=eqchain(mapped,under(h,fol_value(call.x,call.y)));
  Symbol bound=context.Bvar0;
  Theorem values=logic_and_right(logic_and_right(row));
  Theorem lookup=fol_object_congruence(mapped,term(p->at,ctx_lift(p0(d)),bound));
  values=eqchain(values,logic_eq_symmetry(lookup));
  Theorem seen=fol_object_congruence(values,observation(p,bound,ctx_lift(other),inter));
  Theorem left=fol_evaluate(i,sorted),right=fol_evaluate(i,pulled);
  seen=fol_align_conclusion(seen,eq_value(get_thm(left)->f,get_thm(right)->f));
  seen=eqchain(under(h,left),seen);seen=eqchain(seen,under(h,proof_symm(right)));
  if(!reverse)seen=logic_eq_symmetry(seen);
  pred=rewrite(pred,seen);
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(member,pred),set_select_membership(i,n,reverse?pulled:sorted));
  included[reverse]=set_subset_intro(source,target,logic_curry(result));
 }
 return logic_rewrite(bool_implications_conjoin(included[0],included[1]),set_extensionality(a,b));
}
static Theorem reindex_derive(DefinitionState*s,Symbol lhs,Symbol rhs,bool inter){
 ScratchMark mark=theory_scratch_mark();Reindex p=prepare(s);
 const char*deps[]={"natural-filter-count","finite-injective-endomorphism","injective-filter-cardinality","natural-cardinality"};
 for(unsigned i=0;i<4;++i)(void)law(s,deps[i],2,X,Y);
 (void)law(s,"to-nat-identity",1,X,Y);
 /* Prepare graph recipes before keeping their constructor folded. */
 (void)fun_graph_domain(s,X,Y);
 (void)fun_graph_injective(s,X,Y);
 (void)fun_graph_range_subset(s,X,Y,boolean.P0);
 (void)fun_graph_value(s,X,Y,boolean.P0);
 Symbol full=inter?four_color_ordered_require(s,OT_INTERSECTION):four_color_structure_require(s,SC_LIST_COUNT),absent=four_color_list_absent_require(s);
 FolOperator ops[]={{p.scan,0,2},{p.row,0,2},{p.check,0,1},{p.at,0,2},{p.lt,0,2},{p.len,0,1},{p.norm,0,1},{p.nat,0,1},{p.su,0,1},{p.succ,0,1},
  {p.rec,2,2},{require_cardinality(s),0,1},{require_select(s),2,2},{four_color_structure_require(s,SC_COUNT),0,2},{four_color_structure_require(s,SC_COUNT_ROW),0,2},
  {four_color_structure_require(s,SC_INTER),0,2},{four_color_structure_require(s,SC_INTER_ROW),0,2},{full,0,2},{absent,0,2},{require_function_graph(s),2,2},{require_graph_apply(s),0,2}};
 FolFold folds[21];fol_operators_begin(folds,21,ops);
 /* Cardinal challenge statements name these graph accessors; the graph
  * library exposes their image/choice forms. Open only these wrappers while
  * keeping the graph constructor, recursors and binder selection folded. */
 FolFold domain_view,image_view,apply_view;
 fol_unfold_begin(&domain_view,require_function_domain(s));
 fol_unfold_begin(&image_view,require_function_image(s));
 fol_unfold_begin(&apply_view,require_graph_apply(s));
 Symbol formula=term(boolean.Impl,unary(p.nat,X),eq_value(term(p.scan,X,Y),all_rows(&p,X,Y)));
 p.prefix=lemma_require("lemma.fourcolor.reindex.checked-rows.v1",(ThmBody){boolean.True,formula,X,Y},prefix_build,&p);
 Theorem model=lemma_require("lemma.fourcolor.reindex.permutation-model.v1",(ThmBody){boolean.True,model_formula(&p,X),X,Y},model_build,&p);
 Symbol g=unary(p.check,X),n=unary(p.len,p0(X)),original=p0(X),sorted=p0(p1(X)),f=permutation_graph(&p,X),body=filter_body(&p,original,Y,inter);
 Theorem facts=use(model,logic_assume(g)),parts=checked_parts(&p,X),rows=logic_and_right(logic_and_right(logic_and_right(parts)));
 Theorem injected=use(law(s,"injective-filter-cardinality",2,f,body),logic_and_left(facts));
 Symbol b=context.Bvar0,pulled=ctx_let(fun_apply(ctx_lift(f),b),rebase(body));
 Theorem dom=fol_object_congruence(logic_and_left(logic_and_right(facts)),unary(require_cardinality(s),set_select(b,rebase(pulled)))),
  range=fol_object_congruence(logic_and_right(logic_and_right(facts)),unary(require_cardinality(s),set_select(b,rebase(body))));
 injected=eqchain(logic_eq_symmetry(dom),injected);injected=eqchain(injected,range);
 Theorem filters=fol_object_congruence(filters_equal(&p,X,Y,inter,rows),unary(require_cardinality(s),b));
 Theorem transported=eqchain(logic_eq_symmetry(injected),filters);
 Theorem number=logic_from_truth(g,list_truth(s,"list-length-natural",original,Y)),length=logic_and_left(parts);
 Theorem left=count_cardinal(&p,n,original,Y,inter,number),right=count_cardinal(&p,n,sorted,Y,inter,number);
 Theorem size=fol_object_congruence(length,term(four_color_structure_require(s,inter?SC_INTER:SC_COUNT),b,ctx_lift(pair(sorted,Y))));
 right=eqchain(size,right);transported=eqchain(eqchain(left,transported),logic_eq_symmetry(right));
 transported=eqchain(under(g,opened(full,original,Y)),transported);transported=eqchain(transported,under(g,proof_symm(opened(full,sorted,Y))));
 Theorem result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(transported))));
 result=chain(fol_equal(lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_fold_end(&apply_view);fol_fold_end(&image_view);fol_fold_end(&domain_view);
 fol_operators_end(folds,21);return theory_scratch_return(mark,result);
}
typedef struct {DefinitionState*s;Symbol lhs,rhs;bool inter;} Request;
static Theorem reindex_build(void*data){Request*r=data;return reindex_derive(r->s,r->lhs,r->rhs,r->inter);}
Theorem four_color_reindex_count(DefinitionState*s,Symbol lhs,Symbol rhs,bool inter){
 Request r={s,lhs,rhs,inter};return lemma_require(inter?"lemma.fourcolor.reindex.intersection-left.v1":"lemma.fourcolor.reindex.count.v1",(ThmBody){lhs,rhs,X,Y},reindex_build,&r);
}
