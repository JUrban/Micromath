/* Semantic polynomial reflection. Finite row representability supplies a
 * valuation of the universally quantified chord data; it does not describe
 * the compiler's execution or enumerate its concrete matching choices. */
#include "internal.h"
#include "matching-folds.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/lists.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/library.h"

typedef struct {DefinitionState*s;Symbol rows,len,norm,at,cons,nat,ord,succ,join;} Reflection;
static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem use(Theorem rule,Theorem premise){
 rule=proof_equation(rule);ThmBody h=view(get_thm(rule)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(premise)->x,rule),fol_align_conclusion(premise,h.x));
}
static Theorem apply(Theorem rule,Theorem premise){
 ThmBody h=view(get_thm(rule)->y,boolean.Impl);
 return logic_apply(rule,fol_align_conclusion(premise,h.x));
}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem named(Reflection*c,unsigned family,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*d=family==0?four_color_finitary_challenge(name):family==1?set_theory_challenge(name):arithmetic_challenge(name);
 theory_require(d!=NULL,"reflection named prerequisite");
 Theorem t=family==0?require_four_color_finitary_theorem(c->s,d):family==1?require_set_theory_theorem(c->s,d):require_arithmetic_theorem(c->s,d);
 t=chain(proof_equation(t),opened(definition_require(c->s,&d->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,x,y));
}
static Reflection setup(DefinitionState*s){
 Reflection c={s,require_color_chord_rows_tail(s),require_list_length(s),require_to_list(s),require_graph_apply(s),
  require_list_cons(s),require_natural(s),require_ordinal(s),require_successor(s),definition_symbol(s,"set.Bigunion")};return c;
}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol read(Reflection*c,Symbol rows,Symbol i){return unary(boolean.P0,term(c->rows,rows,i));}
static Symbol entries(Reflection*c,Symbol n,Symbol list,Symbol rows){
 Symbol b=context.Bvar0;
 return term(quantifiers.AllImpl,set_in(b,ctx_lift(n)),eq_value(read(c,ctx_lift(rows),b),term(c->at,ctx_lift(list),b)));
}
static Symbol realize_data(Reflection*c,Symbol n,Symbol list){
 return unary(quantifiers.Exists,entries(c,ctx_lift(n),ctx_lift(list),context.Bvar0));
}
static Symbol realization(Reflection*c,Symbol list){return realize_data(c,unary(c->len,list),unary(c->norm,list));}
static Theorem value_congruence(Theorem equality,Symbol body){
 ThmBody e=*get_thm(equality);
 return chain(chain(proof_symm(fol_value(e.out,body)),proof_congruence(context.Let,equality,proof_refl(body))),fol_value(e.f,body));
}
static Theorem realization_normalized(Reflection*c,Symbol list){
 Theorem data=proof_congruence(boolean.Pair,list_equation(c->s,"list-length-normalized",list,Y),list_equation(c->s,"to-list-idempotent",list,Y));
 Symbol b=context.Bvar0,body=realize_data(c,unary(boolean.P0,b),unary(boolean.P1,b));
 return value_congruence(data,body);
}
static Theorem ordinal(Reflection*c,Symbol n,Theorem number){return logic_and_left(fol_rewrite(number,opened(c->nat,n,n)));}
static Theorem size_cons(Reflection*c,Symbol a,Symbol l){
 Symbol n=unary(c->len,l);Theorem number=logic_from_truth(boolean.True,list_truth(c->s,"list-length-natural",l,Y));
 Theorem fixed=exact(logic_close(use(named(c,2,"to-nat-identity",n,Y),number)));
 Theorem next=chain(opened(require_natural_successor(c->s),n,n),proof_diagonal_congruence(c->succ,fixed));
 return chain(list_equation(c->s,"list-cons-length",a,l),next);
}
static Theorem normal_cons(Reflection*c,Symbol a,Symbol l){
 Symbol w=term(c->cons,a,l);return exact(logic_close(use(list_truth(c->s,"to-list-identity",w,Y),
  logic_from_truth(boolean.True,list_truth(c->s,"list-cons-valid",a,l)))));
}
static Theorem empty_realization(Reflection*c){
 Symbol z=boolean.False,n=unary(c->len,z),list=unary(c->norm,z),all=entries(c,n,list,z);
 ThmBody a=view(all,quantifiers.AllImpl);
 Theorem count=proof_diagonal_congruence(context.Lift,list_equation(c->s,"list-length-empty",X,Y));
 Theorem t=proof_congruence(quantifiers.AllImpl,proof_congruence(sets.In,proof_refl(context.Bvar0),count),proof_refl(a.y));
 t=chain(t,proof_equation(set_all_empty(a.y)));
 return fol_exists_intro(realization(c,z),z,logic_from_truth(boolean.True,proof_symm(t)));
}
static Theorem cons_realization(Reflection*c,Symbol head,Symbol tail,Theorem previous){
 Symbol g=get_thm(previous)->x,n=unary(c->len,tail),word=term(c->cons,head,tail),
  normalized=unary(c->norm,word),z=fol_witness(get_thm(previous)->y,true),rows=pair(head,z),
  all=entries(c,unary(c->len,word),normalized,rows),i=fol_witness(all,false),bound=set_in(i,unary(c->len,word)),h=both(g,bound);
 Theorem old=fol_exists_eliminate(previous),nn=logic_from_truth(h,list_truth(c->s,"list-length-natural",tail,Y));
 Symbol zero=eq_value(i,boolean.False),yes=both(h,zero),no=both(h,unary(boolean.Not,zero));
 Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(zero)));
 Theorem first=proof_diagonal_congruence(boolean.P0,exact(named(c,0,"color-chord-rows-zero",rows,Y)));
 first=chain(first,fol_equal(unary(boolean.P0,rows),head));
 Theorem head_value=chain(proof_congruence(c->at,normal_cons(c,head,tail),proof_refl(boolean.False)),list_equation(c->s,"list-cons-head",head,tail));
 Symbol row_body=eq_value(read(c,ctx_lift(rows),context.Bvar0),term(c->at,ctx_lift(normalized),context.Bvar0));
 Theorem head_eq=under(yes,chain(first,proof_symm(head_value)));
 Theorem change=fol_object_congruence(logic_extract(yes,zero),row_body);
 Theorem good_zero=fol_eq_rewrite_bounded(head_eq,logic_eq_symmetry(change),NULL);
 Theorem ni=use(named(c,1,"nat-member",unary(c->len,word),i),bool_implications_conjoin(
  logic_from_truth(no,list_truth(c->s,"list-length-natural",word,Y)),logic_extract(no,bound)));
 Theorem pred=use(named(c,1,"nat-predecessor",i,Y),bool_implications_conjoin(ni,logic_extract(no,unary(boolean.Not,zero))));
 Symbol k=unary(c->join,i),sk=unary(c->succ,k);Theorem nk=logic_and_left(pred),same=logic_and_right(pred);
 Theorem inside=fol_rewrite(logic_extract(no,bound),proof_congruence(sets.In,proof_refl(i),size_cons(c,head,tail)));
 inside=fol_eq_rewrite_bounded(inside,logic_eq_argument(sets.In,logic_eq_symmetry(same),unary(c->succ,n),false),NULL);
 Theorem compare=use(named(c,1,"ordinal-successor-comparison",k,n),bool_implications_conjoin(ordinal(c,k,nk),ordinal(c,n,logic_weaken(no,nn))));
 inside=fol_eq_rewrite_bounded(inside,compare,NULL);
 Theorem old_value=logic_apply(fol_all_eliminate(logic_weaken(no,old),k),inside);
 Theorem left=use(named(c,0,"color-chord-rows-shift",rows,k),nk);
 left=fol_align_conclusion(left,eq_value(term(c->rows,rows,sk),term(c->rows,z,k)));
 left=fol_object_congruence(left,unary(boolean.P0,context.Bvar0));
 Theorem right=under(no,proof_congruence(c->at,normal_cons(c,head,tail),proof_refl(sk)));
 right=qchain(right,use(list_truth(c->s,"list-cons-tail-value",pair(head,tail),k),inside));
 Theorem other=qchain(qchain(left,old_value),logic_eq_symmetry(right));
 change=fol_object_congruence(same,row_body);other=fol_eq_rewrite_bounded(other,change,NULL);
 Theorem each=logic_or_cases(cases,good_zero,other);
 Theorem all_rows=fol_all_intro(all,logic_curry(each));
 return fol_exists_intro(realization(c,word),rows,all_rows);
}
Theorem four_color_chord_rows_realize(DefinitionState*s){
 Reflection c=setup(s);
 const char*ls[]={"list-structural-induction","list-length-natural","list-length-empty","list-length-normalized","to-list-idempotent",
  "list-cons-normalized","list-cons-length","list-cons-valid","to-list-identity","list-cons-head","list-cons-tail-value"};
 for(unsigned i=0;i<sizeof(ls)/sizeof(*ls);++i)(void)list_truth(s,ls[i],X,Y);
 (void)named(&c,0,"color-chord-rows-zero",X,Y);(void)named(&c,0,"color-chord-rows-shift",X,Y);
 (void)named(&c,1,"nat-member",X,Y);(void)named(&c,1,"nat-predecessor",X,Y);(void)named(&c,1,"ordinal-successor-comparison",X,Y);
 (void)named(&c,2,"to-nat-identity",X,Y);
 FolOperator ops[]={{c.rows,0,2},{c.len,0,1},{c.norm,0,1},{c.at,0,2},{c.cons,0,2},{c.nat,0,1},{c.ord,0,1},{c.succ,0,1},{c.join,0,1},{require_natural_successor(s),0,1},{require_to_nat(s),0,1}};
 FolFold scopes[11];fol_operators_begin(scopes,11,ops);
 Symbol p=realization(&c,context.Bvar0);Theorem induction=list_truth(s,"list-structural-induction",p,p);
 ThmBody rule=view(get_thm(induction)->f,boolean.Impl),premise=view(rule.x,boolean.And);
 Theorem base=empty_realization(&c);
 Theorem base_eval=chain(ite_round_definition(ctx_let(boolean.False,p)),fol_evaluate(boolean.False,p));
 base=fol_align_conclusion(fol_rewrite_reverse(base,base_eval),premise.x);
 Symbol w=fol_witness(premise.y,false),head=unary(boolean.P0,w),tail=unary(boolean.P1,w);
 ThmBody step=view(get_thm(fol_evaluate(w,fol_body(premise.y,false)))->f,boolean.Impl);
 Theorem old=fol_align_conclusion(logic_assume(step.x),realization(&c,unary(c.norm,tail)));
 old=fol_rewrite(old,realization_normalized(&c,tail));
 Theorem next=cons_realization(&c,head,tail,old);
 next=fol_align_conclusion(next,step.y);
 next=fol_all_intro(premise.y,logic_from_truth(boolean.True,proof_equation(next)));
 Theorem result=fol_all_eliminate(use(induction,bool_implications_conjoin(base,next)),X);
 result=fol_align_conclusion(result,realization(&c,unary(c.norm,X)));
 result=fol_rewrite(result,realization_normalized(&c,X));
 fol_operators_end(scopes,11);return logic_close(result);
}

static Symbol matrix_entries(Reflection*c,Symbol list,Symbol data){
 Symbol b=context.Bvar0,row=term(c->at,ctx_lift(unary(c->norm,list)),b),value=read(c,ctx_lift(data),b);
 return term(quantifiers.AllImpl,set_in(b,ctx_lift(unary(c->len,list))),entries(c,unary(c->len,row),unary(c->norm,row),value));
}
static Symbol matrix_realization(Reflection*c,Symbol list){
 return unary(quantifiers.Exists,matrix_entries(c,ctx_lift(list),context.Bvar0));
}
Theorem four_color_chord_matrix_realize(DefinitionState*s){
 Reflection c=setup(s);Symbol graph=require_function_graph(s),b=context.Bvar0,n=unary(c.len,X),
  row=term(c.at,ctx_lift(unary(c.norm,X)),b),body=fol_witness(realization(&c,row),true),table=term(graph,n,body);
 (void)named(&c,0,"color-row-realization",X,Y);(void)list_truth(s,"list-graph-shape",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);(void)fun_graph_value(s,X,X,Y);
 FolOperator ops[]={{c.rows,0,2},{c.len,0,1},{c.norm,0,1},{c.at,0,2},{graph,2,2}};
 FolFold scopes[5];fol_operators_begin(scopes,5,ops);
 Theorem natural=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)),
  shape=use(list_truth(s,"list-graph-shape",n,body),natural),
  fixed=use(list_truth(s,"to-list-identity",table,Y),logic_and_left(shape)),size=logic_and_right(shape),
  possible=logic_from_truth(boolean.True,named(&c,0,"color-row-realization",table,Y));
 Symbol data=fol_witness(get_thm(possible)->y,true),all=matrix_entries(&c,X,data),i=fol_witness(all,false),
  inside=set_in(i,n),g=both(boolean.True,inside),rowi=term(c.at,unary(c.norm,X),i);
 Theorem tableRows=fol_exists_eliminate(possible),bound=logic_and_right(logic_assume(g));
 Theorem tableBound=fol_eq_rewrite_bounded(bound,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,size)),i,true),NULL);
 Theorem outer=logic_apply(fol_all_eliminate(logic_weaken(g,tableRows),i),tableBound);
 outer=qchain(outer,fol_object_congruence(logic_weaken(g,fixed),term(c.at,b,ctx_lift(i))));
 Theorem value=use(fun_graph_value(s,n,body,i),bound);
 value=qchain(under(g,opened(c.at,table,i)),value);
 outer=qchain(outer,value);outer=qchain(outer,under(g,fol_value(i,body)));
 Theorem innerPossible=logic_from_truth(g,named(&c,0,"color-row-realization",rowi,Y)),
  inner=fol_exists_eliminate(innerPossible);
 Symbol local=entries(&c,unary(c.len,rowi),unary(c.norm,rowi),read(&c,data,i)),
  predicate=entries(&c,ctx_lift(unary(c.len,rowi)),ctx_lift(unary(c.norm,rowi)),b);
 Theorem transport=fol_object_congruence(outer,predicate);
 transport=fol_align_conclusion(transport,eq_value(local,get_thm(inner)->y));
 inner=fol_eq_rewrite_bounded(inner,logic_eq_symmetry(transport),NULL);
 Theorem allRows=fol_all_intro(all,logic_curry(inner));
 Theorem result=fol_exists_intro(matrix_realization(&c,X),data,allRows);
 fol_operators_end(scopes,5);return logic_close(result);
}

static Symbol valuation(Reflection*c,Symbol n,Symbol matching,Symbol data){
 Symbol b=context.Bvar0,i=unary(boolean.P0,b),j=unary(boolean.P1,b),
  distance=term(require_color_reverse_index(c->s),j,i),weight=read(c,read(c,ctx_lift(data),i),distance);
 return term(quantifiers.AllImpl,both(set_in(i,ctx_lift(n)),both(set_in(j,ctx_lift(n)),set_in(i,j))),
  eq_value(weight,eq_value(j,term(c->at,ctx_lift(matching),i))));
}
static Theorem graph_value(Reflection*c,Symbol n,Symbol body,Symbol i,Theorem bound){
 Symbol g=get_thm(bound)->x,graph=term(require_function_graph(c->s),n,body);
 Theorem result=qchain(under(g,opened(c->at,graph,i)),use(fun_graph_value(c->s,n,body,i),bound));
 return qchain(result,under(g,fol_value(i,body)));
}
Theorem four_color_chord_valuation(DefinitionState*s){
 Reflection c=setup(s);Symbol normal=require_to_nat(s),graph=require_function_graph(s),add=require_integer_add(s),
  reverse=require_color_reverse_index(s),n=unary(normal,X),b=context.Bvar0,
  innerBody=eq_value(term(add,unary(c.succ,ctx_lift(b)),b),term(c.at,ctx_lift(ctx_lift(Y)),ctx_lift(b))),
  body=term(graph,ctx_lift(n),innerBody),table=term(graph,n,body);
 (void)named(&c,0,"color-matrix-realization",X,Y);
 (void)named(&c,0,"color-reverse-index-bound",X,Y);(void)named(&c,0,"color-reverse-index-partition",X,Y);
 (void)named(&c,2,"to-nat-closed",X,Y);(void)named(&c,1,"nat-member",X,Y);
 (void)list_truth(s,"list-graph-shape",X,Y);(void)list_truth(s,"to-list-identity",X,Y);(void)fun_graph_value(s,X,X,Y);
 FolOperator ops[]={{c.rows,0,2},{c.len,0,1},{c.norm,0,1},{c.at,0,2},{graph,2,2},{normal,0,1},
  {c.nat,0,1},{c.ord,0,1},{c.succ,0,1},{add,0,2},{reverse,0,2}};
 FolFold scopes[11];fol_operators_begin(scopes,11,ops);
 Theorem nn=logic_from_truth(boolean.True,named(&c,2,"to-nat-closed",X,Y)),
  shape=use(list_truth(s,"list-graph-shape",n,body),nn),size=logic_and_right(shape),
  fixed=use(list_truth(s,"to-list-identity",table,Y),logic_and_left(shape)),
  exists=logic_from_truth(boolean.True,named(&c,0,"color-matrix-realization",table,Y));
 Symbol data=fol_witness(get_thm(exists)->y,true),all=valuation(&c,n,Y,data),w=fol_witness(all,false),
  i=unary(boolean.P0,w),j=unary(boolean.P1,w),bound=both(set_in(i,n),both(set_in(j,n),set_in(i,j))),g=both(boolean.True,bound),
  k=term(reverse,j,i),rowData=read(&c,data,i),row=term(c.at,unary(c.norm,table),i),
  p=eq_value(term(add,ctx_lift(unary(c.succ,i)),b),term(c.at,ctx_lift(Y),ctx_lift(i))),inner=term(graph,n,p);
 Theorem im=logic_extract(g,set_in(i,n)),jm=logic_extract(g,set_in(j,n)),ij=logic_extract(g,set_in(i,j)),
  nj=use(named(&c,1,"nat-member",n,j),bool_implications_conjoin(logic_weaken(g,nn),jm)),
  distance=use(named(&c,0,"color-reverse-index-bound",j,i),bool_implications_conjoin(nj,ij)),
  partition=use(named(&c,0,"color-reverse-index-partition",j,i),bool_implications_conjoin(nj,ij));
 Theorem on=ordinal(&c,n,logic_weaken(g,nn)),transitive=logic_and_left(fol_rewrite(on,opened(c.ord,n,n)));
 transitive=fol_align_conclusion(transitive,set_subset(set_bigunion(n),n));
 Theorem km=set_theory_transitive_member(n,j,k,transitive,jm,logic_and_right(distance));
 Theorem boundTable=fol_eq_rewrite_bounded(im,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,size)),i,true),NULL);
 Theorem rows=logic_apply(fol_all_eliminate(logic_weaken(g,fol_exists_eliminate(exists)),i),boundTable);
 Theorem rowEq=fol_object_congruence(logic_weaken(g,fixed),term(c.at,b,ctx_lift(i)));
 rowEq=qchain(rowEq,graph_value(&c,n,body,i,im));rowEq=fol_align_conclusion(rowEq,eq_value(row,inner));
 Symbol records=entries(&c,unary(c.len,b),unary(c.norm,b),ctx_lift(rowData));
 Theorem transport=fol_object_congruence(rowEq,records);
 rows=fol_eq_rewrite_bounded(rows,transport,NULL);
 Theorem innerShape=use(list_truth(s,"list-graph-shape",n,p),logic_weaken(g,nn)),innerSize=logic_and_right(innerShape),
  innerFixed=use(list_truth(s,"to-list-identity",inner,Y),logic_and_left(innerShape));
 Theorem boundInner=fol_eq_rewrite_bounded(km,logic_eq_argument(sets.In,logic_eq_symmetry(innerSize),k,true),NULL);
 Theorem value=logic_apply(fol_all_eliminate(rows,k),boundInner);
 value=qchain(value,fol_object_congruence(innerFixed,term(c.at,b,ctx_lift(k))));
 value=qchain(value,graph_value(&c,n,p,k,km));
 value=qchain(value,logic_eq_argument(equality_axioms.Eq,partition,term(c.at,Y,i),false));
 Theorem allWeights=fol_all_intro(all,logic_curry(value));
 Symbol target=unary(quantifiers.Exists,valuation(&c,ctx_lift(n),ctx_lift(Y),b));
 Theorem result=fol_exists_intro(target,data,allWeights);
 fol_operators_end(scopes,11);return logic_close(result);
}

/* Keep roundBool explicit at semantic boundaries. The Boolean library's
 * homomorphism recipes retain its expanded ite representation. */
static Theorem round_boolean(Symbol op,Symbol a,Symbol b){
 Theorem result=chain(ite_round_definition(term(op,a,b)),ite_round_boolean(op,a,b));
 return chain(result,proof_symm(proof_congruence(op,ite_round_definition(a),ite_round_definition(b))));
}
static Theorem rounded_proposition(Symbol p){return chain(ite_round_definition(p),proof_symm(logic_proposition(p)));}
static Symbol mask_bit(Reflection*c,Symbol mask,Symbol i){
 return ite(set_in(i,unary(c->len,mask)),term(c->at,unary(c->norm,mask),i),boolean.False);
}
Theorem four_color_mask_bit_member(DefinitionState*s){
 Reflection c=setup(s);Symbol condition=set_in(Y,unary(c.len,X)),value=term(c.at,unary(c.norm,X),Y);
 Theorem member=exact(named(&c,0,"color-mask-selection-member",X,Y));
 Theorem mask=chain(ite_boolean_and(condition,value),proof_congruence(boolean.And,proof_symm(logic_proposition(condition)),proof_refl(value)));
 Theorem result=chain(proof_diagonal_congruence(conditional.RoundBool,mask),round_boolean(boolean.And,condition,value));
 result=chain(result,proof_congruence(boolean.And,rounded_proposition(condition),proof_refl(unary(conditional.RoundBool,value))));
 return chain(result,proof_symm(member));
}
/* A binary entry is already rounded. This is a two-element set argument,
 * independent of the length or construction of the mask. */
static Theorem binary_entry_test(Reflection*c,Symbol value,Theorem member){
 Symbol g=get_thm(member)->x,two=definition_symbol(c->s,"set.Two");
 Theorem cases=fol_rewrite(member,chain(proof_congruence(sets.In,proof_refl(value),opened(two,X,Y)),
  set_upair_membership(value,boolean.False,boolean.True))),branches[2];
 for(unsigned b=0;b<2;++b){
  Symbol bit=b?boolean.True:boolean.False,h=both(g,eq_value(value,bit));
  Theorem same=logic_and_right(logic_assume(h));
  Theorem round=chain(ite_round_definition(bit),b?ite_true(boolean.True,boolean.False):ite_false(boolean.True,boolean.False));
  branches[b]=qchain(qchain(logic_eq_congruence(conditional.RoundBool,same,same),under(h,round)),logic_eq_symmetry(same));
 }
 Theorem fixed=logic_or_cases(cases,branches[0],branches[1]);
 Theorem test=proof_congruence(equality_axioms.Eq,ite_round_definition(value),proof_refl(boolean.True));
 test=chain(chain(test,eq_round_true(value)),proof_symm(ite_round_definition(value)));
 return logic_eq_symmetry(qchain(logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(fixed),boolean.True,false),under(g,test)));
}
static Theorem binary_mask_entry(Reflection*c,Theorem valid,Theorem bound){
 Symbol g=get_thm(valid)->x,word=unary(c->norm,X),value=term(c->at,word,Y),two=definition_symbol(c->s,"set.Two"),range=require_function_image(c->s);
 Theorem list=logic_from_truth(g,list_truth(c->s,"to-list-valid",X,Y));
 bound=fol_rewrite_reverse(bound,proof_congruence(sets.In,proof_refl(Y),list_equation(c->s,"list-length-normalized",X,Y)));
 Theorem member=list_index_range(c->s,word,Y,list,bound);
 Theorem subset=fol_rewrite(valid,opened(require_color_mask_valid(c->s),X,X));
 member=apply(use(set_subset_eliminate(value,unary(range,word),two),subset),member);
 return binary_entry_test(c,value,member);
}
Theorem four_color_mask_valid_selection(DefinitionState*s){
 Reflection c=setup(s);Symbol valid=require_color_mask_valid(s),selection=require_color_mask_selection(s);
 /* Fix the unary view before constructing endpoints: native consumers may
  * have loaded the definition without preparing this convention yet. */
 fol_prove_unary(selection);fol_prove_unary(valid);
 Symbol g=unary(valid,X),bound=set_in(Y,unary(c.len,X)),value=term(c.at,unary(c.norm,X),Y),
  member=set_in(Y,unary(selection,X)),wanted=both(bound,eq_value(value,boolean.True));
 Theorem membership=exact(named(&c,0,"color-mask-selection-member",X,Y));
 (void)list_truth(s,"to-list-valid",X,Y);(void)list_equation(s,"list-length-normalized",X,Y);
 FolOperator ops[]={{valid,0,1},{selection,0,1},{c.len,0,1},{c.norm,0,1},{c.at,0,2},{require_function_image(s),0,1}};
 FolFold folds[6];fol_operators_begin(folds,6,ops);
 Symbol h=both(g,member);Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),membership),bounds=logic_and_left(parts);
 Theorem bit=binary_mask_entry(&c,logic_extract(h,g),bounds);
 Theorem rounded=fol_align_conclusion(logic_and_right(parts),view(get_thm(bit)->y,equality_axioms.Eq).x);
 Theorem forward=fol_align_conclusion(bool_implications_conjoin(bounds,logic_eq_rewrite(rounded,bit)),wanted);
 h=both(g,wanted);parts=logic_and_right(logic_assume(h));bounds=logic_and_left(parts);
 bit=binary_mask_entry(&c,logic_extract(h,g),bounds);
 Theorem isTrue=fol_align_conclusion(logic_and_right(parts),view(get_thm(bit)->y,equality_axioms.Eq).y);
 Theorem backward=bool_implications_conjoin(bounds,logic_eq_rewrite(isTrue,logic_eq_symmetry(bit)));
 backward=fol_rewrite_reverse(backward,membership);
 backward=fol_align_conclusion(backward,member);
 Theorem result=logic_equivalence(logic_curry(forward),logic_curry(backward));
 fol_operators_end(folds,6);return result;
}
static Theorem same_bits_round(Symbol a,Symbol b){
 Symbol same=term(boolean.Or,both(a,b),both(unary(boolean.Not,a),unary(boolean.Not,b))),iff=prover_iff(),atoms[]={a,b};
 Theorem result=proof_congruence(equality_axioms.Eq,ite_round_definition(a),ite_round_definition(b));
 result=chain(result,eq_round_iff(a,b));
 result=chain(result,proof_symm(ite_round_definition(term(iff,a,b))));
 result=chain(result,proof_diagonal_congruence(conditional.RoundBool,boolean_equation(term(iff,a,b),same,2,atoms)));
 return proof_symm(result);
}
Theorem four_color_matching_chord_round(DefinitionState*s){
 Reflection c=setup(s);Symbol chord=require_color_matching_chord(s),word=boolean.P0,matching=boolean.P1,j=term(c.at,matching,Y),
  v=term(c.at,unary(c.norm,word),Y),w=term(c.at,unary(c.norm,word),j),a=unary(boolean.P0,v),b=unary(boolean.P0,w),
  same=term(boolean.Or,both(a,b),both(unary(boolean.Not,a),unary(boolean.Not,b))),
  weight=read(&c,unary(boolean.P1,v),term(require_color_reverse_index(s),j,Y)),condition=set_in(Y,j),raw=both(same,weight);
 Theorem right=chain(ite_boolean_implies(condition,raw),proof_congruence(boolean.Impl,proof_symm(logic_proposition(condition)),proof_refl(raw)));
 FolOperator ops[]={{c.at,0,2},{c.norm,0,1},{c.rows,0,2},{require_color_reverse_index(s),0,2}};
 FolFold scopes[4];fol_operators_begin(scopes,4,ops);
 Theorem result=chain(opened(chord,X,Y),right);
 result=chain(proof_diagonal_congruence(conditional.RoundBool,result),round_boolean(boolean.Impl,condition,raw));
 Theorem branch=chain(round_boolean(boolean.And,same,weight),proof_congruence(boolean.And,same_bits_round(a,b),proof_refl(unary(conditional.RoundBool,weight))));
 result=chain(result,proof_congruence(boolean.Impl,rounded_proposition(condition),branch));
 fol_operators_end(scopes,4);return result;
}

typedef struct {
 Reflection*c;Symbol ticks,mask,rows,word,n,graph,body,selection;
 Theorem definition,shape,normal,length,normal_n;
} Ports;
static Ports ports(Reflection*c,Symbol ticks,Symbol mask,Symbol rows){
 DefinitionState*s=c->s;Ports p={.c=c,.ticks=ticks,.mask=mask,.rows=rows,
  .word=term(require_color_mask_ports(s),ticks,pair(mask,rows)),.n=unary(c->len,ticks),.selection=unary(require_color_mask_selection(s),mask)};
 p.definition=opened(require_color_mask_ports(s),ticks,pair(mask,rows));
 p.graph=get_thm(p.definition)->f;p.body=view(p.graph,require_function_graph(s)).y;
 Theorem nn=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",ticks,Y));
 p.normal_n=exact(logic_close(use(named(c,2,"to-nat-identity",p.n,Y),nn)));
 p.shape=use(list_truth(s,"list-graph-shape",p.n,p.body),nn);
 Symbol b=context.Bvar0,shapeBody=both(unary(require_is_list(s),b),eq_value(unary(c->len,b),ctx_lift(p.n)));
 Theorem transport=value_congruence(proof_symm(p.definition),shapeBody);
 p.shape=fol_rewrite(p.shape,transport);
 p.normal=use(list_truth(s,"to-list-identity",p.word,Y),logic_and_left(p.shape));p.length=logic_and_right(p.shape);
 return p;
}
static Theorem port_value(Ports*p,Symbol i,Theorem bound){
 Reflection*c=p->c;Symbol g=get_thm(bound)->x;
 Theorem value=fol_object_congruence(logic_from_truth(g,logic_close(p->normal)),term(c->at,context.Bvar0,ctx_lift(i)));
 value=qchain(value,under(g,proof_congruence(c->at,p->definition,proof_refl(i))));
 value=qchain(value,graph_value(c,p->n,p->body,i,bound));
 return fol_align_conclusion(value,eq_value(term(c->at,unary(c->norm,p->word),i),pair(mask_bit(c,p->mask,i),read(c,p->rows,i))));
}
/* No valuation premise: this is the literal semantic content of the chord
 * observation, expressed with mask membership instead of raw Boolean bits. */
static Theorem port_chord(Ports*p,Symbol matching,Symbol i,Theorem im,Theorem jm){
 Reflection*c=p->c;DefinitionState*s=c->s;Symbol g=get_thm(im)->x,j=term(c->at,matching,i),b=context.Bvar0,
  a=unary(boolean.P0,b),z=unary(boolean.P1,b),condition=set_in(i,j),dist=term(require_color_reverse_index(s),j,i),
  expr=term(boolean.Impl,set_in(ctx_lift(i),ctx_lift(j)),both(
   eq_value(unary(conditional.RoundBool,unary(boolean.P0,a)),unary(conditional.RoundBool,unary(boolean.P0,z))),
   unary(conditional.RoundBool,read(c,unary(boolean.P1,a),ctx_lift(dist)))));
 Theorem raw=exact(named(c,0,"color-chord-round",pair(p->word,matching),i));
 Theorem values=logic_eq_congruence(boolean.Pair,port_value(p,i,im),port_value(p,j,jm));
 Theorem result=qchain(under(g,raw),fol_object_congruence(values,expr));
 Symbol weight=read(c,read(c,p->rows,i),dist);
 Theorem bitView=proof_congruence(equality_axioms.Eq,exact(named(c,0,"color-mask-bit-member",p->mask,i)),exact(named(c,0,"color-mask-bit-member",p->mask,j)));
 Theorem semantic=proof_congruence(boolean.Impl,proof_refl(condition),proof_congruence(boolean.And,bitView,proof_refl(unary(conditional.RoundBool,weight))));
 result=qchain(result,under(g,semantic));return result;
}
static Theorem mate_in_ports(Ports*p,FourColorMatchingView*m,Theorem im){
 Symbol i=view(get_thm(im)->y,sets.In).x;
 Theorem inside=fol_rewrite_reverse(im,proof_congruence(sets.In,proof_refl(i),p->normal_n));
 inside=four_color_matching_mate_member(m,inside);
 return fol_rewrite(inside,proof_congruence(sets.In,proof_refl(term(p->c->at,m->m,i)),p->normal_n));
}
static Theorem valuation_weight(Ports*p,Symbol matching,Symbol i,Symbol j,Theorem rows,Theorem im,Theorem jm,Theorem ij){
 Reflection*c=p->c;Symbol g=get_thm(im)->x;
 Theorem value=apply(fol_all_eliminate(logic_weaken(g,rows),pair(i,j)),bool_implications_conjoin(im,bool_implications_conjoin(jm,ij)));
 value=fol_object_congruence(value,unary(conditional.RoundBool,context.Bvar0));
 return qchain(value,under(g,rounded_proposition(eq_value(j,term(c->at,matching,i)))));
}
static Theorem rounded_fact(Theorem fact,Symbol raw){
 fact=fol_align_conclusion(fact,ite_round(raw));return fol_rewrite_reverse(fact,ite_round_definition(raw));
}

/* Each orientation proof consumes the same local chord observation. No
 * enumeration of matchings or recursive certificate is involved. */
static Theorem selected_forward(Ports*p,Symbol original,Theorem originalMatching,Theorem rows,Theorem factor){
 Reflection*c=p->c;DefinitionState*s=c->s;Symbol g=get_thm(factor)->x,matching=require_noncrossing_matching(s);
 Theorem ex=fol_rewrite(factor,exact(named(c,0,"color-matching-factor-round",p->word,Y)));
 Symbol m=fol_witness(get_thm(ex)->y,true);
 Theorem facts=fol_exists_eliminate(ex),valid=logic_and_left(facts);
 valid=fol_eq_rewrite_bounded(valid,fol_object_congruence(logic_from_truth(g,logic_close(p->length)),term(matching,context.Bvar0,ctx_lift(m))),NULL);
 FourColorMatchingView matchingView=four_color_matching_view(s,valid);
 Theorem product=rounded_fact(logic_and_right(facts),term(require_color_matching_product(s),p->word,m));
 product=fol_rewrite(product,exact(named(c,0,"color-matching-product-round",p->word,m)));
 Theorem oriented[2];
 for(unsigned equality=0;equality<2;++equality){
  Theorem rule=named(c,0,equality?"matching-oriented-equality":"matching-oriented-selection",pair(p->n,m),equality?original:p->selection);
  ThmBody implication= view(get_thm(rule)->f,boolean.Impl);
  Symbol premise=view(implication.x,boolean.And).y;
  if(equality)premise=view(premise,boolean.And).y;
  Symbol i=fol_witness(premise,false),j=term(c->at,m,i),bound=set_in(i,matchingView.n),
   h=both(g,bound),k=both(h,set_in(i,j));
  Theorem im=fol_rewrite(logic_extract(k,bound),proof_congruence(sets.In,proof_refl(i),p->normal_n)),
   jm=mate_in_ports(p,&matchingView,im);
  Theorem wordBound=fol_eq_rewrite_bounded(im,logic_eq_argument(sets.In,logic_eq_symmetry(logic_from_truth(k,logic_close(p->length))),i,true),NULL);
  Theorem chord=rounded_fact(logic_apply(fol_all_eliminate(logic_weaken(k,product),i),wordBound),term(require_color_matching_chord(s),pair(p->word,m),i));
  chord=fol_eq_rewrite_bounded(chord,port_chord(p,m,i,im,jm),NULL);
  chord=logic_apply(chord,logic_extract(k,set_in(i,j)));
  Theorem point=logic_and_left(chord);
  if(equality){
   Theorem weight=valuation_weight(p,original,i,j,rows,im,jm,logic_extract(k,set_in(i,j)));
   point=fol_eq_rewrite_bounded(logic_and_right(chord),weight,NULL);
  }
  Theorem all=fol_all_intro(premise,logic_curry(logic_curry(point)));
  Theorem premises=equality?bool_implications_conjoin(logic_weaken(g,originalMatching),all):all;
  oriented[equality]=use(rule,bool_implications_conjoin(valid,premises));
 }
 Theorem transport=fol_object_congruence(oriented[1],term(require_matching_selection(s),context.Bvar0,ctx_lift(p->selection)));
 return fol_eq_rewrite_bounded(oriented[0],transport,NULL);
}
static Theorem selected_backward(Ports*p,Symbol m,Theorem valid,Theorem rows,Theorem selected){
 Reflection*c=p->c;DefinitionState*s=c->s;Symbol g=get_thm(selected)->x,productSymbol=require_color_matching_product(s);
 FourColorMatchingView matchingView=four_color_matching_view(s,valid);
 Theorem productView=exact(named(c,0,"color-matching-product-round",p->word,m));
 Symbol all=get_thm(productView)->f,i=fol_witness(all,false),bound=set_in(i,unary(c->len,p->word)),
  h=both(g,bound),j=term(c->at,m,i),k=both(h,set_in(i,j));
 Theorem im=fol_eq_rewrite_bounded(logic_extract(k,bound),logic_eq_argument(sets.In,logic_from_truth(k,logic_close(p->length)),i,true),NULL);
 Theorem inN=fol_rewrite_reverse(im,proof_congruence(sets.In,proof_refl(i),p->normal_n));
 Theorem domain=fol_eq_rewrite_bounded(inN,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(k,matchingView.domain)),i,true),NULL);
 Theorem selection=fol_rewrite(logic_weaken(k,selected),opened(require_matching_selection(s),m,p->selection));
 Theorem same=apply(fol_all_eliminate(selection,i),domain);
 Theorem weight=valuation_weight(p,m,i,j,rows,im,mate_in_ports(p,&matchingView,im),logic_extract(k,set_in(i,j)));
 Theorem reflexive=logic_from_truth(k,proof_equation(eq_reflexive(j)));
 weight=fol_eq_rewrite_bounded(reflexive,logic_eq_symmetry(weight),NULL);
 Theorem body=logic_curry(bool_implications_conjoin(same,weight));
 /* Rebuild the unconditional chord view under h; the oriented premise is
  * discharged, and is not a hypothesis of the chord interpretation itself. */
 Theorem imH=fol_eq_rewrite_bounded(logic_extract(h,bound),logic_eq_argument(sets.In,logic_from_truth(h,logic_close(p->length)),i,true),NULL);
 Theorem chordView=port_chord(p,m,i,imH,mate_in_ports(p,&matchingView,imH));
 body=fol_eq_rewrite_bounded(body,logic_eq_symmetry(chordView),NULL);
 body=fol_rewrite(body,ite_round_definition(term(require_color_matching_chord(s),pair(p->word,m),i)));
 Theorem points=fol_all_intro(all,logic_curry(body));
 Theorem product=fol_rewrite_reverse(points,productView);
 Theorem factorView=exact(named(c,0,"color-matching-factor-round",p->word,Y));
 Theorem matching=fol_eq_rewrite_bounded(valid,fol_object_congruence(logic_eq_symmetry(logic_from_truth(g,logic_close(p->length))),term(require_noncrossing_matching(s),context.Bvar0,ctx_lift(m))),NULL);
 product=fol_rewrite(product,ite_round_definition(term(productSymbol,p->word,m)));
 Theorem witness=fol_exists_intro(get_thm(factorView)->f,m,bool_implications_conjoin(matching,product));
 return fol_rewrite_reverse(witness,factorView);
}
Theorem four_color_matching_factor_selected(DefinitionState*s,Symbol target){
 Reflection c=setup(s);
 const char*dependencies[]={"color-mask-bit-member","color-chord-round","color-matching-product-round","color-matching-factor-round","matching-oriented-selection","matching-oriented-equality"};
 for(size_t i=0;i<sizeof(dependencies)/sizeof(*dependencies);++i)(void)named(&c,0,dependencies[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);(void)list_truth(s,"list-graph-shape",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
 (void)named(&c,2,"to-nat-identity",X,Y);(void)fun_graph_value(s,X,X,Y);
 FolOperator ops[]={{c.rows,0,2},{c.len,0,1},{c.norm,0,1},{c.at,0,2},{require_to_nat(s),0,1},{conditional.RoundBool,0,1},
  {require_function_graph(s),2,2},{require_is_list(s),0,1},{c.nat,0,1},{c.ord,0,1},
  {require_noncrossing_matching(s),0,2},{require_matching_selection(s),0,2},
  {require_color_mask_selection(s),0,1},{require_color_mask_ports(s),0,2},{require_color_matching_factor(s),0,1},
  {require_color_matching_product(s),0,2},{require_color_matching_chord(s),0,2},{require_color_reverse_index(s),0,2}};
 FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
 ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl),eq=view(st.y,equality_axioms.Eq);
 Symbol g=st.x,ticks=boolean.P0,rowsData=unary(boolean.P0,boolean.P1),m=unary(boolean.P1,boolean.P1);
 Ports p=ports(&c,ticks,Y,rowsData);Theorem valid=logic_and_left(logic_assume(g)),rows=logic_and_right(logic_assume(g));
 valid=fol_align_conclusion(valid,term(require_noncrossing_matching(s),p.n,m));
 Symbol f=both(g,eq.x),b=both(g,eq.y);
 Theorem forward=selected_forward(&p,m,logic_weaken(f,valid),logic_weaken(f,rows),logic_extract(f,eq.x));
 Theorem backward=selected_backward(&p,m,logic_weaken(b,valid),logic_weaken(b,rows),logic_extract(b,eq.y));
 forward=fol_align_conclusion(forward,eq.y);backward=fol_align_conclusion(backward,eq.x);
 Theorem result=logic_equivalence(logic_curry(forward),logic_curry(backward));
 fol_operators_end(folds,sizeof(ops)/sizeof(*ops));return result;
}

static Theorem empty_mask_member(Reflection*c,Symbol i){
 Theorem result=exact(named(c,0,"color-mask-selection-member",boolean.False,i));
 ThmBody body=view(get_thm(result)->f,boolean.And);
 Theorem empty=chain(proof_congruence(sets.In,proof_refl(i),list_equation(c->s,"list-length-empty",X,Y)),set_empty(i));
 result=chain(result,proof_congruence(boolean.And,empty,proof_refl(body.y)));
 result=chain(result,proof_equation(proof_instantiate(boolean.commutative,boolean.False,body.y)));return chain(result,bool_and_false(body.y));
}
static Theorem empty_mask_selection(Reflection*c,Symbol m,Symbol g){
 Symbol selection=unary(require_color_mask_selection(c->s),boolean.False);
 Theorem definition=opened(require_matching_selection(c->s),m,selection);Symbol all=get_thm(definition)->f,
  i=fol_witness(all,false),bound=get_thm(fol_evaluate(i,view(all,quantifiers.AllImpl).x))->f,h=both(g,bound),j=term(c->at,m,i);
 Theorem equal=chain(empty_mask_member(c,i),proof_symm(empty_mask_member(c,j)));
 Theorem points=fol_all_intro(all,logic_curry(under(h,equal)));
 return fol_rewrite_reverse(points,definition);
}
static Symbol valuation_exists(Reflection*c,Symbol n,Symbol m){return unary(quantifiers.Exists,valuation(c,ctx_lift(n),ctx_lift(m),context.Bvar0));}
Theorem four_color_matching_coverage_reflection(DefinitionState*s,Symbol target){
 Reflection c=setup(s);Symbol closed=require_color_closed_move_cover(s),semantic=require_color_semantic_move_cover(s),
  cover=require_matching_cover(s),selection=require_matching_selection(s),maskSelection=require_color_mask_selection(s),
  moveSelections=require_color_move_selections(s),matching=require_noncrossing_matching(s),
  rawCover=require_color_move_cover(s),factor=require_color_matching_factor(s),coverage=require_color_move_coverage(s),portsSymbol=require_color_mask_ports(s);
 const char*deps[]={"color-matching-factor-selected","color-chord-valuation","color-move-coverage-round","color-mask-selection-member"};
 for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)named(&c,0,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);(void)list_equation(s,"list-length-empty",X,Y);(void)named(&c,2,"to-nat-identity",X,Y);
 FolOperator ops[]={{c.len,0,1},{c.norm,0,1},{c.at,0,2},{c.rows,0,2},{require_to_nat(s),0,1},{conditional.RoundBool,0,1},
  {matching,0,2},{selection,0,2},{maskSelection,0,1},{moveSelections,0,1},{rawCover,0,2},{factor,0,1},{coverage,0,2},{portsSymbol,0,2},
  {require_color_reverse_index(s),0,2}};
 FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
 ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x,n=unary(c.len,X);
 Theorem semanticDef=chain(opened(semantic,X,Y),opened(cover,n,unary(moveSelections,Y)));
 Symbol all=get_thm(semanticDef)->f,m=fol_witness(all,false),bound=term(matching,n,m),h=both(g,bound);
 Theorem valid=logic_extract(h,bound),closedRows=fol_rewrite(logic_weaken(h,logic_assume(g)),opened(closed,X,Y));
 Theorem nn=logic_from_truth(h,list_truth(s,"list-length-natural",X,Y)),normal=use(named(&c,2,"to-nat-identity",n,Y),nn);
 Theorem possible=logic_from_truth(h,named(&c,0,"color-chord-valuation",n,m));
 Theorem existsView=fol_object_congruence(normal,valuation_exists(&c,context.Bvar0,ctx_lift(m)));
 possible=fol_eq_rewrite_bounded(possible,existsView,NULL);
 Symbol rows=fol_witness(get_thm(possible)->y,true);
 Theorem values=fol_exists_eliminate(possible),premise=bool_implications_conjoin(valid,values);
 Symbol args=pair(X,pair(rows,m)),full=unary(factor,term(portsSymbol,X,pair(boolean.False,rows))),sum=term(coverage,X,pair(Y,rows));
 Theorem zeroView=use(named(&c,0,"color-matching-factor-selected",args,boolean.False),premise);
 Theorem fullTrue=fol_eq_rewrite_bounded(empty_mask_selection(&c,m,h),logic_eq_symmetry(zeroView),NULL);
 Theorem covered=rounded_fact(fol_all_eliminate(closedRows,rows),term(rawCover,X,pair(Y,rows)));
 Theorem implication=chain(proof_diagonal_congruence(conditional.RoundBool,opened(rawCover,X,pair(Y,rows))),round_boolean(boolean.Impl,full,sum));
 covered=apply(fol_rewrite(covered,implication),fullTrue);
 Theorem moves=fol_rewrite(covered,exact(named(&c,0,"color-move-coverage-round",X,pair(Y,rows))));
 Symbol move=fol_witness(get_thm(moves)->y,true),mask=unary(boolean.P0,move),chosen=unary(maskSelection,mask);
 Theorem moveFacts=fol_exists_eliminate(moves),present=logic_and_left(moveFacts),
  masked=rounded_fact(logic_and_right(moveFacts),unary(factor,term(portsSymbol,X,pair(mask,rows))));
 Theorem meaning=use(named(&c,0,"color-matching-factor-selected",args,mask),premise);
 Theorem selected=fol_eq_rewrite_bounded(masked,meaning,NULL);
 Theorem selectionsDef=opened(moveSelections,Y,Y);ThmBody image=view(get_thm(selectionsDef)->f,sets.Image);
 Theorem imageMember=set_image_membership(chosen,image.x,image.y);
 Symbol exists=get_thm(imageMember)->f;
 Theorem same=under(h,fol_value(move,image.y));same=logic_eq_symmetry(same);
 Theorem member=fol_exists_intro(exists,move,bool_implications_conjoin(present,same));
 member=fol_rewrite_reverse(member,imageMember);
 member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(chosen),selectionsDef));
 Symbol choices=get_thm(fol_evaluate(m,view(all,quantifiers.AllImpl).y))->f;
 Theorem hit=fol_exists_intro(choices,chosen,bool_implications_conjoin(member,selected));
 Theorem result=fol_all_intro(all,logic_curry(hit));result=fol_rewrite_reverse(result,semanticDef);
 fol_operators_end(folds,sizeof(ops)/sizeof(*ops));return result;
}
