#include "internal.h"
#include "bounded-rows.h"
#include "structural-laws.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/basic.h"
#include "prover/sets/algebra.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/arithmetic/linear.h"
#include "prover/sets/theorems.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/quiz-support.h"
#include "definitions/four-color/quiz-match.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/encoding.h"
#include "definitions/four-color/decoded.h"
#include <string.h>

/* Direct semantic cancellation, not evaluation of a table-checking program.
 * If n f e = id on finite D, cancel e, then f, then n. At each stage the
 * previous injections are onto by finite-injective-endomorphism. */
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Theorem match(Theorem t,Symbol v){return fol_align_conclusion(t,v);}
static Theorem truth(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(t));}
static Theorem use(Theorem law,Theorem t){return logic_apply(law,match(t,view(get_thm(law)->y,boolean.Impl).x));}
static Theorem rewrite(Theorem t,Theorem e){return logic_eq_rewrite(match(t,view(get_thm(e)->y,equality_axioms.Eq).x),e);}
static Theorem eq_under(Symbol g,Theorem e){return truth(g,eq_introduce(e));}
static Theorem equal_chain(Theorem a,Theorem b){
 ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
 b=match(b,eq_value(left.y,right.y));return logic_eq_transitive(a,b);
}
static Theorem object_two(Symbol op,Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 return equal_chain(fol_object_congruence(a,term(op,context.Bvar0,ctx_lift(y.x))),fol_object_congruence(b,term(op,ctx_lift(x.y),context.Bvar0)));
}
static Theorem fact(DefinitionState*s,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*c=four_color_finitary_challenge(name);Theorem t=require_four_color_finitary_theorem(s,c);
 t=proof_trans(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));return proof_template_instantiate(t,x,y);
}
static Theorem arithmetic(DefinitionState*s,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*c=arithmetic_challenge(name);Theorem t=require_arithmetic_theorem(s,c);
 t=proof_trans(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));return proof_template_instantiate(t,x,y);
}
static Theorem set_fact(DefinitionState*s,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*c=set_theory_challenge(name);Theorem t=require_set_theory_theorem(s,c);
 t=proof_trans(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));return proof_template_instantiate(t,x,y);
}
static Theorem kernel_chain(Theorem a,Theorem b){a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem rounded_value(Symbol n,Symbol p){
 Theorem t=fol_value(n,p);Symbol v=get_thm(t)->f;
 t=kernel_chain(proof_diagonal_congruence(conditional.RoundBool,t),ite_round_definition(v));return kernel_chain(t,proof_symm(logic_proposition(v)));
}
static Theorem number_normal(DefinitionState*s,Symbol n,Theorem number){return use(truth(get_thm(number)->x,arithmetic(s,"to-nat-identity",n,Y)),number);}
/* The existing raw-conjunction theorem supplies the quantifier interface.
 * This is a fixed fold equation, not a second traversal of concrete rows. */
static Theorem cycle_meaning(DefinitionState*);
static Theorem semantic_cycles(DefinitionState*,Symbol);
static Theorem row_round(DefinitionState*s,Symbol row,Symbol x,Symbol data){
 Symbol body=term(row,x,data);Theorem rounded_body;
 if(logic_proposition_available(body))return kernel_chain(logic_proposition(body),proof_symm(ite_round_definition(body)));
 Theorem meaning=opened(row,x,data);
 meaning=kernel_chain(meaning,semantic_cycles(s,get_thm(meaning)->f));
 Symbol rhs=get_thm(meaning)->f;
 rounded_body=kernel_chain(meaning,logic_proposition(rhs));
 rounded_body=kernel_chain(rounded_body,proof_symm(ite_round_definition(rhs)));
 return kernel_chain(rounded_body,proof_diagonal_congruence(conditional.RoundBool,proof_symm(meaning)));
}
static Theorem raw_bounded_conjunction(Symbol rec,Symbol fold,Symbol operation,Symbol left,Symbol right,
                                      Symbol n,Symbol body,Theorem normal){
 Symbol g=get_thm(normal)->x;
 Theorem fd=opened(fold,n,body),od=opened(operation,left,right);
 ThmBody call=view(get_thm(fd)->f,rec);
 Symbol expression=term(rec,pair(boolean.True,context.Bvar0),ctx_comp(call.y,ctx_keep(context.Tail)));
 Theorem to_n=fol_object_congruence(normal,expression);
 Theorem same=equal_chain(eq_under(g,fd),to_n);
 same=equal_chain(same,eq_under(g,fol_equal(view(get_thm(same)->y,equality_axioms.Eq).y,get_thm(od)->f)));
 return equal_chain(same,eq_under(g,proof_symm(od)));
}
Theorem four_color_raw_bounded_conjunction(DefinitionState*s,Symbol operation,Symbol left,Symbol right,
                                          Symbol n,Symbol body,Theorem number){
 Symbol rec=require_natural_recursion(s),fold=require_natural_and_fold(s);
 FolFold scopes[2];fol_fold_function_data_begin(scopes,rec);fol_fold_function_data_begin(scopes+1,fold);
 Theorem result=raw_bounded_conjunction(rec,fold,operation,left,right,n,body,number_normal(s,n,number));
 fol_operators_end(scopes,2);
 return logic_eq_symmetry(result);
}
static Theorem bounded_conjunction(DefinitionState*s,Symbol operation,Symbol left,Symbol right,Symbol n,Symbol body,
                                  Theorem number,Theorem row_rounding,Symbol row,Symbol data){
 Symbol g=get_thm(number)->x,fold=require_natural_and_fold(s),rec=require_natural_recursion(s);
 FolFold scopes[2];fol_fold_function_data_begin(scopes,rec);fol_fold_function_data_begin(scopes+1,fold);
 Theorem normal=number_normal(s,n,number);
 Theorem same=raw_bounded_conjunction(rec,fold,operation,left,right,n,body,normal);
 Theorem dist=use(truth(g,list_truth(s,"natural-and-fold-round-map",n,body)),number);
 Theorem rounded_body=row_rounding?row_rounding:row_round(s,row,context.Bvar0,ctx_lift(data));
 Theorem rows_round=proof_congruence(fold,proof_refl(n),rounded_body);
 Theorem round=equal_chain(eq_under(g,rows_round),logic_eq_symmetry(dist));
 round=equal_chain(round,eq_under(g,list_equation(s,"natural-and-fold-round",n,body)));
 Symbol all=quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),body);
 Theorem bound=fol_object_congruence(normal,quant_all_implies(set_in(context.Bvar0,ctx_lift(context.Bvar0)),ctx_comp(body,ctx_keep(context.Tail))));
 /* Build the bounded-quantifier transport directly; the outer argument of
  * this congruence is the carrier, not the quantified row variable. */
 round=equal_chain(round,bound);
 Theorem result=equal_chain(logic_eq_symmetry(same),round);
 result=match(result,eq_value(term(operation,left,right),all));fol_operators_end(scopes,2);return result;
}
Theorem four_color_bounded_row_law_with_round(DefinitionState*s,Symbol operation,Symbol row,Symbol n,Symbol data,Theorem number,Theorem row_rounding){
 Symbol body=term(row,context.Bvar0,ctx_lift(data));
 FolFold scope;FolOperator op={row,0,2};fol_operators_begin(&scope,1,&op);
 Theorem result=bounded_conjunction(s,operation,n,data,n,body,number,row_rounding,row,data);
 fol_operators_end(&scope,1);return result;
}
Theorem four_color_bounded_conjunction_law(DefinitionState*s,Symbol operation,Symbol left,Symbol right,Symbol end,Symbol body,
                                          Theorem natural_end,Theorem row_rounding){
 theory_require(row_rounding!=0,"bounded conjunction row rounding");
 return bounded_conjunction(s,operation,left,right,end,body,natural_end,row_rounding,0,0);
}
Theorem four_color_bounded_row_law(DefinitionState*s,Symbol operation,Symbol row,Symbol n,Symbol data,Theorem number){
 return four_color_bounded_row_law_with_round(s,operation,row,n,data,number,0);
}
static Theorem all_rows(DefinitionState*s,Symbol op,Symbol row,Symbol n,Symbol data,Theorem given,Theorem number){
 return rewrite(given,four_color_bounded_row_law(s,op,row,n,data,number));
}
typedef struct {DefinitionState*s;Symbol rhs;} CycleRequest;
static Theorem cycle_meaning_build(void*data){
 CycleRequest*r=data;DefinitionState*s=r->s;Symbol cycle=four_color_structure_require(s,SC_CYCLE),op=four_color_structure_require(s,SC_CYCLE_ALL),row=four_color_structure_require(s,SC_CYCLE_ROW),n=unary(require_list_length(s),X);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_nat(s),0,1},{require_natural_recursion(s),2,2}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Theorem number=truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 Theorem eq=proof_equation(logic_close(four_color_bounded_row_law(s,op,row,n,pair(X,Y),number)));
 ThmBody values=view(get_thm(eq)->f,equality_axioms.Eq);eq=eq_eliminate(proof_as_application(eq,equality_axioms.Eq,values.x,values.y));
 Theorem d=opened(cycle,X,Y);ThmBody conjunction=view(get_thm(d)->f,boolean.And);
 d=kernel_chain(d,proof_congruence(boolean.And,proof_refl(conjunction.x),eq));
 d=kernel_chain(d,fol_equal(get_thm(d)->f,r->rhs));fol_operators_end(folds,3);return d;
}
static Theorem cycle_meaning(DefinitionState*s){
 Symbol cycle=four_color_structure_require(s,SC_CYCLE),row=four_color_structure_require(s,SC_CYCLE_ROW),n=unary(require_list_length(s),X);
 Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),term(row,context.Bvar0,ctx_lift(pair(X,Y))));
 Symbol rhs=both(unary(boolean.Not,eq_value(n,boolean.False)),every);
 CycleRequest r={s,rhs};return lemma_require("theorem.fourcolor.cycle-quantified.v1",(ThmBody){cycle,rhs,X,Y},cycle_meaning_build,&r);
}
/* Native compilers also name common length expressions (for example a
 * neighbor-row degree). Expose just those aliases, not their list data. */
static Theorem native_length_natural(DefinitionState*s,Symbol n){
 Symbol len=require_list_length(s);Theorem expansion=proof_refl(n);ThmBody h;
 for(unsigned depth=0;;++depth){
  Symbol current=get_thm(expansion)->f;
  theory_require(theory_node(current).definition!=0,"native fold length definition");
  h=*get_thm(theory_node(current).definition);if(h.f==len)break;
  theory_require(depth<16&&h.f>Y&&theory_node(h.f).definition,"native fold length alias");
  expansion=kernel_chain(expansion,opened(h.f,h.x,h.y));
 }
 Theorem number=truth(boolean.True,list_truth(s,"list-length-natural",h.x,Y));
 return rewrite(number,fol_object_congruence(eq_under(boolean.True,proof_symm(expansion)),unary(require_natural(s),context.Bvar0)));
}
static Theorem semantic_cycles(DefinitionState*s,Symbol v){
 if(v<=Y||!theory_node(v).definition)return proof_refl(v);
 ThmBody h=*get_thm(theory_node(v).definition);
 if(h.f==four_color_structure_require(s,SC_CYCLE))return proof_template_instantiate(cycle_meaning(s),h.x,h.y);
 if(h.f==four_color_encoding_require(s,AD_NEIGHBOR_ALL)){
  Theorem number=native_length_natural(s,h.x);
  return exact(logic_close(four_color_bounded_row_law(s,h.f,four_color_encoding_require(s,AD_NEIGHBOR_ROW),h.x,h.y,number)));
 }
 if(h.f==four_color_sparse_structure_require(s,SS_NEIGHBOR_ALL)){
  Theorem number=native_length_natural(s,h.x);
  return exact(logic_close(four_color_bounded_row_law(s,h.f,four_color_sparse_structure_require(s,SS_NEIGHBOR_ROW),h.x,h.y,number)));
 }
 if(h.f==four_color_encoding_require(s,AD_CROSS_ALL)){
  Theorem number=native_length_natural(s,h.x);
  return exact(logic_close(four_color_bounded_row_law(s,h.f,four_color_encoding_require(s,AD_CROSS_ROW),h.x,h.y,number)));
 }
 unsigned native_row=0;
 if(h.f==four_color_structure_require(s,SC_BOUND_ALL))native_row=four_color_structure_require(s,SC_BOUND_ROW);
 if(h.f==four_color_structure_require(s,SC_PAIR_ALL))native_row=four_color_structure_require(s,SC_PAIR_ROW);
 if(native_row){
  Theorem number=native_length_natural(s,h.x);
  return exact(logic_close(four_color_bounded_row_law(s,h.f,native_row,h.x,h.y,number)));
 }
 if(h.f!=boolean.And&&h.f!=boolean.Or&&h.f!=boolean.Impl&&h.f!=boolean.Not)return proof_refl(v);
 Theorem a=semantic_cycles(s,h.x),b=h.x==h.y?a:semantic_cycles(s,h.y);
 return proof_congruence(h.f,a,b);
}
typedef struct {
 DefinitionState*s;Symbol d,g,fn[3];Theorem function[3],domain[3],closed[3],range[3],injective[3],finite,identity;
} System;
static Theorem domain_to_carrier(System*v,unsigned i,Symbol x,Theorem t){
 Symbol g=get_thm(t)->x;
 return rewrite(t,logic_eq_argument(sets.In,logic_weaken(g,v->domain[i]),x,true));
}
static Theorem system_identity(System*v,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;
 Theorem t=use(fol_all_eliminate(logic_weaken(g,v->identity),x),member);
 return match(t,eq_value(fun_apply(v->fn[2],fun_apply(v->fn[1],fun_apply(v->fn[0],x))),x));
}
/* Select a preimage with a theorem, not a host-side table lookup. */
static Theorem preimage(System*v,unsigned i,Symbol x,Theorem member,Symbol*w){
 Symbol g=get_thm(member)->x;
 Theorem inrange=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,v->range[i])),x,true));
 Theorem result=fun_range_witness(v->fn[i],x,logic_weaken(g,v->function[i]),inrange,w);
 result=match(result,both(set_in(*w,fun_domain(v->fn[i])),eq_value(x,fun_apply(v->fn[i],*w))));
 return bool_implications_conjoin(domain_to_carrier(v,i,*w,logic_and_left(result)),logic_and_right(result));
}
static Theorem cancel(System*v,unsigned stage){
 Symbol f=v->fn[stage],q=fun_value_injectivity(f),w=fol_witness(q,false),a=p0(w),b=p1(w);
 Symbol h=both(both(v->g,both(set_in(a,fun_domain(f)),set_in(b,fun_domain(f)))),eq_value(fun_apply(f,a),fun_apply(f,b)));
 Symbol roots[2]={a,b};Theorem paths[2],members[2];
 for(unsigned side=0;side<2;++side){
  Symbol x=roots[side];
  members[side]=domain_to_carrier(v,stage,x,logic_extract(h,set_in(x,fun_domain(f))));
  paths[side]=truth(h,eq_reflexive(x));
  /* x = f_(stage-1)(...f_0(root)). Keep the reconstruction equation
   * so cancellation of roots can be transported back without unfolding. */
  for(unsigned j=stage;j>0;--j){
   Symbol old=roots[side],root;Theorem found=preimage(v,j-1,old,members[side],&root);
   Symbol body=context.Bvar0;
   for(unsigned k=j;k<stage;++k)body=fun_apply(ctx_lift(v->fn[k]),body);
   Theorem step=fol_object_congruence(logic_and_right(found),body);
   paths[side]=equal_chain(paths[side],step);
   roots[side]=root;members[side]=logic_and_left(found);
  }
 }
 Theorem same=logic_extract(h,eq_value(fun_apply(f,a),fun_apply(f,b)));
 Theorem left=fol_object_congruence(paths[0],fun_apply(ctx_lift(f),context.Bvar0));
 Theorem right=fol_object_congruence(paths[1],fun_apply(ctx_lift(f),context.Bvar0));
 same=equal_chain(equal_chain(logic_eq_symmetry(left),same),right);
 for(unsigned j=stage+1;j<3;++j)same=fol_object_congruence(same,fun_apply(ctx_lift(v->fn[j]),context.Bvar0));
 Theorem identities[2]={system_identity(v,roots[0],members[0]),system_identity(v,roots[1],members[1])};
 same=equal_chain(equal_chain(logic_eq_symmetry(identities[0]),same),identities[1]);
 Symbol body=context.Bvar0;for(unsigned j=0;j<stage;++j)body=fun_apply(ctx_lift(v->fn[j]),body);
 same=fol_object_congruence(same,body);
 same=equal_chain(equal_chain(paths[0],same),logic_eq_symmetry(paths[1]));
 Theorem all=fol_all_intro(q,logic_curry(logic_curry(same)));
 return use(truth(v->g,fun_injective_from_values(f)),bool_implications_conjoin(v->function[stage],all));
}
static Theorem range_bound(System*v,unsigned i){
 Symbol f=v->fn[i],q=quant_all_implies(set_in(context.Bvar0,ctx_lift(fun_domain(f))),set_in(fun_apply(ctx_lift(f),context.Bvar0),ctx_lift(v->d)));
 Symbol x=fol_witness(q,false),h=both(v->g,set_in(x,fun_domain(f)));
 Theorem member=domain_to_carrier(v,i,x,logic_and_right(logic_assume(h)));
 Theorem at=use(fol_all_eliminate(logic_weaken(h,v->closed[i]),x),member);
 at=match(at,set_in(fun_apply(f,x),v->d));
 Theorem all=fol_all_intro(q,logic_curry(at));
 return use(truth(v->g,fun_range_subset(f,v->d)),bool_implications_conjoin(v->function[i],all));
}
static Theorem system_valid(DefinitionState*s,Symbol target){
 System v={.s=s,.d=p0(X)};v.fn[0]=p0(p1(X));v.fn[1]=p1(p1(p1(X)));v.fn[2]=p0(p1(p1(X)));
 ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);v.g=statement.x;
 Theorem given=logic_assume(v.g);v.finite=logic_and_left(given);given=logic_and_right(given);
 for(unsigned i=0;i<3;++i){
  Theorem f=logic_and_left(given);given=logic_and_right(given);
  v.function[i]=match(logic_and_left(f),fun_function(v.fn[i]));
  v.domain[i]=match(logic_and_left(logic_and_right(f)),eq_value(fun_domain(v.fn[i]),v.d));
  v.closed[i]=fol_rewrite(logic_and_right(logic_and_right(f)),opened(require_closed_under(s),v.d,v.fn[i]));
 }
 v.identity=given;
 Theorem perm[3];
 for(unsigned i=0;i<3;++i){
  v.injective[i]=cancel(&v,i);
  Theorem domain_eq=logic_eq_symmetry(v.domain[i]);
  Theorem finite=rewrite(v.finite,fol_object_congruence(domain_eq,unary(require_finite(s),context.Bvar0)));
  Theorem bound=range_bound(&v,i);
  bound=rewrite(bound,fol_object_congruence(domain_eq,set_subset(ctx_lift(fun_image(v.fn[i])),context.Bvar0)));
  Theorem onto=use(truth(v.g,cardinal_truth(s,"finite-injective-endomorphism",v.fn[i],Y)),bool_implications_conjoin(finite,bool_implications_conjoin(v.injective[i],bound)));
  onto=match(onto,eq_value(fun_image(v.fn[i]),fun_domain(v.fn[i])));
  v.range[i]=equal_chain(onto,v.domain[i]);
  perm[i]=fol_rewrite_reverse(bool_implications_conjoin(v.injective[i],bool_implications_conjoin(v.domain[i],v.range[i])),opened(require_permutation_on(s),v.d,v.fn[i]));
 }
 Theorem result=bool_implications_conjoin(v.finite,bool_implications_conjoin(perm[0],bool_implications_conjoin(perm[2],bool_implications_conjoin(perm[1],v.identity))));
 return fol_rewrite_reverse(result,opened(require_is_finite_map(s),X,X));
}
/* The table proof reads quantified semantic rows once. No concrete table is
 * traversed by these global lemmas. */
typedef struct {
 DefinitionState*s;Symbol data,g,d,len,norm,at,graph,lt,row,tables[3],fn[3];
 Theorem natural,number,rows,check,lengths,length[3];
} Tables;
static Symbol field(Symbol data,unsigned i){while(i--)data=p1(data);return p0(data);}
static Theorem conjunct(Theorem t,Symbol v){return bool_implication_transitive(t,logic_extract(get_thm(t)->y,v));}
static Theorem member_number(Tables*t,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;
 return use(truth(g,set_fact(t->s,"nat-member",t->d,x)),bool_implications_conjoin(logic_weaken(g,t->natural),member));
}
static Theorem table_row(Tables*t,Symbol x,Theorem member){
 Theorem row=use(fol_all_eliminate(logic_weaken(get_thm(member)->x,t->rows),x),member);
 Symbol raw=term(t->row,x,t->data);
 if(!logic_proposition_available(raw)){
  Theorem rounded=kernel_chain(row_round(t->s,t->row,x,t->data),ite_round_definition(raw));
  row=fol_rewrite(row,proof_symm(rounded));
 }
 return fol_rewrite(row,opened(t->row,x,t->data));
}
static Theorem table_bound(Tables*t,unsigned i,Symbol x,Theorem member){
 Theorem p=logic_and_left(logic_and_right(table_row(t,x,member)));
 unsigned at=i==0?0:i==1?2:1;while(at--)p=logic_and_right(p);p=logic_and_left(p);
 Symbol v=term(t->at,t->tables[i],x),g=get_thm(member)->x;
 p=fol_rewrite(p,opened(t->lt,v,t->d));
 return rewrite(p,logic_eq_argument(sets.In,logic_weaken(g,t->number),v,true));
}
static Theorem table_value(Tables*t,unsigned i,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;Theorem bound=member;
 if(i)bound=rewrite(bound,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,t->length[i])),x,true));
 return four_color_bounded_value(t->s,t->tables[i],x,member_number(t,x,member),bound);
}
static Theorem table_closed(Tables*t,unsigned i){
 Symbol cl=require_closed_under(t->s);Theorem d=opened(cl,t->d,t->fn[i]);Symbol q=get_thm(d)->f,x=fol_witness(q,false),h=both(t->g,set_in(x,t->d));
 Theorem member=logic_and_right(logic_assume(h)),bound=table_bound(t,i,x,member),value=table_value(t,i,x,member);
 bound=rewrite(bound,logic_eq_argument(sets.In,value,t->d,false));
 return fol_rewrite_reverse(fol_all_intro(q,logic_curry(bound)),d);
}
static Theorem table_identity(Tables*t){
 Symbol b=context.Bvar0;Symbol value=term(t->graph,ctx_lift(t->fn[2]),term(t->graph,ctx_lift(t->fn[1]),term(t->graph,ctx_lift(t->fn[0]),b)));
 Symbol q=quant_all_implies(set_in(b,ctx_lift(t->d)),eq_value(value,b)),x=fol_witness(q,false),h=both(t->g,set_in(x,t->d));
 Theorem member=logic_and_right(logic_assume(h)),p=logic_and_left(logic_and_right(table_row(t,x,member)));
 for(unsigned i=0;i<5;++i)p=logic_and_right(p);
 Symbol current=x;Theorem change=truth(h,eq_reflexive(x));
 for(unsigned i=0;i<3;++i){
  Theorem step=table_value(t,i,current,member);
  change=fol_object_congruence(change,term(t->graph,ctx_lift(t->fn[i]),context.Bvar0));
  change=equal_chain(step,change);
  member=table_bound(t,i,current,member);current=term(t->at,t->tables[i],current);
 }
 Theorem identity=equal_chain(logic_eq_symmetry(change),p);
 return fol_all_intro(q,logic_curry(identity));
}
static Tables table_setup_checked(DefinitionState*s,bool indexed,Symbol data,Symbol core,Theorem check,FolFold*row_scope){
 Tables t={.s=s,.data=data,.len=require_list_length(s),.norm=require_to_list(s),.at=four_color_structure_require(s,SC_AT),.graph=require_graph_apply(s),.lt=four_color_structure_require(s,SC_LT)};
 t.tables[0]=field(t.data,SC_EDGE);t.tables[1]=field(t.data,SC_FACE);t.tables[2]=field(t.data,SC_NODE);
 t.d=unary(t.len,t.tables[0]);for(unsigned i=0;i<3;++i)t.fn[i]=unary(t.norm,t.tables[i]);
 t.g=get_thm(check)->x;
 check=fol_rewrite(check,opened(core,t.data,t.data));

 ThmBody wrapper=*get_thm(theory_node(get_thm(check)->y).definition);
 if(wrapper.f!=boolean.And)check=fol_rewrite(check,proof_expand(wrapper.f,wrapper.x,wrapper.y));
 t.lengths=logic_and_left(check);
 t.natural=truth(t.g,list_truth(s,"list-length-natural",t.tables[0],Y));t.number=number_normal(s,t.d,t.natural);
 Symbol op=indexed?four_color_orbit_structure_require(s,OC_DART_ALL):four_color_structure_require(s,SC_DART_ALL);
 t.row=indexed?four_color_orbit_structure_require(s,OC_DART_ROW):four_color_structure_require(s,SC_DART_ROW);
 FolOperator row_op={t.row,0,2};fol_operators_begin(row_scope,1,&row_op);
 Theorem checked_rows=conjunct(check,term(op,t.d,t.data));
 t.rows=all_rows(s,op,t.row,t.d,t.data,checked_rows,t.natural);
 t.check=check;
 for(unsigned i=0;i<3;++i)t.length[i]=i?conjunct(t.lengths,eq_value(unary(t.len,t.tables[i]),t.d)):truth(t.g,eq_reflexive(t.d));
 return t;
}
static Tables table_setup(DefinitionState*s,bool indexed,Symbol target,FolFold*row_scope){
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;
 Theorem check=logic_assume(g);
 Symbol core=indexed?four_color_orbit_structure_require(s,OC_BASE):four_color_structure_require(s,SC_CHECK);
 if(indexed){
  check=logic_and_left(fol_rewrite(check,opened(four_color_orbit_structure_require(s,OC_CHECK),X,X)));
  check=logic_and_left(fol_rewrite(check,opened(four_color_orbit_structure_require(s,OC_SPARSE_CHECK),p0(X),p0(X))));
 }
 return table_setup_checked(s,indexed,indexed?p0(p0(X)):X,core,check,row_scope);
}
static Theorem table_valid_rows(Tables *table){
 Tables t=*table;DefinitionState*s=t.s;
 Theorem props[3];
 for(unsigned i=0;i<3;++i){
  Theorem valid=truth(t.g,list_truth(s,"to-list-valid",t.tables[i],Y));
  Theorem fn=list_function(s,t.fn[i],valid);
  Theorem dom=eq_under(t.g,proof_symm(opened(t.len,t.tables[i],t.tables[i])));
  dom=match(dom,eq_value(fun_domain(t.fn[i]),unary(t.len,t.tables[i])));
  dom=equal_chain(dom,t.length[i]);
  props[i]=bool_implications_conjoin(fn,bool_implications_conjoin(dom,table_closed(&t,i)));
 }
 Theorem nc=use(truth(t.g,cardinal_natural_value(s,t.d)),t.natural);
 Theorem finite=rewrite(t.natural,fol_object_congruence(logic_eq_symmetry(nc),unary(require_natural(s),context.Bvar0)));
 finite=fol_rewrite_reverse(finite,opened(require_finite(s),t.d,t.d));
 Theorem premise=bool_implications_conjoin(finite,bool_implications_conjoin(props[0],bool_implications_conjoin(props[1],bool_implications_conjoin(props[2],table_identity(&t)))));
 Symbol raw=pair(t.d,pair(t.fn[0],pair(t.fn[2],t.fn[1])));
 Theorem result=use(truth(t.g,fact(s,"map-from-functions",raw,raw)),premise);
 Symbol map=four_color_structure_require(s,SC_MAP);Theorem d=opened(map,t.data,t.data);
 d=kernel_chain(d,fol_equal(get_thm(d)->f,raw));
 result=fol_rewrite_reverse(result,proof_diagonal_congruence(require_is_finite_map(s),d));
 return result;
}
static Theorem table_valid(DefinitionState*s,bool indexed,Symbol target){
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);
 Theorem result=table_valid_rows(&t);
 fol_fold_end(&row_scope);return result;
}
static Theorem table_map_selector(Tables*t,Symbol map,Symbol selector,Symbol projection,Symbol result,Theorem valid){
 Theorem normal=use(truth(t->g,four_color_normalization_identity(require_to_finite_map(t->s),map)),valid);
 Theorem projected=fol_object_congruence(normal,projection);
 Theorem law=equal_chain(eq_under(t->g,opened(selector,map,map)),projected);
 return match(law,eq_value(unary(selector,map),result));
}
static Theorem extra_table_value(Tables*t,Symbol table,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;
 Theorem length=conjunct(t->lengths,eq_value(unary(t->len,table),t->d));
 Theorem bound=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,length)),x,true));
 return four_color_bounded_value(t->s,table,x,member_number(t,x,member),bound);
}
static Theorem less_member(DefinitionState*s,Symbol a,Symbol b,Theorem less,Theorem normal){
 less=fol_rewrite(less,opened(four_color_structure_require(s,SC_LT),a,b));
 return rewrite(less,logic_eq_argument(sets.In,normal,a,true));
}
static Theorem table_connected(DefinitionState*s,bool indexed,Symbol target){
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);
 Symbol map=unary(four_color_structure_require(s,SC_MAP),t.data),dart=require_map_darts(s),root=boolean.False,
  parent=field(t.data,SC_PARENT),rank=field(t.data,SC_RANK),np=unary(t.norm,parent),nr=unary(t.norm,rank),at=t.graph;
 Theorem valid=truth(t.g,fact(s,indexed?"indexed-structure-map-valid":"structure-map-valid",X,X));
 valid=use(valid,logic_assume(t.g));
 Theorem carrier=table_map_selector(&t,map,dart,p0(context.Bvar0),t.d,valid);
 Theorem root_member=conjunct(t.lengths,term(t.lt,root,t.d));
 root_member=fol_rewrite(root_member,opened(t.lt,root,t.d));
 root_member=rewrite(root_member,logic_eq_argument(sets.In,t.number,root,true));
 root_member=rewrite(root_member,logic_eq_argument(sets.In,logic_eq_symmetry(carrier),root,true));
 Theorem rule=truth(t.g,fact(s,"component-ranked-cover",map,pair(root,pair(np,nr))));
 Symbol q=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And).y,x=fol_witness(q,false),h=both(t.g,set_in(x,unary(dart,map)));
 Theorem member=rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_weaken(h,carrier),x,true));
 Theorem row=table_row(&t,x,member);for(unsigned i=0;i<3;++i)row=logic_and_right(row);row=logic_and_left(row);
 Theorem condition=logic_and_right(row);Symbol same=eq_value(x,root),different=unary(boolean.Not,same),k=both(h,different);
 condition=logic_weaken(k,condition);
 ThmBody branches=view(view(get_thm(condition)->y,conditional.Ite).y,boolean.Pair);
 Theorem selected=ite_boolean_selection(same,branches.x,branches.y);
 Symbol formula=term(boolean.Or,both(same,branches.x),both(different,branches.y)),atoms[]={same,branches.x,branches.y};
 selected=kernel_chain(selected,fol_equal(get_thm(selected)->f,formula));
 condition=fol_rewrite(condition,selected);
 Theorem choose=boolean_tautology(term(boolean.Impl,both(different,formula),branches.y),3,atoms);
 condition=use(truth(k,choose),bool_implications_conjoin(logic_and_right(logic_assume(k)),condition));
 Symbol px=term(t.at,parent,x),rx=term(t.at,rank,x),rp=term(t.at,rank,px);
 Theorem px_member=less_member(s,px,t.d,logic_and_left(condition),logic_weaken(k,t.number));
 Theorem rx_member=less_member(s,rx,t.d,logic_weaken(k,logic_and_left(row)),logic_weaken(k,t.number));
 Theorem rx_number=member_number(&t,rx,rx_member);
 Theorem lower=less_member(s,rp,rx,logic_and_left(logic_and_right(condition)),number_normal(s,rx,rx_number));
 Theorem parent_value=extra_table_value(&t,parent,x,logic_weaken(k,member));
 Theorem rank_x=extra_table_value(&t,rank,x,logic_weaken(k,member));
 Theorem rank_p=extra_table_value(&t,rank,px,px_member);
 rank_p=equal_chain(rank_p,fol_object_congruence(parent_value,term(at,ctx_lift(nr),context.Bvar0)));
 lower=rewrite(lower,logic_eq_congruence(sets.In,rank_p,rank_x));
 Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)},projections[]={p0(p1(context.Bvar0)),p0(p1(p1(context.Bvar0))),p1(p1(p1(context.Bvar0)))};
 Theorem adj_changes[3];unsigned indices[]={0,2,1};
 for(unsigned i=0;i<3;++i){
  unsigned j=indices[i];Theorem selector=table_map_selector(&t,map,selectors[i],projections[i],t.fn[j],valid);
  Theorem value=table_value(&t,j,x,logic_weaken(k,member));
  value=equal_chain(value,fol_object_congruence(logic_eq_symmetry(logic_weaken(k,selector)),term(at,context.Bvar0,ctx_lift(x))));
  adj_changes[i]=logic_eq_congruence(equality_axioms.Eq,parent_value,value);
 }
 Theorem adjacent=logic_and_right(logic_and_right(condition));
 adjacent=rewrite(adjacent,logic_eq_congruence(boolean.Or,adj_changes[0],logic_eq_congruence(boolean.Or,adj_changes[1],adj_changes[2])));
 Theorem nonroot=logic_or_intro(bool_implications_conjoin(lower,adjacent),same,true);
 Symbol claim=get_thm(nonroot)->y;ThmBody disj=view(claim,boolean.Or);
 Theorem root_case=logic_or_intro(logic_and_right(logic_assume(both(h,same))),disj.y,false);
 Theorem each=logic_or_cases(truth(h,proof_symm(bool_or_complement(same))),root_case,nonroot);
 Theorem every=fol_all_intro(q,logic_curry(each));
 Theorem result=use(rule,bool_implications_conjoin(root_member,every));
 fol_fold_end(&row_scope);return result;
}
Theorem four_color_count_cardinality_operations(DefinitionState*s,Symbol op,Symbol test,bool intersection,Symbol target){
 Symbol rec=require_natural_recursion(s),card=require_cardinality(s),sel=require_select(s),nat=require_natural(s);
 (void)require_cardinal_theorem(s,cardinal_challenge("natural-filter-count"));
 if(intersection)(void)fact(s,"structure-occurrence-membership",X,Y);
 (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
 FolOperator ops[]={{rec,2,2},{test,0,2},{nat,0,1},{card,0,1},{sel,2,2}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Symbol g=unary(nat,X),body=term(test,context.Bvar0,ctx_lift(Y));
 Theorem normal=number_normal(s,X,logic_assume(g)),law=truth(g,cardinal_truth(s,"natural-filter-count",X,body));
 ThmBody eq=view(get_thm(law)->y,equality_axioms.Eq),rc=view(eq.y,rec);
 Symbol lifted=ctx_comp(body,ctx_keep(context.Tail));
 Theorem left=fol_object_congruence(normal,unary(card,term(sel,context.Bvar0,lifted)));
 Theorem right=fol_object_congruence(normal,term(rec,pair(boolean.False,context.Bvar0),ctx_comp(rc.y,ctx_keep(context.Tail))));
 law=equal_chain(logic_eq_symmetry(left),law);law=equal_chain(law,right);
 law=equal_chain(law,eq_under(g,proof_symm(opened(op,X,Y))));
 law=logic_eq_symmetry(law);
 if(intersection){
  Symbol first=p0(Y),second=p1(Y),value=term(four_color_structure_require(s,SC_AT),ctx_lift(first),context.Bvar0);
  Theorem meaning=fact(s,"structure-occurrence-membership",ctx_lift(second),value);ThmBody equality=view(get_thm(meaning)->f,equality_axioms.Eq);
  meaning=eq_eliminate(proof_as_application(meaning,equality_axioms.Eq,equality.x,equality.y));
  meaning=kernel_chain(opened(test,context.Bvar0,ctx_lift(Y)),meaning);
  Theorem selection=proof_congruence(sel,proof_refl(X),meaning);
  law=equal_chain(law,eq_under(g,proof_diagonal_congruence(card,selection)));
 }
 law=match(law,view(get_thm(opened(target,X,Y))->f,boolean.Impl).y);
 fol_operators_end(folds,5);return law;
}
static Theorem count_cardinality(DefinitionState*s,unsigned count,unsigned row,Symbol target){
 Symbol op=four_color_structure_require(s,count),test=four_color_structure_require(s,row);
 return four_color_count_cardinality_operations(s,op,test,count==SC_INTER,target);
}
static Theorem natural_member(DefinitionState*s,Symbol n,Symbol x,Theorem nn,Theorem xn){
 return use(truth(get_thm(xn)->x,set_fact(s,"nat-member",n,x)),bool_implications_conjoin(nn,xn));
}
static Theorem natural_ordinal(DefinitionState*s,Symbol x,Theorem number){return logic_and_left(fol_rewrite(number,opened(require_natural(s),x,x)));}
/* j in i in n implies both j in n and ordSucc(j) in n. */
static Theorem interior_successor(DefinitionState*s,Symbol n,Symbol i,Symbol j,Theorem nn,Theorem im,Theorem jm,Theorem*old){
 Symbol g=get_thm(jm)->x,succ=require_successor(s),sj=unary(succ,j);
 Theorem ni=natural_member(s,n,i,nn,im),nj=natural_member(s,i,j,ni,jm);
 Theorem on=natural_ordinal(s,n,nn),oi=natural_ordinal(s,i,ni),oj=natural_ordinal(s,j,nj);
 Theorem trans=logic_and_left(fol_rewrite(on,opened(require_ordinal(s),n,n)));
 trans=match(trans,set_subset(set_bigunion(n),n));im=match(im,set_in(i,n));jm=match(jm,set_in(j,i));
 *old=set_theory_transitive_member(n,i,j,trans,im,jm);
 Theorem compare=use(truth(g,set_fact(s,"ordinal-successor-comparison",j,i)),bool_implications_conjoin(oj,oi));
 Theorem choices=rewrite(jm,logic_eq_symmetry(compare));
 Theorem membership=set_fact(s,"successor-membership",i,sj);ThmBody eq=view(get_thm(membership)->f,equality_axioms.Eq);
 membership=eq_eliminate(proof_as_application(membership,equality_axioms.Eq,eq.x,eq.y));
 choices=fol_rewrite(choices,membership);ThmBody arms=view(get_thm(choices)->y,boolean.Or);
 Symbol left=both(g,arms.x),right=both(g,arms.y);
 Theorem lt=set_theory_transitive_member(n,i,sj,logic_weaken(left,trans),logic_weaken(left,im),logic_and_right(logic_assume(left)));
 Theorem rt=rewrite(logic_weaken(right,im),logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(right))),n,false));
 return logic_or_cases(choices,lt,rt);
}
static Theorem conditional_no(Symbol c,Symbol yes,Symbol no){
 Symbol neg=unary(boolean.Not,c);
 Theorem t=ite_rewrite(proof_refl(neg),proof_symm(ite_swap(c,no,yes)),proof_refl(no));
 t=kernel_chain(kernel_chain(t,ite_same_then(neg,no,yes,no)),ite_diagonal(neg,no));
 return conditional_predicate_with_round(conditional_selection(neg,ite(c,yes,no),no,t),logic_proposition(neg));
}
static Theorem cycle_index(DefinitionState*s,Symbol target){
 const char*deps[]={"nat-member","ordinal-zero-order","ordinal-successor-comparison","successor-membership","membership-irreflexive"};
 for(unsigned i=0;i<5;++i)(void)require_set_theory_theorem(s,set_theory_challenge(deps[i]));
 (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("orbit-sequence-reachable"));
 (void)cycle_meaning(s);
 Symbol row=four_color_structure_require(s,SC_CYCLE_ROW),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),norm=require_to_list(s),cl=require_closed_under(s),orb=require_finite_orbit(s),graph=require_graph_apply(s),su=require_natural_successor(s),succ=require_successor(s),lt=four_color_structure_require(s,SC_LT);
 FolOperator ops[]={{row,0,2},{at,0,2},{len,0,1},{norm,0,1},{cl,0,2},{orb,0,2},{graph,0,2},{su,0,1},{succ,0,1},{require_natural(s),0,1},{require_ordinal(s),0,1},{lt,0,2}};
 FolFold folds[12];fol_operators_begin(folds,12,ops);
 Symbol c=p0(X),p=p1(X),n=unary(len,c),d=unary(len,p),f=unary(norm,p),seq=unary(norm,c),g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;
 Theorem given=logic_assume(g),checked=logic_and_left(given),rest=logic_and_right(given),closed=logic_and_left(rest),index=logic_and_right(rest);
 checked=fol_rewrite(checked,proof_template_instantiate(cycle_meaning(s),c,p));
 Theorem nn=truth(g,list_truth(s,"list-length-natural",c,Y)),dn=truth(g,list_truth(s,"list-length-natural",p,Y)),dnormal=number_normal(s,d,dn),ni=natural_member(s,n,Y,nn,index);
 Theorem zero_rule=use(truth(g,set_fact(s,"ordinal-zero-order",n,Y)),natural_ordinal(s,n,nn));
 Theorem zero=rewrite(logic_and_left(checked),logic_eq_symmetry(zero_rule)),rows=logic_and_right(checked);
 Theorem row0=use(fol_all_eliminate(rows,boolean.False),zero);row0=fol_rewrite(row0,opened(row,boolean.False,pair(c,p)));
 Symbol head=term(at,c,boolean.False);Theorem hd=less_member(s,head,d,logic_and_left(row0),dnormal);
 Theorem zero_nat=truth(g,set_fact(s,"nat-zero",X,Y));
 Theorem head_value=four_color_bounded_value(s,c,boolean.False,zero_nat,zero);
 hd=rewrite(hd,logic_eq_argument(sets.In,head_value,d,false));
 Theorem rule=truth(g,fact(s,"orbit-sequence-reachable",pair(d,f),pair(Y,seq)));
 Symbol rq=view(view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And).y,boolean.And).y;
 rq=view(rq,boolean.And).y;Symbol j=fol_witness(rq,false),h=both(g,set_in(j,Y));
 Theorem jn,sjn=interior_successor(s,n,Y,j,logic_weaken(h,nn),logic_weaken(h,index),logic_and_right(logic_assume(h)),&jn);
 Theorem nj=natural_member(s,n,j,logic_weaken(h,nn),jn);Symbol sj=unary(succ,j),nsj=unary(su,j);
 Theorem next_normal=equal_chain(eq_under(h,opened(su,j,j)),fol_object_congruence(number_normal(s,j,nj),unary(succ,context.Bvar0)));
 Theorem next_in=rewrite(sjn,logic_eq_argument(sets.In,logic_eq_symmetry(next_normal),n,false));
 Symbol eqn=eq_value(nsj,n),bad=both(h,eqn);
 Theorem self=rewrite(logic_weaken(bad,next_in),logic_eq_argument(sets.In,logic_and_right(logic_assume(bad)),n,false));
 Theorem contradiction=logic_contradiction(self,truth(bad,set_fact(s,"membership-irreflexive",n,Y)),boolean.False);
 Theorem unequal=logic_curry(contradiction);Symbol atoms[]={eqn};
 unequal=fol_rewrite(unequal,boolean_equation(term(boolean.Impl,eqn,boolean.False),unary(boolean.Not,eqn),1,atoms));
 Theorem unwrap=use(truth(h,conditional_no(eqn,boolean.False,nsj)),unequal);unwrap=equal_chain(unwrap,next_normal);
 Theorem rj=use(fol_all_eliminate(logic_weaken(h,rows),j),jn);rj=fol_rewrite(rj,opened(row,j,pair(c,p)));
 Symbol v=term(at,c,j);Theorem vd=less_member(s,v,d,logic_and_left(rj),logic_weaken(h,dnormal));
 Theorem nv=natural_member(s,d,v,logic_weaken(h,dn),vd);
 Theorem equation=logic_and_right(logic_and_right(rj));
 equation=equal_chain(equation,fol_object_congruence(unwrap,term(at,ctx_lift(c),context.Bvar0)));
 Theorem ns=natural_member(s,n,sj,logic_weaken(h,nn),sjn),end=four_color_bounded_value(s,c,sj,ns,sjn);
 equation=equal_chain(equation,end);
 Theorem start=four_color_bounded_value(s,p,v,nv,vd),jvalue=four_color_bounded_value(s,c,j,nj,jn);
 start=equal_chain(start,fol_object_congruence(jvalue,term(graph,ctx_lift(f),context.Bvar0)));
 equation=equal_chain(logic_eq_symmetry(start),equation);
 Theorem all=fol_all_intro(rq,logic_curry(equation));
 Theorem result=use(rule,bool_implications_conjoin(ni,bool_implications_conjoin(closed,bool_implications_conjoin(hd,all))));
 Theorem ivalue=four_color_bounded_value(s,c,Y,ni,index);
 result=rewrite(result,logic_eq_argument(sets.In,logic_eq_symmetry(ivalue),term(orb,pair(d,f),term(graph,seq,boolean.False)),false));
 Theorem root=fol_object_congruence(logic_eq_symmetry(head_value),term(orb,ctx_lift(pair(d,f)),context.Bvar0));
 result=rewrite(result,logic_eq_argument(sets.In,root,term(at,c,Y),true));
 fol_operators_end(folds,12);return result;
}
static Theorem refute_last(Theorem contradiction){
 ThmBody guard=view(get_thm(contradiction)->x,boolean.And);Theorem t=logic_curry(contradiction);
 return fol_rewrite(t,boolean_equation(term(boolean.Impl,guard.y,boolean.False),unary(boolean.Not,guard.y),1,&guard.y));
}
static Theorem occurrence_index(DefinitionState*s,Symbol c,Symbol x,Theorem has,Symbol*index){
 Symbol g=get_thm(has)->x,n=unary(require_list_length(s),c),at=four_color_structure_require(s,SC_AT),row=four_color_structure_require(s,SC_COUNT_ROW),card=require_cardinality(s),body=eq_value(term(at,ctx_lift(c),context.Bvar0),ctx_lift(x)),selected=set_select(n,body);
 Theorem number=truth(g,list_truth(s,"list-length-natural",c,Y));
 Theorem count=use(truth(g,fact(s,"structure-occurrence-cardinality",n,pair(c,x))),number);
 FolFold unfold;fol_unfold_begin(&unfold,row);count=match(count,eq_value(term(four_color_structure_require(s,SC_COUNT),n,pair(c,x)),unary(card,selected)));fol_fold_end(&unfold);
 has=rewrite(has,fol_object_congruence(count,unary(boolean.Not,eq_value(context.Bvar0,boolean.False))));
 Symbol empty=eq_value(selected,boolean.False),h=both(g,empty);
 Theorem zero=fol_object_congruence(logic_and_right(logic_assume(h)),unary(card,context.Bvar0));
 zero=equal_chain(zero,truth(h,cardinal_truth(s,"cardinality-empty",X,Y)));
 Theorem notempty=refute_last(logic_contradiction(zero,logic_weaken(h,has),boolean.False));
 Theorem member=use(truth(g,set_nonempty_member(selected)),notempty);*index=set_nonempty_witness(selected);
 member=fol_rewrite(member,set_select_membership(*index,n,body));
 return fol_rewrite(member,proof_congruence(boolean.And,proof_refl(set_in(*index,n)),fol_evaluate(*index,body)));
}
static Theorem cycle_member(DefinitionState*s,Symbol target){
 (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("structure-occurrence-cardinality"));
 (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("structure-cycle-index-orbit"));
 (void)require_cardinal_theorem(s,cardinal_challenge("cardinality-empty"));
 Symbol cycle=four_color_structure_require(s,SC_CYCLE),at=four_color_structure_require(s,SC_AT),count=four_color_structure_require(s,SC_COUNT),len=require_list_length(s),cl=require_closed_under(s),orb=require_finite_orbit(s);
 FolOperator ops[]={{cycle,0,2},{at,0,2},{count,0,2},{len,0,1},{cl,0,2},{orb,0,2},{require_to_list(s),0,1},{require_natural(s),0,1},{require_cardinality(s),0,1},{require_select(s),2,2}};FolFold folds[10];fol_operators_begin(folds,10,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,c=p0(X),p=p1(X),i;
 Theorem given=logic_assume(g),rest=logic_and_right(given),found=occurrence_index(s,c,Y,logic_and_right(rest),&i);
 Theorem reachable=use(truth(g,fact(s,"structure-cycle-index-orbit",pair(c,p),i)),bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),logic_and_left(found))));
 Symbol orbit=term(orb,pair(unary(len,p),unary(require_to_list(s),p)),term(at,c,boolean.False));
 reachable=rewrite(reachable,logic_eq_argument(sets.In,logic_and_right(found),orbit,false));
 fol_operators_end(folds,10);return reachable;
}
typedef struct {DefinitionState*s;Symbol data,g,d,table[3],fn[3],len,at,graph,row;Theorem number,normal,length[3],rows,permutation,closed,finite,invariant;} OrbitTable;
static Theorem ot_row(OrbitTable*v,Symbol x,Theorem member){
 Theorem row=use(fol_all_eliminate(logic_weaken(get_thm(member)->x,v->rows),x),member);
 return fol_rewrite(row,opened(v->row,x,v->data));
}
static Theorem ot_natural(OrbitTable*v,Symbol x,Theorem member){return natural_member(v->s,v->d,x,logic_weaken(get_thm(member)->x,v->number),member);}
static Theorem ot_value(OrbitTable*v,unsigned i,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;Theorem bound=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,v->length[i])),x,true));
 return four_color_bounded_value(v->s,v->table[i],x,ot_natural(v,x,member),bound);
}
static Theorem ot_next(OrbitTable*v,Symbol x,Theorem member){return less_member(v->s,term(v->at,v->table[0],x),v->d,logic_and_left(ot_row(v,x,member)),logic_weaken(get_thm(member)->x,v->normal));}
static Theorem ot_invariant(OrbitTable*v){
 Symbol body=eq_value(term(v->graph,ctx_lift(v->fn[1]),term(v->graph,ctx_lift(v->fn[0]),context.Bvar0)),term(v->graph,ctx_lift(v->fn[1]),context.Bvar0));
 Symbol q=quant_all_implies(set_in(context.Bvar0,ctx_lift(v->d)),body),x=fol_witness(q,false),h=both(v->g,set_in(x,v->d));
 Theorem member=logic_and_right(logic_assume(h)),row=ot_row(v,x,member);row=logic_and_right(logic_and_right(logic_and_right(row)));row=logic_and_left(row);
 Symbol px=term(v->at,v->table[0],x);Theorem pm=ot_next(v,x,member),left=ot_value(v,1,px,pm),right=ot_value(v,1,x,member);
 left=equal_chain(left,fol_object_congruence(ot_value(v,0,x,member),term(v->graph,ctx_lift(v->fn[1]),context.Bvar0)));
 Theorem eq=equal_chain(equal_chain(logic_eq_symmetry(left),row),right);
 return fol_all_intro(q,logic_curry(eq));
}
static Theorem ot_subset_member(OrbitTable*v,Symbol root,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x,o=term(require_finite_orbit(v->s),pair(v->d,v->fn[0]),root);
 Theorem subset=truth(g,fact(v->s,"orbit-subset",pair(v->d,v->fn[0]),root));
 return use(use(truth(g,set_subset_eliminate(x,o,v->d)),subset),member);
}
static Theorem ot_same_cycle(OrbitTable*v,Symbol root,Symbol z,Theorem root_member,Theorem member){
 Symbol g=get_thm(member)->x;Theorem law=truth(g,fact(v->s,"orbit-invariant",pair(v->d,v->fn[0]),pair(v->fn[1],root)));
 law=use(law,bool_implications_conjoin(logic_weaken(g,v->closed),bool_implications_conjoin(logic_weaken(g,root_member),logic_weaken(g,v->invariant))));
 Theorem same=use(fol_all_eliminate(law,z),member),zd=ot_subset_member(v,root,z,member);
 same=equal_chain(ot_value(v,1,z,zd),same);
 return equal_chain(same,logic_eq_symmetry(ot_value(v,1,root,logic_weaken(g,root_member))));
}
static Theorem conditional_yes(Symbol c,Symbol yes,Symbol no){
 Theorem t=kernel_chain(ite_same_then(c,yes,no,yes),ite_diagonal(c,yes));
 return conditional_predicate_with_round(conditional_selection(c,ite(c,yes,no),yes,t),logic_proposition(c));
}
static Theorem natural_finite(DefinitionState*s,Symbol n,Theorem natural){
 Symbol g=get_thm(natural)->x;Theorem nc=use(truth(g,cardinal_natural_value(s,n)),natural);
 Theorem finite=rewrite(natural,fol_object_congruence(logic_eq_symmetry(nc),unary(require_natural(s),context.Bvar0)));
 return fol_rewrite_reverse(finite,opened(require_finite(s),n,n));
}
static OrbitTable orbit_table_checked(DefinitionState*s,Symbol data,Theorem check_fact){
 OrbitTable v={.s=s,.data=data,.g=get_thm(check_fact)->x,.len=require_list_length(s),
  .at=four_color_structure_require(s,SC_AT),.graph=require_graph_apply(s),.row=four_color_orbit_structure_require(s,OC_ROW)};
 Symbol normal=require_to_list(s),check=four_color_orbit_structure_require(s,OC_TABLE_CHECK);
 v.table[0]=p0(data);v.table[1]=p0(p1(data));v.table[2]=p1(p1(data));
 for(unsigned i=0;i<3;++i)v.fn[i]=unary(normal,v.table[i]);
 v.d=unary(v.len,v.table[0]);
 Theorem checked=fol_rewrite(check_fact,opened(check,data,data));
 v.length[0]=truth(v.g,eq_reflexive(v.d));v.length[1]=logic_and_left(checked);v.length[2]=logic_and_left(logic_and_right(checked));
 v.number=truth(v.g,list_truth(s,"list-length-natural",v.table[0],Y));v.normal=number_normal(s,v.d,v.number);v.finite=natural_finite(s,v.d,v.number);
 v.rows=all_rows(s,four_color_orbit_structure_require(s,OC_ALL),v.row,v.d,data,logic_and_right(logic_and_right(checked)),v.number);
 return v;
}
static OrbitTable orbit_table_setup(DefinitionState*s,Symbol target){
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;
 Theorem given=logic_assume(g);
 OrbitTable v=orbit_table_checked(s,X,logic_and_left(given));
 v.permutation=logic_and_left(logic_and_right(given));
 v.closed=use(truth(v.g,fact(s,"permutation-closed-carrier",v.d,v.fn[0])),v.permutation);
 v.invariant=ot_invariant(&v);
 return v;
}
static Theorem indexed_head(DefinitionState*s,Symbol target,bool position){
 const char*deps[]={"orbit-predecessor","orbit-self","orbit-invariant","orbit-subset","permutation-closed-carrier"};
 for(unsigned i=0;i<5;++i)(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(deps[i]));
 (void)set_theory_rank_descent(s,X,Y);(void)cardinal_natural_value(s,X);
 (void)require_set_theory_theorem(s,set_theory_challenge("successor-membership"));
 (void)require_list_theorem(s,list_challenge("natural-and-fold-round"));(void)require_list_theorem(s,list_challenge("natural-and-fold-round-map"));
 OrbitTable v={.s=s,.data=X,.len=require_list_length(s),.at=four_color_structure_require(s,SC_AT),.graph=require_graph_apply(s),.row=four_color_orbit_structure_require(s,OC_ROW)};
 Symbol normal=require_to_list(s),orb=require_finite_orbit(s),nat=require_natural(s),su=require_natural_successor(s),succ=require_successor(s);
 FolOperator ops[]={{v.len,0,1},{v.at,0,2},{v.graph,0,2},{v.row,0,2},{normal,0,1},{orb,0,2},{nat,0,1},{su,0,1},{succ,0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_closed_under(s),0,2}};FolFold folds[12];fol_operators_begin(folds,12,ops);
 v=orbit_table_setup(s,target);Theorem root_member=logic_and_right(logic_and_right(logic_assume(v.g)));
 Symbol o=term(orb,pair(v.d,v.fn[0]),Y),head=term(v.at,term(v.at,v.table[1],Y),boolean.False),goal=position?both(set_in(head,o),eq_value(term(v.at,v.table[2],head),boolean.False)):set_in(head,o),absent=unary(boolean.Not,goal),g=both(v.g,absent);
 Theorem descent=truth(g,set_theory_rank_descent(s,o,v.fn[2]));Symbol q=view(get_thm(descent)->y,boolean.Impl).x,z=fol_witness(q,false),h=both(g,set_in(z,o));
 Theorem zm=logic_and_right(logic_assume(h)),zd=ot_subset_member(&v,Y,z,zm),rz=ot_row(&v,z,zd);
 Symbol cz=term(v.at,v.table[1],z),pz=term(v.at,v.table[2],z),iszero=eq_value(pz,boolean.False),bad=both(h,iszero);
 Theorem decode=logic_and_left(logic_and_right(logic_and_right(rz)));
 Theorem at_zero=fol_object_congruence(logic_and_right(logic_assume(bad)),term(v.at,ctx_lift(cz),context.Bvar0));
 Theorem ishead=equal_chain(logic_eq_symmetry(logic_weaken(bad,decode)),at_zero);
 Theorem cycles=ot_same_cycle(&v,Y,z,root_member,zm);
 ishead=equal_chain(ishead,fol_object_congruence(logic_weaken(bad,cycles),term(v.at,context.Bvar0,boolean.False)));
 Theorem inhead=rewrite(logic_weaken(bad,zm),logic_eq_argument(sets.In,ishead,o,false));
 if(position){Theorem zero=equal_chain(fol_object_congruence(logic_eq_symmetry(ishead),term(v.at,ctx_lift(v.table[2]),context.Bvar0)),logic_and_right(logic_assume(bad)));inhead=bool_implications_conjoin(inhead,zero);}
 Theorem nonzero=refute_last(logic_contradiction(inhead,logic_extract(bad,absent),boolean.False));
 Theorem pred=use(truth(h,fact(s,"orbit-predecessor",pair(v.d,v.fn[0]),pair(Y,z))),bool_implications_conjoin(logic_weaken(h,v.finite),bool_implications_conjoin(logic_weaken(h,v.permutation),zm)));
 Symbol y=fol_witness(get_thm(pred)->y,true);pred=fol_exists_eliminate(pred);Theorem ym=logic_and_left(pred),yd=ot_subset_member(&v,Y,y,ym),ry=ot_row(&v,y,yd),pyz=equal_chain(ot_value(&v,0,y,yd),logic_and_right(pred));
 Symbol cy=term(v.at,v.table[1],y),py=term(v.at,v.table[2],y),n=unary(v.len,cy),next=unary(su,py),wrap=eq_value(next,n);
 Theorem step=logic_and_right(logic_and_right(logic_and_right(logic_and_right(ry))));
 Theorem posz=fol_object_congruence(pyz,term(v.at,ctx_lift(v.table[2]),context.Bvar0));step=equal_chain(logic_eq_symmetry(posz),step);
 bad=both(h,wrap);Theorem zero=equal_chain(logic_weaken(bad,step),use(truth(bad,conditional_yes(wrap,boolean.False,next)),logic_and_right(logic_assume(bad))));
 Theorem nowrap=refute_last(logic_contradiction(zero,logic_weaken(bad,nonzero),boolean.False));
 step=equal_chain(step,use(truth(h,conditional_no(wrap,boolean.False,next)),nowrap));
 Theorem nn=truth(h,list_truth(s,"list-length-natural",cy,Y)),bound=less_member(s,py,n,logic_and_left(logic_and_right(ry)),number_normal(s,n,nn)),ny=natural_member(s,n,py,nn,bound);
 Theorem next_eq=equal_chain(eq_under(h,opened(su,py,py)),fol_object_congruence(number_normal(s,py,ny),unary(succ,context.Bvar0)));
 Theorem self=logic_or_intro(truth(h,eq_reflexive(py)),set_in(py,py),true),membership=set_fact(s,"successor-membership",py,py);ThmBody me=view(get_thm(membership)->f,equality_axioms.Eq);membership=eq_eliminate(proof_as_application(membership,equality_axioms.Eq,me.x,me.y));
 self=fol_rewrite_reverse(self,membership);self=rewrite(self,logic_eq_argument(sets.In,logic_eq_symmetry(next_eq),py,true));self=rewrite(self,logic_eq_argument(sets.In,logic_eq_symmetry(step),py,true));
 self=rewrite(self,logic_eq_congruence(sets.In,ot_value(&v,2,y,yd),ot_value(&v,2,z,zd)));
 Symbol conclusion=view(get_thm(fol_evaluate(z,fol_body(q,false)))->f,boolean.Impl).y;FolFold raw;fol_unfold_begin(&raw,v.graph);
 Theorem witness=fol_exists_intro(conclusion,y,bool_implications_conjoin(ym,self));fol_fold_end(&raw);
 Theorem empty=use(descent,fol_all_intro(q,logic_curry(witness)));
 Theorem root=use(truth(g,fact(s,"orbit-self",pair(v.d,v.fn[0]),Y)),logic_weaken(g,root_member));root=rewrite(root,logic_eq_argument(sets.In,empty,Y,true));root=fol_rewrite(root,set_empty(Y));
 Theorem answer=refute_last(root);answer=fol_rewrite_reverse(answer,proof_equation(proof_instantiate(boolean.involution,goal,Y)));
 fol_operators_end(folds,12);return answer;
}
/* The same representative argument consumes dense cycle membership or indexed
 * positions. Only that local witness adapter differs. */
typedef struct {Tables*t;unsigned i;bool indexed;Symbol orbit_table,body,h,input;Theorem finite,perm,closed,index_check;OrbitTable indexed_view;} Head;
static Theorem head_value(Head*,Symbol,Theorem);
static Symbol head_expression(Head*v,Symbol x){
 Tables*t=v->t;if(v->i)return term(t->at,term(t->at,v->orbit_table,x),boolean.False);
 Symbol e=term(t->at,t->tables[0],x);return ite(set_in(e,x),x,e);
}
static Theorem edge_properties(Head*v,Symbol x,Theorem member){
 Theorem row=logic_and_left(logic_and_right(table_row(v->t,x,member)));
 return logic_and_right(logic_and_right(logic_and_right(row)));
}
static Theorem edge_head_member(Head*v,Symbol x,Theorem member){
 Tables*t=v->t;Symbol g=get_thm(member)->x,e=term(t->at,t->tables[0],x),c=set_in(e,x),nc=unary(boolean.Not,c),o=term(require_finite_orbit(t->s),pair(t->d,t->fn[0]),x);
 Theorem self=use(truth(g,fact(t->s,"orbit-self",pair(t->d,t->fn[0]),x)),member);
 Theorem closed=use(truth(g,fact(t->s,"orbit-closed",pair(t->d,t->fn[0]),x)),logic_weaken(g,v->closed));closed=fol_rewrite(closed,opened(require_closed_under(t->s),o,t->fn[0]));
 Theorem next=use(fol_all_eliminate(closed,x),self);next=rewrite(next,logic_eq_argument(sets.In,logic_eq_symmetry(table_value(t,0,x,member)),o,false));
 Theorem branches[2];Symbol conditions[]={c,nc};
 for(unsigned k=0;k<2;++k){Symbol h=both(g,conditions[k]);Theorem eq=use(truth(h,k?conditional_no(c,x,e):conditional_yes(c,x,e)),logic_and_right(logic_assume(h)));
  branches[k]=rewrite(logic_weaken(h,k?next:self),logic_eq_argument(sets.In,logic_eq_symmetry(eq),o,false));}
 Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(c))),branches[0],branches[1]);
 return rewrite(result,logic_eq_argument(sets.In,logic_eq_symmetry(head_value(v,x,member)),o,false));
}
static Theorem edge_head_invariant(Head*v,Symbol x,Theorem member){
 Tables*t=v->t;DefinitionState*s=t->s;Symbol g=get_thm(member)->x,e=term(t->at,t->tables[0],x),c=set_in(e,x),nc=unary(boolean.Not,c),back=set_in(x,e);
 Theorem properties=edge_properties(v,x,member),different=logic_and_left(properties),involution=logic_and_left(logic_and_right(properties)),em=table_bound(t,0,x,member);
 Theorem xn=member_number(t,x,member),en=member_number(t,e,em);
 Theorem comparison=use(truth(g,set_fact(s,"ordinal-comparison",e,x)),bool_implications_conjoin(natural_ordinal(s,e,en),natural_ordinal(s,x,xn))),asym=truth(g,set_fact(s,"membership-asymmetric",e,x));
 Theorem changed=fol_object_congruence(involution,ite(set_in(context.Bvar0,ctx_lift(e)),ctx_lift(e),context.Bvar0));
 changed=match(changed,eq_value(head_expression(v,e),ite(back,e,x)));
 Theorem branches[2];Symbol conditions[]={c,nc};
 for(unsigned k=0;k<2;++k){Symbol h=both(g,conditions[k]),wanted=k?back:unary(boolean.Not,back);Theorem facts=bool_implications_conjoin(logic_and_right(logic_assume(h)),bool_implications_conjoin(logic_weaken(h,comparison),bool_implications_conjoin(logic_weaken(h,different),logic_weaken(h,asym))));
  Symbol atoms[]={c,back,eq_value(e,x)};Theorem status=use(truth(h,boolean_tautology(term(boolean.Impl,get_thm(facts)->y,wanted),3,atoms)),facts);
  Theorem a=equal_chain(logic_weaken(h,changed),use(truth(h,k?conditional_yes(back,e,x):conditional_no(back,e,x)),status));
  Theorem b=use(truth(h,k?conditional_no(c,x,e):conditional_yes(c,x,e)),logic_and_right(logic_assume(h)));
  branches[k]=equal_chain(a,logic_eq_symmetry(b));
 }
 Theorem eq=logic_or_cases(truth(g,proof_symm(bool_or_complement(c))),branches[0],branches[1]);
 eq=equal_chain(equal_chain(head_value(v,e,em),eq),logic_eq_symmetry(head_value(v,x,member)));
 Theorem change=fol_object_congruence(table_value(t,0,x,member),term(t->graph,ctx_lift(v->h),context.Bvar0));
 return equal_chain(logic_eq_symmetry(change),eq);
}
static Theorem edge_fixed(Head*v,Symbol x,Theorem member){
 Tables*t=v->t;Symbol g=get_thm(member)->x,e=term(t->at,t->tables[0],x),c=set_in(e,x),head=head_expression(v,x),fixed=eq_value(head,x),notc=unary(boolean.Not,c);
 Symbol h=both(g,c);Theorem back=use(truth(h,conditional_yes(c,x,e)),logic_and_right(logic_assume(h)));back=logic_curry(back);
 h=both(g,fixed);Symbol bad=both(h,notc);Theorem eq=use(truth(bad,conditional_no(c,x,e)),logic_and_right(logic_assume(bad)));
 eq=equal_chain(logic_eq_symmetry(eq),logic_extract(bad,fixed));
 Theorem different=logic_weaken(bad,logic_and_left(edge_properties(v,x,member))),contra=logic_contradiction(eq,different,boolean.False),notnot=refute_last(contra);
 Theorem forward=fol_rewrite_reverse(notnot,proof_equation(proof_instantiate(boolean.involution,c,Y)));forward=logic_curry(forward);
 Theorem eqc=logic_equivalence(forward,back);
 Theorem value=fol_object_congruence(head_value(v,x,member),eq_value(context.Bvar0,ctx_lift(x)));value=equal_chain(value,eqc);
 Theorem normal=number_normal(t->s,x,member_number(t,x,member));
 Theorem bound=fol_object_congruence(logic_eq_symmetry(normal),set_in(ctx_lift(e),context.Bvar0));
 return equal_chain(value,bound);
}
static Theorem head_value(Head*v,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;Theorem a=use(truth(g,fun_graph_value(v->t->s,v->t->d,v->body,x)),member);
 a=equal_chain(a,eq_under(g,fol_value(x,v->body)));
 FolFold raw;fol_unfold_begin(&raw,v->t->graph);a=match(a,eq_value(term(v->t->graph,v->h,x),head_expression(v,x)));fol_fold_end(&raw);return a;
}
static Theorem head_in_orbit(Head*v,Symbol x,Theorem member){
 if(!v->i)return edge_head_member(v,x,member);
 Tables*t=v->t;DefinitionState*s=t->s;Symbol g=get_thm(member)->x,head=term(t->at,term(t->at,v->orbit_table,x),boolean.False);Theorem result;
 if(v->indexed){
  Theorem m=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,t->length[v->i])),x,true));
  result=use(truth(g,fact(s,"indexed-orbit-head",v->input,x)),bool_implications_conjoin(logic_weaken(g,v->index_check),bool_implications_conjoin(logic_weaken(g,v->perm),m)));
 }else{
  Theorem row=logic_and_left(logic_and_right(logic_and_right(table_row(t,x,member))));
  Theorem cycle=v->i==2?logic_and_left(row):logic_and_left(logic_and_right(row));
  Theorem has=logic_and_right(logic_and_right(row));has=v->i==2?logic_and_left(has):logic_and_left(logic_and_right(has));
  Symbol c=term(t->at,v->orbit_table,x);
  Theorem closed=rewrite(logic_weaken(g,v->closed),fol_object_congruence(logic_eq_symmetry(logic_weaken(g,t->length[v->i])),term(require_closed_under(s),context.Bvar0,ctx_lift(t->fn[v->i]))));
  result=use(truth(g,fact(s,"structure-cycle-member-orbit",pair(c,t->tables[v->i]),x)),bool_implications_conjoin(cycle,bool_implications_conjoin(closed,has)));
  result=use(truth(g,fact(s,"orbit-symmetric",pair(unary(t->len,t->tables[v->i]),t->fn[v->i]),pair(head,x))),bool_implications_conjoin(logic_weaken(g,v->finite),bool_implications_conjoin(logic_weaken(g,v->perm),result)));
 }
 Theorem carrier=fol_object_congruence(logic_weaken(g,t->length[v->i]),term(require_finite_orbit(s),pair(context.Bvar0,ctx_lift(t->fn[v->i])),ctx_lift(x)));
 result=rewrite(result,logic_eq_argument(sets.In,carrier,head,true));
 return rewrite(result,logic_eq_argument(sets.In,logic_eq_symmetry(head_value(v,x,member)),term(require_finite_orbit(s),pair(t->d,t->fn[v->i]),x),false));
}
static Theorem head_invariant(Head*v,Symbol x,Theorem member){
 if(!v->i)return edge_head_invariant(v,x,member);
 Tables*t=v->t;Symbol g=get_thm(member)->x,next=term(t->at,t->tables[v->i],x);Theorem eq;
 if(v->indexed){
  Theorem m=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,t->length[v->i])),x,true));
  eq=logic_and_left(logic_and_right(logic_and_right(logic_and_right(ot_row(&v->indexed_view,x,m)))));
  eq=fol_object_congruence(eq,term(t->at,context.Bvar0,boolean.False));
 }else{Theorem row=logic_and_left(table_row(t,x,member));eq=v->i==2?logic_and_left(row):logic_and_right(row);}
 Theorem nextmember=table_bound(t,v->i,x,member),left=head_value(v,next,nextmember),right=head_value(v,x,member);
 eq=equal_chain(equal_chain(left,eq),logic_eq_symmetry(right));
 Theorem change=fol_object_congruence(table_value(t,v->i,x,member),term(t->graph,ctx_lift(v->h),context.Bvar0));
 return equal_chain(logic_eq_symmetry(change),eq);
}
static const char *head_cardinality_law(unsigned i){
 return i==2?"structure-node-head-cardinality":i==1?"structure-face-head-cardinality":"structure-edge-head-cardinality";
}
static Theorem head_count_rows(Tables *table,bool indexed,unsigned i,Theorem map_valid,Symbol positions,Theorem index_check){
 Tables t=*table;DefinitionState*s=t.s;
 Symbol at=t.at,len=t.len,graph=t.graph,card=require_cardinality(s),perm=require_permutation_on(s),row=four_color_orbit_structure_require(s,OC_ROW);
 Head v={.t=&t,.i=i,.indexed=indexed};v.orbit_table=field(t.data,i==2?SC_NODE_ORBITS:SC_FACE_ORBITS);
 v.body=i?term(at,term(at,ctx_lift(v.orbit_table),context.Bvar0),boolean.False):ite(set_in(term(at,ctx_lift(t.tables[0]),context.Bvar0),context.Bvar0),context.Bvar0,term(at,ctx_lift(t.tables[0]),context.Bvar0));v.h=fun_graph(s,t.d,v.body);
 Symbol map=unary(four_color_structure_require(s,SC_MAP),t.data);Theorem valid=map_valid;
 valid=fol_rewrite(valid,opened(require_is_finite_map(s),map,map));
 v.finite=match(logic_and_left(valid),unary(require_finite(s),t.d));Theorem permissions=logic_and_right(valid);if(i)permissions=logic_and_right(permissions);v.perm=i==0?logic_and_left(permissions):i==2?logic_and_left(permissions):logic_and_left(logic_and_right(permissions));v.perm=match(v.perm,term(perm,t.d,t.fn[i]));
 v.closed=table_closed(&t,i);
 /* The local orbit witnesses use their own table length. */
 v.perm=rewrite(v.perm,fol_object_congruence(logic_eq_symmetry(t.length[i]),term(perm,context.Bvar0,ctx_lift(t.fn[i]))));
 v.finite=rewrite(v.finite,fol_object_congruence(logic_eq_symmetry(t.length[i]),unary(require_finite(s),context.Bvar0)));
 if(indexed&&i){
  v.input=pair(t.tables[i],pair(v.orbit_table,positions));
  v.index_check=index_check;
  OrbitTable*w=&v.indexed_view;w->s=s;w->g=t.g;w->data=v.input;w->d=unary(len,t.tables[i]);w->len=len;w->at=at;w->graph=graph;w->row=row;
  Theorem check=fol_rewrite(v.index_check,opened(four_color_orbit_structure_require(s,OC_TABLE_CHECK),v.input,v.input));
  Theorem num=truth(t.g,list_truth(s,"list-length-natural",t.tables[i],Y));
  w->rows=all_rows(s,four_color_orbit_structure_require(s,OC_ALL),row,w->d,v.input,logic_and_right(logic_and_right(check)),num);
 }
 Theorem rule=truth(t.g,fact(s,"orbit-representative-cardinality",pair(t.d,t.fn[i]),v.h));
 Symbol premise=view(get_thm(rule)->y,boolean.Impl).x;ThmBody bothq=view(view(premise,boolean.And).y,boolean.And);bothq=view(bothq.y,boolean.And);
 Theorem all[2];Symbol qs[]={bothq.x,bothq.y};
 for(unsigned k=0;k<2;++k){Symbol x=fol_witness(qs[k],false),g=both(t.g,set_in(x,t.d));Theorem member=logic_and_right(logic_assume(g));Theorem each=k?head_invariant(&v,x,member):head_in_orbit(&v,x,member);FolFold raw;fol_unfold_begin(&raw,graph);all[k]=fol_all_intro(qs[k],logic_curry(each));fol_fold_end(&raw);}
 Theorem finite=rewrite(v.finite,fol_object_congruence(t.length[i],unary(require_finite(s),context.Bvar0))),p=rewrite(v.perm,fol_object_congruence(t.length[i],term(perm,context.Bvar0,ctx_lift(t.fn[i]))));
 Theorem counted=use(rule,bool_implications_conjoin(finite,bool_implications_conjoin(p,bool_implications_conjoin(all[0],all[1]))));
 Symbol first=eq_value(fun_apply(ctx_lift(v.h),context.Bvar0),context.Bvar0),second=i?eq_value(v.body,context.Bvar0):set_in(term(at,ctx_lift(t.tables[0]),context.Bvar0),unary(require_to_nat(s),context.Bvar0));
 Theorem congr=truth(t.g,set_select_congruence(t.d,first,second));Symbol q=view(get_thm(congr)->y,boolean.Impl).x,x=fol_witness(q,false),g=both(t.g,set_in(x,t.d));
 Theorem value;if(i){value=head_value(&v,x,logic_and_right(logic_assume(g)));value=fol_object_congruence(value,eq_value(context.Bvar0,ctx_lift(x)));}else value=edge_fixed(&v,x,logic_and_right(logic_assume(g)));
 FolFold raw;fol_unfold_begin(&raw,graph);Theorem selected=use(congr,fol_all_intro(q,logic_curry(value)));counted=equal_chain(counted,fol_object_congruence(selected,unary(card,context.Bvar0)));fol_fold_end(&raw);
 Theorem native=use(truth(t.g,fact(s,head_cardinality_law(i),t.d,t.data)),t.natural);
 return equal_chain(native,logic_eq_symmetry(counted));
}
static Theorem head_count(DefinitionState*s,bool indexed,unsigned i,Symbol target){
 const char*deps[]={indexed?"indexed-structure-map-valid":"structure-map-valid","orbit-representative-cardinality",indexed?"indexed-orbit-head":"structure-cycle-member-orbit","orbit-symmetric",head_cardinality_law(i)};
 for(unsigned k=0;k<5;++k)(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(deps[k]));
 if(!i){(void)set_fact(s,"ordinal-comparison",X,Y);(void)set_fact(s,"membership-asymmetric",X,Y);(void)fact(s,"orbit-closed",X,Y);(void)fact(s,"orbit-self",X,Y);}
 (void)fun_graph_value(s,X,Y,X);(void)set_select_congruence(X,X,Y);(void)cardinal_natural_value(s,X);(void)cycle_meaning(s);
 Symbol orb=require_finite_orbit(s),family=require_orbit_family(s),card=require_cardinality(s),normal=require_to_list(s),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),graph=require_graph_apply(s),perm=require_permutation_on(s),closed=require_closed_under(s),row=four_color_orbit_structure_require(s,OC_ROW);
 FolOperator ops[]={{orb,0,2},{family,0,2},{card,0,1},{normal,0,1},{len,0,1},{at,0,2},{graph,0,2},{perm,0,2},{closed,0,2},{require_function_graph(s),2,2},{row,0,2},{four_color_structure_require(s,SC_CYCLE),0,2},{require_finite(s),0,1},{require_natural(s),0,1},{require_to_nat(s),0,1}};FolFold folds[15];fol_operators_begin(folds,15,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);
 Theorem valid=use(truth(t.g,fact(s,deps[0],X,Y)),logic_assume(t.g)),check=0;
 Symbol positions=boolean.False;
 if(indexed&&i){
  Theorem parts=logic_and_right(fol_rewrite(logic_assume(t.g),opened(four_color_orbit_structure_require(s,OC_CHECK),X,X)));
  check=i==2?logic_and_left(parts):logic_and_right(parts);
  positions=i==2?p0(p1(X)):p1(p1(X));
 }
 Theorem result=head_count_rows(&t,indexed,i,valid,positions,check);
 fol_fold_end(&row_scope);fol_operators_end(folds,15);return result;
}
static Theorem native_sum(DefinitionState*s,Symbol a,Symbol b,Theorem na,Theorem nb){
 Theorem eq=use(truth(get_thm(na)->x,four_color_add_natural(s,a,b)),na);
 return equal_chain(eq,fol_object_congruence(number_normal(s,b,nb),term(require_integer_add(s),ctx_lift(a),context.Bvar0)));
}
static Theorem map_planarity(DefinitionState*s,bool indexed,Symbol target){
 const char*valid_name=indexed?"indexed-structure-map-valid":"structure-map-valid",*connected_name=indexed?"indexed-structure-connected":"structure-connected";
 const char*counts[]={indexed?"indexed-structure-edge-orbit-count":"structure-edge-orbit-count",indexed?"indexed-structure-face-orbit-count":"structure-face-orbit-count",indexed?"indexed-structure-node-orbit-count":"structure-node-orbit-count"};
 (void)fact(s,valid_name,X,Y);(void)fact(s,connected_name,X,Y);for(unsigned i=0;i<3;++i)(void)fact(s,counts[i],X,Y);
 (void)fact(s,"component-family-singleton",X,Y);(void)fact(s,"orbit-family-finite",X,Y);(void)four_color_add_natural(s,X,Y);
 const char*ar[]={"natural-add-interval","int-add-assoc","int-add-comm","to-nat-identity"};for(unsigned i=0;i<4;++i)(void)arithmetic(s,ar[i],X,Y);
 (void)cardinal_truth(s,"finite-cardinality",X,Y);(void)cardinal_truth(s,"cardinality-singleton",X,Y);(void)arithmetic_successor_zero(s);(void)arithmetic_natural_successor_add(s,logic_assume(unary(require_natural(s),X)));
 (void)set_fact(s,"nat-zero",X,Y);(void)set_fact(s,"nat-successor",X,Y);
 Symbol card=require_cardinality(s),nc=require_nat_cardinality(s),family=require_orbit_family(s),sum=require_integer_add(s),add=four_color_structure_require(s,SC_ADD),nat=require_natural(s),norm=require_to_nat(s),ns=require_natural_successor(s),succ=require_successor(s),planar=require_map_planar(s);
 FolOperator ops[]={{card,0,1},{nc,0,1},{family,0,2},{sum,0,2},{add,0,2},{nat,0,1},{norm,0,1},{ns,0,1},{succ,0,1},{require_finite(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_map_components(s),0,1}};FolFold folds[13];fol_operators_begin(folds,13,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);Symbol map=unary(four_color_structure_require(s,SC_MAP),t.data),dart=require_map_darts(s),component=require_map_components(s);
 Theorem valid=use(truth(t.g,fact(s,valid_name,X,Y)),logic_assume(t.g)),finite=natural_finite(s,t.d,t.natural);
 Theorem carrier=table_map_selector(&t,map,dart,p0(context.Bvar0),t.d,valid);
 Symbol selectors[]={require_map_edge(s),require_map_face(s),require_map_node(s)},projections[]={p0(p1(context.Bvar0)),p1(p1(p1(context.Bvar0))),p0(p1(p1(context.Bvar0)))};
 Symbol count[3];Theorem counted[3],number[3],selector[3];unsigned counters[]={SC_EDGE_HEAD_COUNT,SC_FACE_HEAD_COUNT,SC_NODE_HEAD_COUNT};
 for(unsigned i=0;i<3;++i){
  count[i]=term(four_color_structure_require(s,counters[i]),t.d,t.data);counted[i]=use(truth(t.g,fact(s,counts[i],X,Y)),logic_assume(t.g));
  Symbol fam=term(family,t.d,t.fn[i]);Theorem fin=use(truth(t.g,fact(s,"orbit-family-finite",t.d,t.fn[i])),finite);
  Theorem num=fol_rewrite(fin,opened(require_finite(s),fam,fam));number[i]=rewrite(num,fol_object_congruence(logic_eq_symmetry(counted[i]),unary(nat,context.Bvar0)));
  Theorem normalized=use(truth(t.g,cardinal_truth(s,"finite-cardinality",fam,Y)),fin);counted[i]=equal_chain(normalized,logic_eq_symmetry(counted[i]));
  selector[i]=table_map_selector(&t,map,selectors[i],projections[i],t.fn[i],valid);
 }
 /* One component, with no non-emptiness case split: the checked zero root
  * is a dart and the ranked-parent proof already reaches the whole carrier. */
 Theorem root=less_member(s,boolean.False,t.d,conjunct(t.lengths,term(t.lt,boolean.False,t.d)),t.number);
 Theorem rootmap=rewrite(root,logic_eq_argument(sets.In,logic_eq_symmetry(carrier),boolean.False,true));
 Theorem connected=use(truth(t.g,fact(s,connected_name,X,Y)),logic_assume(t.g));
 Theorem components=use(truth(t.g,fact(s,"component-family-singleton",map,boolean.False)),bool_implications_conjoin(rootmap,connected));
 Theorem component_count=fol_object_congruence(components,unary(card,context.Bvar0));component_count=equal_chain(component_count,truth(t.g,cardinal_truth(s,"cardinality-singleton",unary(dart,map),Y)));
 Theorem zero=truth(t.g,set_fact(s,"nat-zero",X,Y)),one=use(truth(t.g,set_fact(s,"nat-successor",boolean.False,Y)),zero);one=fol_rewrite(one,proof_diagonal_congruence(nat,arithmetic_successor_zero(s)));
 component_count=equal_chain(eq_under(t.g,opened(nc,unary(component,map),unary(component,map))),fol_object_congruence(component_count,unary(norm,context.Bvar0)));component_count=equal_chain(component_count,number_normal(s,boolean.True,one));
 Theorem dart_count=equal_chain(eq_under(t.g,opened(nc,t.d,t.d)),fol_object_congruence(use(truth(t.g,cardinal_natural_value(s,t.d)),t.natural),unary(norm,context.Bvar0)));dart_count=equal_chain(dart_count,t.number);
 dart_count=equal_chain(fol_object_congruence(carrier,unary(nc,context.Bvar0)),dart_count);
 /* Expose only the Euler expression. Each orbit-count atom is converted
  * once using the semantic family count, not by unfolding any concrete data. */
 ThmBody equation=view(get_thm(opened(planar,map,map))->f,equality_axioms.Eq),left=view(equation.x,sum),left_pair=view(left.x,sum);Symbol atoms[]={left_pair.x,left.y,left_pair.y};Theorem converted[3];FolFold count_fold;fol_fold_begin(&count_fold,get_thm(theory_node(atoms[0]).definition)->f);
 for(unsigned i=0;i<3;++i){ThmBody oc=*get_thm(theory_node(atoms[i]).definition);Symbol op=oc.f;Theorem inputs=fol_object_congruence(carrier,term(op,context.Bvar0,ctx_lift(unary(selectors[i],map))));inputs=equal_chain(inputs,fol_object_congruence(selector[i],term(op,ctx_lift(t.d),context.Bvar0)));
  Theorem expansion=opened(op,t.d,t.fn[i]);FolFold raw;fol_unfold_begin(&raw,family);expansion=kernel_chain(expansion,fol_equal(get_thm(expansion)->f,unary(nc,term(family,t.d,t.fn[i]))));fol_fold_end(&raw);
  converted[i]=equal_chain(equal_chain(inputs,eq_under(t.g,expansion)),counted[i]);
 }
 Theorem lhs=fol_object_congruence(converted[0],term(sum,term(sum,context.Bvar0,ctx_lift(atoms[2])),ctx_lift(atoms[1])));
 lhs=equal_chain(lhs,fol_object_congruence(converted[2],term(sum,term(sum,ctx_lift(count[0]),context.Bvar0),ctx_lift(atoms[1]))));lhs=equal_chain(lhs,fol_object_congruence(converted[1],term(sum,ctx_lift(term(sum,count[0],count[2])),context.Bvar0)));
 lhs=equal_chain(lhs,truth(t.g,arithmetic(s,"int-add-assoc",pair(count[0],count[2]),count[1])));lhs=equal_chain(lhs,truth(t.g,arithmetic(s,"int-add-comm",count[0],term(sum,count[2],count[1]))));
 Symbol native_inner=term(add,count[2],count[1]);Theorem inner=native_sum(s,count[2],count[1],number[2],number[1]);
 Theorem inner_nat=logic_and_left(use(truth(t.g,arithmetic(s,"natural-add-interval",count[2],count[1])),bool_implications_conjoin(number[2],number[1])));inner_nat=rewrite(inner_nat,fol_object_congruence(logic_eq_symmetry(inner),unary(nat,context.Bvar0)));
 Theorem native_left=native_sum(s,native_inner,count[0],inner_nat,number[0]);native_left=equal_chain(native_left,fol_object_congruence(inner,term(sum,context.Bvar0,ctx_lift(count[0]))));lhs=equal_chain(lhs,logic_eq_symmetry(native_left));
 Symbol n0=unary(ns,boolean.False),two=unary(ns,n0);Theorem first=equal_chain(eq_under(t.g,opened(ns,boolean.False,boolean.False)),fol_object_congruence(number_normal(s,boolean.False,zero),unary(succ,context.Bvar0)));first=equal_chain(first,eq_under(t.g,arithmetic_successor_zero(s)));
 Theorem second=equal_chain(eq_under(t.g,opened(ns,n0,n0)),fol_object_congruence(first,unary(succ,unary(norm,context.Bvar0))));second=equal_chain(second,fol_object_congruence(number_normal(s,boolean.True,one),unary(succ,context.Bvar0)));
 Theorem two_nat=use(truth(t.g,set_fact(s,"nat-successor",boolean.True,Y)),one);two_nat=rewrite(two_nat,fol_object_congruence(logic_eq_symmetry(second),unary(nat,context.Bvar0)));
 Theorem ones=equal_chain(logic_eq_symmetry(arithmetic_natural_successor_add(s,one)),logic_eq_symmetry(second));
 Theorem rhs=fol_object_congruence(dart_count,term(sum,context.Bvar0,term(sum,ctx_lift(unary(nc,unary(component,map))),ctx_lift(unary(nc,unary(component,map))))));rhs=equal_chain(rhs,fol_object_congruence(component_count,term(sum,ctx_lift(t.d),term(sum,context.Bvar0,context.Bvar0))));rhs=equal_chain(rhs,fol_object_congruence(ones,term(sum,ctx_lift(t.d),context.Bvar0)));rhs=equal_chain(rhs,logic_eq_symmetry(native_sum(s,t.d,two,t.natural,two_nat)));
 Symbol native_eq=eq_value(term(add,native_inner,count[0]),term(add,t.d,two));Theorem checked=conjunct(t.check,native_eq);Theorem euler=equal_chain(equal_chain(lhs,checked),logic_eq_symmetry(rhs));
 Theorem result=fol_rewrite_reverse(euler,opened(planar,map,map));result=bool_implications_conjoin(valid,result);fol_fold_end(&count_fold);fol_fold_end(&row_scope);fol_operators_end(folds,13);return result;
}
/* A checked cycle describes its orbit as a set, not just a representative.
 * This is the shared boundary between local cyclic rows and patch geometry. */
static Theorem list_domain_equation(DefinitionState*s,Symbol word,Symbol g){
 Theorem e=eq_under(g,proof_symm(opened(require_list_length(s),word,word)));
 return match(e,eq_value(fun_domain(unary(require_to_list(s),word)),unary(require_list_length(s),word)));
}
static Theorem list_at_image(DefinitionState*s,Symbol word,Symbol i,Theorem bound){
 Symbol g=get_thm(bound)->x,n=unary(require_list_length(s),word),f=unary(require_to_list(s),word),at=four_color_structure_require(s,SC_AT),graph=require_graph_apply(s);
 Theorem number=truth(g,list_truth(s,"list-length-natural",word,Y)),ni=natural_member(s,n,i,number,bound),value=four_color_bounded_value(s,word,i,ni,bound);
 Theorem domain=rewrite(bound,logic_eq_argument(sets.In,logic_eq_symmetry(list_domain_equation(s,word,g)),i,true));
 Theorem fn=list_function(s,f,truth(g,list_truth(s,"to-list-valid",word,Y)));
 Theorem member=use(truth(g,fun_apply_range(f,i)),bool_implications_conjoin(fn,domain));
 FolFold raw;fol_unfold_begin(&raw,graph);member=match(member,set_in(term(graph,f,i),fun_image(f)));fol_fold_end(&raw);
 member=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(value),fun_image(f),false));
 return match(member,set_in(term(at,word,i),fun_image(f)));
}
static Theorem list_image_index(DefinitionState*s,Symbol word,Symbol x,Theorem member,Symbol*index){
 Symbol g=get_thm(member)->x,n=unary(require_list_length(s),word),f=unary(require_to_list(s),word),graph=require_graph_apply(s);
 Theorem fn=list_function(s,f,truth(g,list_truth(s,"to-list-valid",word,Y)));
 FolFold image_scope;fol_unfold_begin(&image_scope,require_function_image(s));Theorem found=fun_range_witness(f,x,fn,member,index);fol_fold_end(&image_scope);
 Theorem bound=rewrite(logic_and_left(found),logic_eq_argument(sets.In,list_domain_equation(s,word,g),*index,true));
 Theorem number=truth(g,list_truth(s,"list-length-natural",word,Y)),ni=natural_member(s,n,*index,number,bound),value=four_color_bounded_value(s,word,*index,ni,bound);
 Theorem e=logic_and_right(found);FolFold raw;fol_unfold_begin(&raw,graph);e=match(e,eq_value(x,term(graph,f,*index)));fol_fold_end(&raw);
 e=equal_chain(e,logic_eq_symmetry(value));return bool_implications_conjoin(bound,e);
}
static Theorem cycle_image(DefinitionState*s,Symbol target){
 (void)fact(s,"structure-cycle-index-orbit",X,Y);(void)fact(s,"orbit-least",X,Y);(void)cycle_meaning(s);
 (void)fun_apply_range(X,Y);
 const char*ls[]={"list-cyclic-index","to-list-valid","list-length-natural"};for(unsigned k=0;k<3;++k)(void)list_truth(s,ls[k],X,Y);
 Symbol at=four_color_structure_require(s,SC_AT),row=four_color_structure_require(s,SC_CYCLE_ROW),len=require_list_length(s),normal=require_to_list(s),cl=require_closed_under(s),orb=require_finite_orbit(s),graph=require_graph_apply(s),lt=four_color_structure_require(s,SC_LT),ns=require_natural_successor(s);
 FolOperator ops[]={{at,0,2},{row,0,2},{len,0,1},{normal,0,1},{cl,0,2},{orb,0,2},{graph,0,2},{lt,0,2},{ns,0,1},{require_natural(s),0,1}};FolFold folds[10];fol_operators_begin(folds,10,ops);
 Symbol c=p0(X),p=p1(X),n=unary(len,c),d=unary(len,p),f=unary(normal,p),image=fun_image(unary(normal,c)),head=term(at,c,boolean.False),o=term(orb,pair(d,f),head),g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;
 Theorem given=logic_assume(g),cycle=logic_and_left(given),closed=logic_and_right(given),semantic=fol_rewrite(cycle,proof_template_instantiate(cycle_meaning(s),c,p)),rows=logic_and_right(semantic);
 Theorem number=truth(g,list_truth(s,"list-length-natural",c,Y)),dn=truth(g,list_truth(s,"list-length-natural",p,Y)),dnormal=number_normal(s,d,dn);
 Theorem zero_rule=use(truth(g,set_fact(s,"ordinal-zero-order",n,Y)),natural_ordinal(s,n,number)),zero=rewrite(logic_and_left(semantic),logic_eq_symmetry(zero_rule)),root=list_at_image(s,c,boolean.False,zero);
 Theorem inclusions[2];Symbol targets[]={d,o};
 for(unsigned k=0;k<2;++k){Symbol z=set_subset_witness(image,targets[k]),h=both(g,set_in(z,image)),i;Theorem found=list_image_index(s,c,z,logic_and_right(logic_assume(h)),&i),bound=logic_and_left(found),each;
  if(!k){Theorem r=use(fol_all_eliminate(logic_weaken(h,rows),i),bound);r=fol_rewrite(r,opened(row,i,pair(c,p)));each=less_member(s,term(at,c,i),d,logic_and_left(r),logic_weaken(h,dnormal));}
  else each=use(truth(h,fact(s,"structure-cycle-index-orbit",pair(c,p),i)),bool_implications_conjoin(logic_weaken(h,cycle),bool_implications_conjoin(logic_weaken(h,closed),bound)));
  each=rewrite(each,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(found)),targets[k],false));inclusions[k]=set_subset_intro(image,targets[k],logic_curry(each));
 }
 Symbol q=get_thm(opened(cl,image,f))->f,z=fol_witness(q,false),h=both(g,set_in(z,image)),i;Theorem found=list_image_index(s,c,z,logic_and_right(logic_assume(h)),&i),bound=logic_and_left(found),r=use(fol_all_eliminate(logic_weaken(h,rows),i),bound);r=fol_rewrite(r,opened(row,i,pair(c,p)));
 Symbol ci=term(at,c,i),next=unary(ns,i),j=ite(eq_value(next,n),boolean.False,next);
 Theorem jm=use(truth(h,list_truth(s,"list-cyclic-index",c,i)),bound),next_image=list_at_image(s,c,j,jm),step=logic_and_right(logic_and_right(r));
 Theorem cid=less_member(s,ci,d,logic_and_left(r),logic_weaken(h,dnormal)),cin=natural_member(s,d,ci,logic_weaken(h,dn),cid),value=four_color_bounded_value(s,p,ci,cin,cid);
 step=equal_chain(logic_eq_symmetry(value),step);step=equal_chain(fol_object_congruence(logic_and_right(found),term(graph,ctx_lift(f),context.Bvar0)),step);
 next_image=rewrite(next_image,logic_eq_argument(sets.In,logic_eq_symmetry(step),image,false));
 Theorem preserved=fol_rewrite_reverse(fol_all_intro(q,logic_curry(next_image)),opened(cl,image,f));
 Theorem least=use(truth(g,fact(s,"orbit-least",pair(d,f),pair(head,image))),bool_implications_conjoin(inclusions[0],bool_implications_conjoin(root,preserved)));
 Theorem result=fol_rewrite(bool_implications_conjoin(inclusions[1],least),set_extensionality(image,o));fol_operators_end(folds,10);return result;
}
static Theorem indexed_cycle_invariant(DefinitionState*s,Symbol target){
 (void)fact(s,"orbit-invariant",X,Y);(void)fact(s,"orbit-subset",X,Y);(void)fact(s,"permutation-closed-carrier",X,Y);(void)cardinal_natural_value(s,X);(void)list_truth(s,"natural-and-fold-round",X,Y);(void)list_truth(s,"natural-and-fold-round-map",X,Y);
 FolOperator ops[]={{require_list_length(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{four_color_orbit_structure_require(s,OC_ROW),0,2},{require_to_list(s),0,1},{require_finite_orbit(s),0,2},{require_natural(s),0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_closed_under(s),0,2}};FolFold folds[10];fol_operators_begin(folds,10,ops);
 OrbitTable v=orbit_table_setup(s,target);Theorem root=logic_and_right(logic_and_right(logic_assume(v.g)));Symbol q=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,z=fol_witness(q,false),h=both(v.g,set_in(z,term(require_finite_orbit(s),pair(v.d,v.fn[0]),Y)));
 Theorem eq=ot_same_cycle(&v,Y,z,root,logic_and_right(logic_assume(h)));Theorem result=fol_all_intro(q,logic_curry(eq));fol_operators_end(folds,10);return result;
}
/* Coordinate induction is over the mathematical cycle, not over a checker
 * trace: successor preserves the decoded dart and its position. */
static Theorem indexed_enumeration(DefinitionState*s,Symbol target){
 const char*deps[]={"indexed-orbit-head-position","orbit-closed","orbit-subset","orbit-invariant","permutation-closed-carrier"};for(unsigned i=0;i<5;++i)(void)fact(s,deps[i],X,Y);
 (void)list_truth(s,"bounded-induction",X,Y);(void)set_fact(s,"ordinal-successor-comparison",X,Y);(void)set_fact(s,"successor-membership",X,Y);(void)set_fact(s,"membership-irreflexive",X,Y);(void)cardinal_natural_value(s,X);
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),graph=require_graph_apply(s),row=four_color_orbit_structure_require(s,OC_ROW),orb=require_finite_orbit(s),ns=require_natural_successor(s),succ=require_successor(s),normal=require_to_list(s);
 FolOperator ops[]={{len,0,1},{at,0,2},{graph,0,2},{row,0,2},{orb,0,2},{ns,0,1},{succ,0,1},{normal,0,1},{require_natural(s),0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_closed_under(s),0,2}};FolFold folds[12];fol_operators_begin(folds,12,ops);
 OrbitTable v=orbit_table_setup(s,target);Symbol c=term(at,v.table[1],Y),n=unary(len,c),o=term(orb,pair(v.d,v.fn[0]),Y),q=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,k=fol_witness(q,false),g=both(v.g,set_in(k,n));
 Theorem root=logic_and_right(logic_and_right(logic_assume(v.g))),nn=truth(g,list_truth(s,"list-length-natural",c,Y)),km=logic_and_right(logic_assume(g)),nk=natural_member(s,n,k,nn,km);
 Symbol body=both(set_in(term(at,ctx_lift(c),context.Bvar0),ctx_lift(o)),eq_value(term(at,ctx_lift(v.table[2]),term(at,ctx_lift(c),context.Bvar0)),context.Bvar0));
 Theorem induction=truth(g,list_truth(s,"bounded-induction",k,body));Symbol premise=view(get_thm(induction)->y,boolean.Impl).x,steps=view(view(premise,boolean.And).y,boolean.And).y,j=fol_witness(steps,false);ThmBody instance=view(get_thm(fol_evaluate(j,fol_body(steps,false)))->f,boolean.Impl),step=view(instance.y,boolean.Impl);
 Symbol h=both(both(g,instance.x),step.x),x=term(at,c,j),next=term(at,v.table[0],x),nsj=unary(ns,j);
 Theorem previous=match(logic_and_right(logic_assume(h)),both(set_in(x,o),eq_value(term(at,v.table[2],x),j))),xm=logic_and_left(previous),xd=ot_subset_member(&v,Y,x,xm),rx=ot_row(&v,x,xd),jm,sjm=interior_successor(s,n,k,j,logic_weaken(h,nn),logic_weaken(h,km),logic_extract(h,instance.x),&jm),nj=natural_member(s,n,j,logic_weaken(h,nn),jm);
 Theorem next_normal=equal_chain(eq_under(h,opened(ns,j,j)),fol_object_congruence(number_normal(s,j,nj),unary(succ,context.Bvar0))),nsjm=rewrite(sjm,logic_eq_argument(sets.In,logic_eq_symmetry(next_normal),n,false));
 Symbol wrap=eq_value(nsj,n),bad=both(h,wrap);Theorem self=rewrite(logic_weaken(bad,nsjm),logic_eq_argument(sets.In,logic_and_right(logic_assume(bad)),n,false)),nowrap=refute_last(logic_contradiction(self,truth(bad,set_fact(s,"membership-irreflexive",n,Y)),boolean.False));
 Theorem unwrap=equal_chain(use(truth(h,conditional_no(wrap,boolean.False,nsj)),nowrap),next_normal);
 Theorem cycles=ot_same_cycle(&v,Y,x,root,xm),position=logic_and_right(previous),advance=logic_and_right(logic_and_right(logic_and_right(logic_and_right(rx))));
 Symbol local_cycle=term(at,v.table[1],x);
 Theorem renumber=fol_object_congruence(position,ite(eq_value(unary(ns,context.Bvar0),ctx_lift(unary(len,local_cycle))),boolean.False,unary(ns,context.Bvar0)));advance=equal_chain(advance,renumber);
 advance=equal_chain(advance,fol_object_congruence(cycles,ite(eq_value(ctx_lift(nsj),unary(len,context.Bvar0)),boolean.False,ctx_lift(nsj))));advance=equal_chain(advance,unwrap);
 Theorem closed=use(truth(h,fact(s,"orbit-closed",pair(v.d,v.fn[0]),Y)),logic_weaken(h,v.closed));closed=fol_rewrite(closed,opened(require_closed_under(s),o,v.fn[0]));Theorem nextm=use(fol_all_eliminate(closed,x),xm);nextm=rewrite(nextm,logic_eq_argument(sets.In,logic_eq_symmetry(ot_value(&v,0,x,xd)),o,false));
 Theorem nextd=ot_subset_member(&v,Y,next,nextm),rnext=ot_row(&v,next,nextd),decode=logic_and_left(logic_and_right(logic_and_right(rnext))),nextcycle=ot_same_cycle(&v,Y,next,root,nextm);
 Theorem decoded=equal_chain(fol_object_congruence(nextcycle,term(at,context.Bvar0,ctx_lift(term(at,v.table[2],next)))),fol_object_congruence(advance,term(at,ctx_lift(c),context.Bvar0)));decoded=equal_chain(logic_eq_symmetry(decode),decoded);
 nextm=rewrite(nextm,logic_eq_argument(sets.In,decoded,o,false));Theorem nextpos=equal_chain(fol_object_congruence(logic_eq_symmetry(decoded),term(at,ctx_lift(v.table[2]),context.Bvar0)),advance);
 Theorem each=bool_implications_conjoin(nextm,nextpos),all=fol_all_intro(steps,logic_curry(logic_curry(match(each,step.y))));
 Theorem base=use(truth(g,fact(s,"indexed-orbit-head-position",X,Y)),logic_weaken(g,logic_assume(v.g)));base=fol_rewrite_reverse(base,kernel_chain(ite_round_definition(ctx_let(boolean.False,body)),fol_evaluate(boolean.False,body)));
 Theorem result=use(induction,bool_implications_conjoin(nk,bool_implications_conjoin(base,all)));result=fol_rewrite(result,kernel_chain(ite_round_definition(ctx_let(k,body)),fol_evaluate(k,body)));
 result=fol_all_intro(q,logic_curry(result));fol_operators_end(folds,12);return result;
}
static Theorem native_one(DefinitionState*s,Symbol g){
 Theorem z=truth(g,set_fact(s,"nat-zero",X,Y));Symbol ns=require_natural_successor(s),succ=require_successor(s);
 Theorem e=equal_chain(eq_under(g,opened(ns,boolean.False,boolean.False)),fol_object_congruence(number_normal(s,boolean.False,z),unary(succ,context.Bvar0)));
 return equal_chain(e,eq_under(g,arithmetic_successor_zero(s)));
}
static Theorem selected_index(DefinitionState*s,Symbol c,Symbol value,Symbol i,Theorem index,Theorem equal){
 Symbol n=unary(require_list_length(s),c),body=eq_value(term(four_color_structure_require(s,SC_AT),ctx_lift(c),context.Bvar0),ctx_lift(value));
 Theorem members=bool_implications_conjoin(index,equal),law=kernel_chain(set_select_membership(i,n,body),proof_congruence(boolean.And,proof_refl(set_in(i,n)),fol_evaluate(i,body)));
 return fol_rewrite_reverse(members,law);
}
/* Presence is semantic image membership; the scalar count is used only at
 * its zero boundary. No traversal of a concrete list is repeated here. */
static Theorem occurrence_membership(DefinitionState*s,Symbol target){
 (void)fact(s,"structure-occurrence-cardinality",X,Y);(void)cardinal_zero_empty(s,X);(void)cardinal_truth(s,"cardinality-empty",X,Y);
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),count=four_color_structure_require(s,SC_COUNT),card=require_cardinality(s),sel=require_select(s),normal=require_to_list(s);
 FolOperator ops[]={{len,0,1},{at,0,2},{count,0,2},{card,0,1},{sel,2,2},{normal,0,1},{require_graph_apply(s),0,2},{require_natural(s),0,1}};FolFold folds[8];fol_operators_begin(folds,8,ops);
 Symbol n=unary(len,X),cnt=term(count,n,pair(X,Y)),has=unary(boolean.Not,eq_value(cnt,boolean.False)),image=fun_image(unary(normal,X)),member=set_in(Y,image),i;
 Theorem found=occurrence_index(s,X,Y,logic_assume(has),&i),forward=list_at_image(s,X,i,logic_and_left(found));
 forward=rewrite(forward,logic_eq_argument(sets.In,logic_and_right(found),image,false));
 Theorem occurrence=list_image_index(s,X,Y,logic_assume(member),&i);Symbol body=eq_value(term(at,ctx_lift(X),context.Bvar0),ctx_lift(Y)),fiber=set_select(n,body);
 Theorem inside=selected_index(s,X,Y,i,logic_and_left(occurrence),logic_eq_symmetry(logic_and_right(occurrence)));
 Symbol zero=eq_value(cnt,boolean.False),g=both(member,zero);Theorem number=truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem counted=use(truth(g,fact(s,"structure-occurrence-cardinality",n,pair(X,Y))),number);
 FolFold raw;fol_unfold_begin(&raw,four_color_structure_require(s,SC_COUNT_ROW));counted=match(counted,eq_value(cnt,unary(card,fiber)));fol_fold_end(&raw);
 Theorem empty=use(truth(g,cardinal_zero_empty(s,fiber)),equal_chain(logic_eq_symmetry(counted),logic_and_right(logic_assume(g))));
 Theorem impossible=rewrite(logic_weaken(g,inside),logic_eq_argument(sets.In,empty,i,true));impossible=fol_rewrite(impossible,set_empty(i));
 Theorem backward=refute_last(impossible),result=logic_equivalence(truth(boolean.True,forward),truth(boolean.True,backward));
 result=logic_close(result);fol_operators_end(folds,8);(void)target;return result;
}
static Theorem intersection_disjoint(DefinitionState*s){
 (void)fact(s,"structure-intersection-cardinality",X,Y);(void)cardinal_zero_empty(s,X);(void)cardinal_truth(s,"cardinality-empty",X,Y);
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),inter=four_color_structure_require(s,SC_INTER),card=require_cardinality(s),image=require_function_image(s),normal=require_to_list(s),sel=require_select(s);
 FolOperator ops[]={{len,0,1},{at,0,2},{inter,0,2},{card,0,1},{image,0,1},{normal,0,1},{sel,2,2},{require_graph_apply(s),0,2},{require_natural(s),0,1}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol n=unary(len,X),a=fun_image(unary(normal,X)),b=unary(image,unary(normal,Y)),body=set_in(term(at,ctx_lift(X),context.Bvar0),ctx_lift(b)),fiber=set_select(n,body),count=term(inter,n,pair(X,Y)),zero=eq_value(count,boolean.False),disjoint=set_disjoint(a,b);
 Theorem counted=use(truth(boolean.True,fact(s,"structure-intersection-cardinality",n,pair(X,Y))),truth(boolean.True,list_truth(s,"list-length-natural",X,Y)));
 counted=logic_close(match(counted,eq_value(count,unary(card,fiber))));
 Theorem empty=use(truth(zero,cardinal_zero_empty(s,fiber)),equal_chain(logic_eq_symmetry(truth(zero,counted)),logic_assume(zero)));
 Theorem dd=set_disjoint_definition(a,b);Symbol q=get_thm(dd)->f,x=fol_witness(q,false),h=both(zero,set_in(x,a)),k=both(h,set_in(x,b)),i;
 Theorem found=list_image_index(s,X,x,logic_extract(k,set_in(x,a)),&i),hit=rewrite(logic_and_right(logic_assume(k)),logic_eq_argument(sets.In,logic_and_right(found),b,false));
 Theorem meaning=kernel_chain(set_select_membership(i,n,body),proof_congruence(boolean.And,proof_refl(set_in(i,n)),fol_evaluate(i,body)));
 Theorem inside=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(found),hit),meaning);inside=rewrite(inside,logic_eq_argument(sets.In,logic_weaken(k,empty),i,true));Theorem impossible=fol_rewrite(inside,set_empty(i));
 Theorem forward=fol_rewrite_reverse(fol_all_intro(q,logic_curry(refute_last(impossible))),dd);
 i=set_subset_witness(fiber,boolean.False);h=both(disjoint,set_in(i,fiber));Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),kernel_chain(set_select_membership(i,n,body),proof_congruence(boolean.And,proof_refl(set_in(i,n)),fol_evaluate(i,body))));
 Symbol value=term(at,X,i);Theorem in_a=list_at_image(s,X,i,logic_and_left(parts));Theorem absent=set_disjoint_member(a,b,value,logic_weaken(h,logic_assume(disjoint)),in_a);
 Theorem nowhere=logic_contradiction(logic_and_right(parts),absent,set_in(i,boolean.False));Theorem subset=set_subset_intro(fiber,boolean.False,logic_curry(nowhere));
 empty=fol_rewrite(bool_implications_conjoin(subset,truth(disjoint,set_empty_subset(fiber))),set_extensionality(fiber,boolean.False));
 Theorem size=equal_chain(fol_object_congruence(empty,unary(card,context.Bvar0)),truth(disjoint,cardinal_truth(s,"cardinality-empty",X,Y)));
 Theorem backward=equal_chain(truth(disjoint,counted),size);
 Theorem result=logic_close(logic_equivalence(truth(boolean.True,forward),truth(boolean.True,backward)));
 fol_operators_end(folds,9);return result;
}
static Theorem cycle_bijection(DefinitionState*s,bool indexed,Symbol target){
 if(indexed){(void)fact(s,"indexed-cycle-enumeration",X,Y);(void)fact(s,"indexed-cycle-invariant",X,Y);(void)fact(s,"orbit-subset",X,Y);(void)fact(s,"orbit-invariant",X,Y);(void)fact(s,"permutation-closed-carrier",X,Y);}
 else{(void)fact(s,"structure-cycle-orbit-image",X,Y);(void)fact(s,"structure-occurrence-cardinality",X,Y);(void)cardinal_one_members(s,X,Y,X);(void)cycle_meaning(s);(void)arithmetic_successor_zero(s);}
 (void)fun_injective_from_values(X);(void)cardinal_bijection_cardinality(s,X,Y,X);(void)cardinal_natural_value(s,X);
 Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),graph=require_graph_apply(s),normal=require_to_list(s),orb=require_finite_orbit(s),card=require_cardinality(s),row=indexed?four_color_orbit_structure_require(s,OC_ROW):four_color_structure_require(s,SC_CYCLE_ROW);
 FolOperator ops[]={{len,0,1},{at,0,2},{graph,0,2},{normal,0,1},{orb,0,2},{card,0,1},{row,0,2},{require_natural(s),0,1},{require_finite(s),0,1},{require_closed_under(s),0,2},{four_color_structure_require(s,SC_COUNT),0,2},{require_natural_successor(s),0,1}};FolFold folds[12];fol_operators_begin(folds,12,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,c=indexed?term(at,p0(p1(X)),Y):p0(X),n=unary(len,c),f=unary(normal,c),d=unary(len,indexed?p0(X):p1(X)),p=unary(normal,indexed?p0(X):p1(X)),o=term(orb,pair(d,p),indexed?Y:term(at,c,boolean.False)),image=fun_image(f);Theorem image_eq,enumeration=0,rows=0;
 Theorem number=truth(g,list_truth(s,"list-length-natural",c,Y)),fn=list_function(s,f,truth(g,list_truth(s,"to-list-valid",c,Y)));OrbitTable v={0};
 if(indexed){
  v=orbit_table_setup(s,target);enumeration=use(truth(g,fact(s,"indexed-cycle-enumeration",X,Y)),logic_assume(g));Theorem inclusions[2];
  for(unsigned direction=0;direction<2;++direction){Symbol from=direction?o:image,to=direction?image:o,z=set_subset_witness(from,to),h=both(g,set_in(z,from));Theorem member=logic_and_right(logic_assume(h)),each;
   if(!direction){Symbol i;Theorem found=list_image_index(s,c,z,member,&i);each=logic_and_left(use(fol_all_eliminate(logic_weaken(h,enumeration),i),logic_and_left(found)));each=rewrite(each,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(found)),o,false));}
   else{Theorem zd=ot_subset_member(&v,Y,z,member),r=ot_row(&v,z,zd),cycles=ot_same_cycle(&v,Y,z,logic_and_right(logic_and_right(logic_assume(g))),member);Symbol pos=term(at,v.table[2],z),cz=term(at,v.table[1],z);Theorem cn=truth(h,list_truth(s,"list-length-natural",cz,Y));Theorem bound=less_member(s,pos,unary(len,cz),logic_and_left(logic_and_right(r)),number_normal(s,unary(len,cz),cn));bound=rewrite(bound,fol_object_congruence(cycles,set_in(ctx_lift(pos),unary(len,context.Bvar0))));each=list_at_image(s,c,pos,bound);Theorem decoded=equal_chain(fol_object_congruence(logic_eq_symmetry(cycles),term(at,context.Bvar0,ctx_lift(pos))),logic_and_left(logic_and_right(logic_and_right(r))));each=rewrite(each,logic_eq_argument(sets.In,decoded,image,false));}
   inclusions[direction]=set_subset_intro(from,to,logic_curry(each));
  }
  image_eq=fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(image,o));
 }else{image_eq=use(truth(g,fact(s,"structure-cycle-orbit-image",X,Y)),logic_assume(g));rows=logic_and_right(fol_rewrite(logic_and_left(logic_assume(g)),proof_template_instantiate(cycle_meaning(s),c,p1(X))));}
 Symbol q=fun_value_injectivity(f),w=fol_witness(q,false),a=p0(w),b=p1(w),h=both(both(g,both(set_in(a,fun_domain(f)),set_in(b,fun_domain(f)))),eq_value(fun_apply(f,a),fun_apply(f,b)));Theorem indices[2],values[2],extra[2];Symbol points[]={a,b};
 for(unsigned i=0;i<2;++i){indices[i]=rewrite(logic_extract(h,set_in(points[i],fun_domain(f))),logic_eq_argument(sets.In,list_domain_equation(s,c,h),points[i],true));Theorem ni=natural_member(s,n,points[i],logic_weaken(h,number),indices[i]);values[i]=four_color_bounded_value(s,c,points[i],ni,indices[i]);if(indexed)extra[i]=logic_and_right(use(fol_all_eliminate(logic_weaken(h,enumeration),points[i]),indices[i]));}
 Theorem eq=logic_and_right(logic_assume(h));FolFold raw;fol_unfold_begin(&raw,graph);eq=match(eq,eq_value(term(graph,f,a),term(graph,f,b)));fol_fold_end(&raw);eq=equal_chain(equal_chain(values[0],eq),logic_eq_symmetry(values[1]));
 if(indexed){eq=fol_object_congruence(eq,term(at,ctx_lift(v.table[2]),context.Bvar0));eq=equal_chain(equal_chain(logic_eq_symmetry(extra[0]),eq),extra[1]);}
 else{
  Symbol ca=term(at,c,a),body=eq_value(term(at,ctx_lift(c),context.Bvar0),ctx_lift(ca)),fiber=set_select(n,body),count=term(four_color_structure_require(s,SC_COUNT),n,pair(c,ca));
  Theorem r=use(fol_all_eliminate(logic_weaken(h,rows),a),indices[0]);r=fol_rewrite(r,opened(row,a,pair(c,p1(X))));Theorem one=equal_chain(logic_and_left(logic_and_right(r)),native_one(s,h));
  Theorem count_eq=use(truth(h,fact(s,"structure-occurrence-cardinality",n,pair(c,ca))),logic_weaken(h,number));FolFold unfold;fol_unfold_begin(&unfold,four_color_structure_require(s,SC_COUNT_ROW));count_eq=match(count_eq,eq_value(count,unary(card,fiber)));fol_fold_end(&unfold);
  one=equal_chain(logic_eq_symmetry(count_eq),one);Theorem am=selected_index(s,c,ca,a,indices[0],truth(h,eq_reflexive(ca))),bm=selected_index(s,c,ca,b,indices[1],logic_eq_symmetry(eq));
  eq=use(truth(h,cardinal_one_members(s,fiber,a,b)),bool_implications_conjoin(one,bool_implications_conjoin(am,bm)));
 }
 Theorem all=fol_all_intro(q,logic_curry(logic_curry(eq))),injective=use(truth(g,fun_injective_from_values(f)),bool_implications_conjoin(fn,all));
 Theorem bij=cardinal_bijection_cardinality(s,n,o,f),sizes=bool_implications_conjoin(list_domain_equation(s,c,g),image_eq),equivalent=bool_implication_transitive(match(bool_implications_conjoin(injective,sizes),get_thm(bij)->x),bij);
 Theorem nc=use(truth(g,cardinal_natural_value(s,n)),number),size=equal_chain(logic_eq_symmetry(equivalent),nc);
 Theorem result=bool_implications_conjoin(injective,bool_implications_conjoin(image_eq,size));fol_operators_end(folds,12);return result;
}
/* A checked orbit table supplies the same semantic enumeration interface in
 * both encodings. In particular, the indexed path never rebuilds dense rows. */
static Theorem table_cycle_rows(Tables *table,bool indexed,unsigned i,Theorem map_valid,Theorem check,Symbol positions,Symbol q){
 Tables t=*table;DefinitionState*s=t.s;
 Symbol len=t.len,at=t.at,orb=require_finite_orbit(s),perm=require_permutation_on(s),card=require_cardinality(s),cl=require_closed_under(s);
 Symbol map=unary(four_color_structure_require(s,SC_MAP),t.data),cycles=field(t.data,i==1?SC_FACE_ORBITS:SC_NODE_ORBITS),n=unary(len,t.tables[i]);
 Theorem valid=fol_rewrite(map_valid,opened(require_is_finite_map(s),map,map));
 Theorem finite=match(logic_and_left(valid),unary(require_finite(s),t.d)),permissions=logic_and_right(logic_and_right(valid));Theorem permission=i==2?logic_and_left(permissions):logic_and_left(logic_and_right(permissions));permission=match(permission,term(perm,t.d,t.fn[i]));
 permission=rewrite(permission,fol_object_congruence(logic_eq_symmetry(t.length[i]),term(perm,context.Bvar0,ctx_lift(t.fn[i]))));finite=rewrite(finite,fol_object_congruence(logic_eq_symmetry(t.length[i]),unary(require_finite(s),context.Bvar0)));
 Symbol x=fol_witness(q,false),g=both(t.g,set_in(x,t.d)),c=term(at,cycles,x),head=term(at,c,boolean.False);Theorem member=logic_and_right(logic_assume(g)),result;
 if(indexed){Symbol input=pair(t.tables[i],pair(cycles,positions));
  Theorem bound=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,t.length[i])),x,true));
  result=use(truth(g,fact(s,"indexed-cycle-bijection",input,x)),bool_implications_conjoin(logic_weaken(g,check),bool_implications_conjoin(logic_weaken(g,permission),bound)));
 }else{
  Theorem rows=logic_and_left(logic_and_right(logic_and_right(table_row(&t,x,member)))),cycle=i==2?logic_and_left(rows):logic_and_left(logic_and_right(rows));
  Theorem has=logic_and_right(logic_and_right(rows));has=i==2?logic_and_left(has):logic_and_left(logic_and_right(has));
  Theorem closed=rewrite(table_closed(&t,i),fol_object_congruence(logic_eq_symmetry(t.length[i]),term(cl,context.Bvar0,ctx_lift(t.fn[i]))));
  result=use(truth(g,fact(s,"structure-cycle-bijection",pair(c,t.tables[i]),Y)),bool_implications_conjoin(cycle,logic_weaken(g,closed)));
  Theorem in_image=rewrite(has,truth(g,fact(s,"structure-occurrence-membership",c,x))),image=logic_and_left(logic_and_right(result));
  Theorem in_orbit=rewrite(in_image,logic_eq_argument(sets.In,image,x,true));
  Theorem same=use(truth(g,fact(s,"orbit-equal",pair(n,t.fn[i]),pair(head,x))),bool_implications_conjoin(logic_weaken(g,finite),bool_implications_conjoin(logic_weaken(g,permission),in_orbit)));
  image=equal_chain(image,same);Theorem size=equal_chain(logic_eq_symmetry(fol_object_congruence(same,unary(card,context.Bvar0))),logic_and_right(logic_and_right(result)));
  result=bool_implications_conjoin(logic_and_left(result),bool_implications_conjoin(image,size));
 }
 Theorem carrier=fol_object_congruence(logic_weaken(g,t.length[i]),term(orb,pair(context.Bvar0,ctx_lift(t.fn[i])),ctx_lift(x)));
 Theorem image=equal_chain(logic_and_left(logic_and_right(result)),carrier),size=equal_chain(logic_eq_symmetry(fol_object_congruence(carrier,unary(card,context.Bvar0))),logic_and_right(logic_and_right(result)));
 result=bool_implications_conjoin(logic_and_left(result),bool_implications_conjoin(image,size));return fol_all_intro(q,logic_curry(result));
}
static Theorem table_cycle_bijections(DefinitionState*s,bool indexed,unsigned i,Symbol target){
 const char*valid_name=indexed?"indexed-structure-map-valid":"structure-map-valid";
 const char*deps[]={valid_name,indexed?"indexed-cycle-bijection":"structure-cycle-bijection","orbit-equal","structure-occurrence-membership"};for(unsigned j=0;j<4;++j)(void)fact(s,deps[j],X,Y);
 if(!indexed)(void)cycle_meaning(s);
 Symbol len=require_list_length(s),normal=require_to_list(s),at=four_color_structure_require(s,SC_AT),orb=require_finite_orbit(s),perm=require_permutation_on(s),card=require_cardinality(s),cl=require_closed_under(s);
 FolOperator ops[]={{len,0,1},{normal,0,1},{at,0,2},{orb,0,2},{perm,0,2},{card,0,1},{cl,0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{require_finite(s),0,1},{four_color_structure_require(s,SC_CYCLE),0,2},{require_injective_function(s),0,1},{require_function_image(s),0,1}};FolFold folds[13];fol_operators_begin(folds,13,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);
 Theorem valid=use(truth(t.g,fact(s,valid_name,X,Y)),logic_assume(t.g)),check=0;
 Symbol positions=boolean.False;
 if(indexed){
  Theorem checks=logic_and_right(fol_rewrite(logic_assume(t.g),opened(four_color_orbit_structure_require(s,OC_CHECK),X,X)));
  check=i==2?logic_and_left(checks):logic_and_right(checks);
  positions=i==2?p0(p1(X)):p1(p1(X));
 }
 Symbol q=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y;
 Theorem result=table_cycle_rows(&t,indexed,i,valid,check,positions,q);
 fol_fold_end(&row_scope);fol_operators_end(folds,13);return result;
}
static Theorem table_orbit_view(Tables*t,Symbol map,unsigned i,Symbol x,Theorem valid){
 Symbol op=i==1?require_map_face_orbit(t->s):require_map_node_orbit(t->s),selector=i==1?require_map_face(t->s):require_map_node(t->s),projection=i==1?p1(p1(p1(context.Bvar0))):p0(p1(p1(context.Bvar0)));
 Theorem carrier=table_map_selector(t,map,require_map_darts(t->s),p0(context.Bvar0),t->d,valid),function=table_map_selector(t,map,selector,projection,t->fn[i],valid);
 Theorem inputs=logic_eq_congruence(boolean.Pair,carrier,function);
 return equal_chain(eq_under(t->g,opened(op,map,x)),fol_object_congruence(inputs,term(require_finite_orbit(t->s),context.Bvar0,ctx_lift(x))));
}
static Theorem table_bridgeless(DefinitionState*s,bool indexed,Symbol target){
 const char*valid_name=indexed?"indexed-structure-map-valid":"structure-map-valid",*cycles_name=indexed?"indexed-structure-face-table-cycles":"structure-face-table-cycles";
 (void)fact(s,valid_name,X,Y);(void)fact(s,cycles_name,X,Y);(void)fact(s,"structure-occurrence-membership",X,Y);if(indexed)(void)fact(s,"indexed-cycle-invariant",X,Y);
 Symbol orb=require_finite_orbit(s),at=four_color_structure_require(s,SC_AT),graph=require_graph_apply(s),bridge=require_map_bridgeless(s),dart=require_map_darts(s),edge=require_map_edge(s),perm=require_permutation_on(s);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},{at,0,2},{graph,0,2},{orb,0,2},{require_natural(s),0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_injective_function(s),0,1},{require_function_image(s),0,1},{dart,0,1},{edge,0,1},{require_map_face(s),0,1},{perm,0,2}};FolFold folds[14];fol_operators_begin(folds,14,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);Symbol map=unary(four_color_structure_require(s,SC_MAP),t.data),cyc=field(t.data,SC_FACE_ORBITS);
 Theorem valid=use(truth(t.g,fact(s,valid_name,X,Y)),logic_assume(t.g)),carrier=table_map_selector(&t,map,dart,p0(context.Bvar0),t.d,valid),ee=table_map_selector(&t,map,edge,p0(p1(context.Bvar0)),t.fn[0],valid);
 Theorem bd=opened(bridge,map,map);Symbol q=get_thm(bd)->f,x=fol_witness(q,false),h=both(t.g,set_in(x,unary(dart,map))),e=term(at,t.tables[0],x),c=term(at,cyc,x),o=term(orb,pair(t.d,t.fn[1]),x);
 Theorem member=rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_weaken(h,carrier),x,true)),row=logic_and_left(logic_and_right(logic_and_right(table_row(&t,x,member)))),absent;
 if(!indexed){
  absent=logic_and_left(logic_and_right(logic_and_right(logic_and_right(logic_and_right(row)))));
  absent=rewrite(absent,fol_object_congruence(truth(h,fact(s,"structure-occurrence-membership",c,e)),unary(boolean.Not,context.Bvar0)));
  Theorem cycles=use(truth(h,fact(s,cycles_name,X,Y)),logic_weaken(h,logic_assume(t.g)));Theorem image=logic_and_left(logic_and_right(use(fol_all_eliminate(cycles,x),member)));
  absent=rewrite(absent,fol_object_congruence(image,unary(boolean.Not,set_in(ctx_lift(e),context.Bvar0))));
 }else{
  Symbol k=both(h,set_in(e,o)),input=pair(t.tables[1],pair(cyc,p1(p1(X))));
  Theorem checks=logic_and_right(fol_rewrite(logic_assume(t.g),opened(four_color_orbit_structure_require(s,OC_CHECK),X,X))),check=logic_and_right(checks);
  Theorem parts=fol_rewrite(valid,opened(require_is_finite_map(s),map,map));Theorem permission=logic_and_left(logic_and_right(logic_and_right(logic_and_right(parts))));permission=match(permission,term(perm,t.d,t.fn[1]));
  permission=rewrite(permission,fol_object_congruence(logic_eq_symmetry(t.length[1]),term(perm,context.Bvar0,ctx_lift(t.fn[1]))));
  Theorem bound=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,t.length[1])),x,true));
  Theorem all=use(truth(k,fact(s,"indexed-cycle-invariant",input,x)),bool_implications_conjoin(logic_weaken(k,check),bool_implications_conjoin(logic_weaken(k,permission),logic_weaken(k,bound))));
  Theorem inorbit=rewrite(logic_and_right(logic_assume(k)),fol_object_congruence(logic_eq_symmetry(logic_weaken(k,t.length[1])),set_in(ctx_lift(e),term(orb,pair(context.Bvar0,ctx_lift(t.fn[1])),ctx_lift(x)))));
  Theorem same=use(fol_all_eliminate(all,e),inorbit);same=fol_object_congruence(logic_eq_symmetry(same),term(at,context.Bvar0,boolean.False));
  absent=refute_last(logic_contradiction(same,logic_weaken(k,logic_and_left(row)),boolean.False));
 }
 Theorem ev=equal_chain(table_value(&t,0,x,member),fol_object_congruence(logic_eq_symmetry(logic_weaken(h,ee)),term(graph,context.Bvar0,ctx_lift(x))));
 Theorem ov=table_orbit_view(&t,map,1,x,valid);ov=logic_weaken(h,ov);
 Theorem change=logic_eq_congruence(sets.In,ev,logic_eq_symmetry(ov));absent=rewrite(absent,fol_object_congruence(change,unary(boolean.Not,context.Bvar0)));
 Theorem each=fol_rewrite(absent,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.In,proof_refl(term(graph,unary(edge,map),x)),opened(require_map_face_orbit(s),map,x))));
 Theorem result=fol_rewrite_reverse(fol_all_intro(q,logic_curry(each)),bd);fol_fold_end(&row_scope);fol_operators_end(folds,14);return result;
}
/* The handful of fixed structural bounds are successors, not large numeral
 * evaluations. Each step uses natural-successor normalization once. */
static void native_small(DefinitionState*s,Symbol g,unsigned count,Symbol*value,Theorem*equations,Theorem*numbers){
 Symbol ns=require_natural_successor(s),succ=require_successor(s),nat=require_natural(s),raw=boolean.False,canonical=boolean.False;
 Theorem same=truth(g,eq_reflexive(raw)),number=truth(g,set_fact(s,"nat-zero",X,Y));
 for(unsigned i=0;i<count;++i){
  Theorem nr=rewrite(number,fol_object_congruence(logic_eq_symmetry(same),unary(nat,context.Bvar0)));
  Theorem step=equal_chain(eq_under(g,opened(ns,raw,raw)),fol_object_congruence(number_normal(s,raw,nr),unary(succ,context.Bvar0)));
  step=equal_chain(step,fol_object_congruence(same,unary(succ,context.Bvar0)));
  number=use(truth(g,set_fact(s,"nat-successor",canonical,Y)),number);raw=unary(ns,raw);canonical=unary(succ,canonical);
  if(i<2){Theorem short_eq=i?arithmetic_successor_one(s):arithmetic_successor_zero(s);step=equal_chain(step,eq_under(g,short_eq));number=fol_rewrite(number,proof_diagonal_congruence(nat,short_eq));canonical=get_thm(short_eq)->f;}
  same=step;value[i+1]=canonical;equations[i+1]=same;numbers[i+1]=number;
 }
}
static Theorem table_cycle_size(Tables*t,Symbol map,unsigned i,Symbol x,Theorem valid,Theorem cycles,Theorem member){
 Symbol g=get_thm(member)->x,card=require_cardinality(t->s),nc=require_nat_cardinality(t->s),nat=require_to_nat(t->s),op=i==1?require_map_face_orbit(t->s):require_map_node_orbit(t->s),orbit=term(op,map,x),c=term(t->at,field(t->data,i==1?SC_FACE_ORBITS:SC_NODE_ORBITS),x),n=unary(t->len,c);
 Theorem size=logic_and_right(logic_and_right(use(fol_all_eliminate(logic_weaken(g,cycles),x),member)));
 Theorem ov=logic_weaken(g,table_orbit_view(t,map,i,x,valid));size=equal_chain(fol_object_congruence(ov,unary(card,context.Bvar0)),size);
 Theorem result=equal_chain(eq_under(g,opened(nc,orbit,orbit)),fol_object_congruence(size,unary(nat,context.Bvar0)));
 return equal_chain(result,number_normal(t->s,n,truth(g,list_truth(t->s,"list-length-natural",c,Y))));
}
static Theorem table_quasicubic_rows(Tables *table,Symbol map,Symbol ring,Theorem valid,Theorem node_cycles,Theorem carrier,Theorem three){
 Tables t=*table;DefinitionState*s=t.s;
 Symbol dart=require_map_darts(s),quasi=require_map_quasicubic(s);
 Theorem def=opened(quasi,map,ring);Symbol q=get_thm(def)->f,x=fol_witness(q,false),h=both(t.g,both(set_in(x,unary(dart,map)),unary(boolean.Not,set_in(x,fun_image(unary(t.norm,ring))))));
 Theorem member=rewrite(logic_and_left(logic_and_right(logic_assume(h))),logic_eq_argument(sets.In,logic_weaken(h,carrier),x,true)),row=table_row(&t,x,member);for(unsigned j=0;j<4;++j)row=logic_and_right(row);row=logic_and_left(row);
 ThmBody alternatives=view(get_thm(row)->y,boolean.Or);Symbol denied=both(h,alternatives.x);Theorem inside=rewrite(logic_and_right(logic_assume(denied)),truth(denied,fact(s,"structure-occurrence-membership",ring,x)));
 Theorem neg=logic_weaken(denied,logic_and_right(logic_and_right(logic_assume(h))));FolFold rawimage;fol_unfold_begin(&rawimage,require_function_image(s));inside=match(inside,view(get_thm(neg)->y,boolean.Not).x);fol_fold_end(&rawimage);
 Theorem first=logic_contradiction(inside,neg,alternatives.y),second=logic_and_right(logic_assume(both(h,alternatives.y)));
 Theorem size=logic_or_cases(row,first,second);size=equal_chain(table_cycle_size(&t,map,2,x,valid,node_cycles,member),size);size=equal_chain(size,logic_weaken(h,three));
 fol_unfold_begin(&rawimage,require_function_image(s));
 Theorem result=fol_rewrite_reverse(fol_all_intro(q,logic_curry(size)),def);
 fol_fold_end(&rawimage);return result;
}
static Theorem table_arities(DefinitionState*s,bool indexed,Symbol target){
 const char*valid_name=indexed?"indexed-structure-map-valid":"structure-map-valid",*node_name=indexed?"indexed-structure-node-table-cycles":"structure-node-table-cycles",*face_name=indexed?"indexed-structure-face-table-cycles":"structure-face-table-cycles";
 const char*deps[]={valid_name,node_name,face_name,"structure-occurrence-membership"};for(unsigned j=0;j<4;++j)(void)fact(s,deps[j],X,Y);(void)arithmetic_successor_one(s);(void)arithmetic_successor_zero(s);(void)set_fact(s,"nat-zero",X,Y);(void)set_fact(s,"nat-successor",X,Y);
 Symbol nc=require_nat_cardinality(s),card=require_cardinality(s),norm=require_to_nat(s),dart=require_map_darts(s),arities=require_map_ring_arities(s),ringrow=four_color_structure_require(s,SC_RING_ROW);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_finite_orbit(s),0,2},{require_natural(s),0,1},{card,0,1},{nc,0,1},{norm,0,1},{require_function_image(s),0,1},{require_injective_function(s),0,1},{dart,0,1},{require_map_node_orbit(s),0,2},{require_map_face_orbit(s),0,2},{require_successor(s),0,1},{require_natural_successor(s),0,1},{ringrow,0,2}};FolFold folds[17];fol_operators_begin(folds,17,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);Symbol map=unary(four_color_structure_require(s,SC_MAP),t.data),ring=field(t.data,SC_RING);Theorem valid=use(truth(t.g,fact(s,valid_name,X,Y)),logic_assume(t.g)),carrier=table_map_selector(&t,map,dart,p0(context.Bvar0),t.d,valid);
 Theorem cycles[2]={use(truth(t.g,fact(s,node_name,X,Y)),logic_assume(t.g)),use(truth(t.g,fact(s,face_name,X,Y)),logic_assume(t.g))};Symbol small[8];Theorem convert[8],numbers[8];native_small(s,t.g,7,small,convert,numbers);
 Theorem conclusions[2];
 conclusions[0]=table_quasicubic_rows(&t,map,ring,valid,cycles[0],carrier,convert[3]);
 Symbol ringlen=unary(t.len,ring),allop=four_color_structure_require(s,SC_RING_ALL);Theorem ringnumber=truth(t.g,list_truth(s,"list-length-natural",ring,Y)),rows=all_rows(s,allop,ringrow,ringlen,t.data,conjunct(t.check,term(allop,ringlen,t.data)),ringnumber);
 FolFold rawimage;Theorem def=opened(arities,map,ring);Symbol q=get_thm(def)->f,x=fol_witness(q,false),h=both(t.g,set_in(x,fun_image(unary(t.norm,ring))));Symbol index;
 Theorem found=list_image_index(s,ring,x,logic_and_right(logic_assume(h)),&index);Theorem row=use(fol_all_eliminate(logic_weaken(h,rows),index),logic_and_left(found));row=fol_rewrite(row,opened(ringrow,index,t.data));
 Symbol v=term(t.at,ring,index),c=term(t.at,field(t.data,SC_FACE_ORBITS),v),n=unary(t.len,c);
 Theorem member=less_member(s,v,t.d,logic_and_left(row),logic_weaken(h,t.number));
 Theorem cardinality=table_cycle_size(&t,map,1,v,valid,cycles[1],member);cardinality=equal_chain(fol_object_congruence(logic_and_right(found),unary(nc,term(require_map_face_orbit(s),ctx_lift(map),context.Bvar0))),cardinality);
 Theorem lo=logic_and_right(row);for(unsigned j=0;j<2;++j)lo=logic_and_right(lo);Theorem hi=logic_and_left(logic_and_right(lo));lo=logic_and_left(lo);
 Symbol raw2=view(get_thm(lo)->y,t.lt).x,raw7=view(get_thm(hi)->y,t.lt).y;
 lo=less_member(s,raw2,n,lo,number_normal(s,n,truth(h,list_truth(s,"list-length-natural",c,Y))));
 lo=rewrite(lo,logic_eq_congruence(sets.In,logic_weaken(h,convert[2]),logic_eq_symmetry(cardinality)));
 hi=fol_rewrite(hi,opened(t.lt,n,raw7));Theorem normalized;
 /* Normalize the small upper endpoint with its proved natural successor chain. */
 Theorem seven=logic_weaken(h,numbers[7]);
 normalized=equal_chain(fol_object_congruence(logic_weaken(h,convert[7]),unary(norm,context.Bvar0)),number_normal(s,small[7],seven));hi=rewrite(hi,logic_eq_congruence(sets.In,logic_eq_symmetry(cardinality),normalized));
 fol_unfold_begin(&rawimage,require_function_image(s));conclusions[1]=fol_rewrite_reverse(fol_all_intro(q,logic_curry(bool_implications_conjoin(lo,hi))),def);fol_fold_end(&rawimage);
 Theorem result=bool_implications_conjoin(conclusions[0],conclusions[1]);fol_fold_end(&row_scope);fol_operators_end(folds,17);return result;
}
static Theorem table_orbit_list_rows(Tables *table,bool sparse,Theorem valid,Theorem cycles){
 Tables t=*table;DefinitionState*s=t.s;
 unsigned oi=sparse?2:1;
 Symbol simple=sparse?require_map_sparse(s):require_map_simple_ring(s),orbit=sparse?require_map_node_orbit(s):require_map_face_orbit(s),
  dart=require_map_darts(s),node=require_map_node(s),rowop=four_color_structure_require(s,sparse?SC_END_ROW:SC_RING_ROW),
  inter=four_color_structure_require(s,SC_INTER),card=require_cardinality(s);
 Symbol map=unary(four_color_structure_require(s,SC_MAP),t.data),word=field(t.data,sparse?SC_ENDS:SC_RING),
  l=unary(t.norm,word),n=unary(t.len,word),nl=unary(t.len,l),cycles_table=field(t.data,sparse?SC_NODE_ORBITS:SC_FACE_ORBITS);
 Theorem carrier=table_map_selector(&t,map,dart,p0(context.Bvar0),t.d,valid);
 Theorem nodeeq=sparse?0:table_map_selector(&t,map,node,p0(p1(p1(context.Bvar0))),t.fn[2],valid);
 Theorem number=truth(t.g,list_truth(s,"list-length-natural",word,Y));
 Theorem same_length=truth(t.g,list_truth(s,"list-length-normalized",word,Y));
 Symbol allop=four_color_structure_require(s,sparse?SC_END_ALL:SC_RING_ALL);Theorem rows=all_rows(s,allop,rowop,n,t.data,conjunct(t.check,term(allop,n,t.data)),number);
 Theorem def=opened(simple,map,word);ThmBody fields=view(get_thm(def)->f,boolean.And),tail=sparse?(ThmBody){0}:view(fields.y,boolean.And);Symbol graph=view(sparse?fields.y:tail.x,require_injective_function(s)).x;ThmBody graph_call=view(graph,require_function_graph(s));Symbol body=graph_call.y;
 /* Every listed vertex is a dart. */
 Symbol image=fun_image(l),z=set_subset_witness(image,unary(dart,map)),h=both(t.g,set_in(z,image)),index;
 Theorem found=list_image_index(s,word,z,logic_and_right(logic_assume(h)),&index),row=use(fol_all_eliminate(logic_weaken(h,rows),index),logic_and_left(found));row=fol_rewrite(row,opened(rowop,index,t.data));Symbol v=term(t.at,word,index);
 Theorem bound=less_member(s,v,t.d,logic_and_left(row),logic_weaken(h,t.number));bound=rewrite(bound,logic_eq_congruence(sets.In,logic_eq_symmetry(logic_and_right(found)),logic_eq_symmetry(logic_weaken(h,carrier))));
 Theorem typed=set_subset_intro(image,unary(dart,map),logic_curry(bound));
 /* Equality of the two orbit values puts both indices in one selected fiber;
  * its checked cardinality is one. No scan of a concrete ring is involved. */
 Symbol q=fun_value_injectivity(graph),w=fol_witness(q,false),indices[]={p0(w),p1(w)};h=both(both(t.g,both(set_in(indices[0],fun_domain(graph)),set_in(indices[1],fun_domain(graph)))),eq_value(fun_apply(graph,indices[0]),fun_apply(graph,indices[1])));
 Theorem im[2],vm[2],values[2],orbit_self[2];Symbol vertices[2];
 for(unsigned j=0;j<2;++j){Symbol k=indices[j];Theorem dom=truth(h,fun_graph_domain(s,graph_call.x,body));im[j]=rewrite(logic_extract(h,set_in(k,fun_domain(graph))),logic_eq_argument(sets.In,dom,k,true));Theorem local_index=im[j];im[j]=rewrite(im[j],logic_eq_argument(sets.In,logic_weaken(h,same_length),k,true));
  row=use(fol_all_eliminate(logic_weaken(h,rows),k),im[j]);row=fol_rewrite(row,opened(rowop,k,t.data));vertices[j]=term(t.at,word,k);vm[j]=less_member(s,vertices[j],t.d,logic_and_left(row),logic_weaken(h,t.number));
  Theorem value=use(truth(h,fun_graph_value(s,graph_call.x,body,k)),local_index);value=equal_chain(value,eq_under(h,fol_value(k,body)));
  Theorem at=four_color_bounded_value(s,word,k,natural_member(s,n,k,logic_weaken(h,number),im[j]),im[j]);value=equal_chain(value,fol_object_congruence(logic_eq_symmetry(at),term(orbit,ctx_lift(map),context.Bvar0)));values[j]=value;
  Theorem self=use(truth(h,fact(s,"orbit-self",pair(t.d,t.fn[oi]),vertices[j])),vm[j]);orbit_self[j]=rewrite(self,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,table_orbit_view(&t,map,oi,vertices[j],valid))),vertices[j],true));
 }
 Theorem equal=equal_chain(equal_chain(logic_eq_symmetry(values[0]),logic_and_right(logic_assume(h))),values[1]);
 orbit_self[1]=rewrite(orbit_self[1],logic_eq_argument(sets.In,logic_eq_symmetry(equal),vertices[1],true));
 Symbol c=term(t.at,cycles_table,vertices[0]),fiber_body=set_in(term(t.at,ctx_lift(word),context.Bvar0),ctx_lift(unary(require_function_image(s),unary(t.norm,c)))),fiber=set_select(n,fiber_body);
 Theorem enumeration=use(fol_all_eliminate(logic_weaken(h,cycles),vertices[0]),vm[0]),image_eq=logic_and_left(logic_and_right(enumeration));image_eq=equal_chain(image_eq,logic_eq_symmetry(logic_weaken(h,table_orbit_view(&t,map,oi,vertices[0],valid))));
 Theorem members[2];for(unsigned j=0;j<2;++j){Theorem member=rewrite(orbit_self[j],logic_eq_argument(sets.In,logic_eq_symmetry(image_eq),vertices[j],true));Theorem meaning=kernel_chain(set_select_membership(indices[j],n,fiber_body),proof_congruence(boolean.And,proof_refl(set_in(indices[j],n)),fol_evaluate(indices[j],fiber_body)));members[j]=fol_rewrite_reverse(bool_implications_conjoin(im[j],member),meaning);}
 row=use(fol_all_eliminate(logic_weaken(h,rows),indices[0]),im[0]);row=fol_rewrite(row,opened(rowop,indices[0],t.data));Theorem one=equal_chain(sparse?logic_and_right(logic_and_right(row)):logic_and_left(logic_and_right(row)),native_one(s,h));
 Theorem counted=use(truth(h,fact(s,"structure-intersection-cardinality",n,pair(word,c))),logic_weaken(h,number));FolFold raw;fol_unfold_begin(&raw,require_function_image(s));counted=match(counted,eq_value(term(inter,n,pair(word,c)),unary(card,fiber)));fol_fold_end(&raw);
 one=equal_chain(logic_eq_symmetry(counted),one);Theorem same_index=use(truth(h,cardinal_one_members(s,fiber,indices[0],indices[1])),bool_implications_conjoin(one,bool_implications_conjoin(members[0],members[1])));
 Theorem injection=use(truth(t.g,fun_injective_from_values(graph)),bool_implications_conjoin(truth(t.g,fun_graph_function(s,graph_call.x,body)),fol_all_intro(q,logic_curry(logic_curry(same_index)))));
 if(sparse){
  FolFold rawimage,rawinj;fol_unfold_begin(&rawimage,require_function_image(s));fol_unfold_begin(&rawinj,require_injective_function(s));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(typed,injection),def);
  fol_fold_end(&rawinj);fol_fold_end(&rawimage);return result;
 }
 /* The checked successor equation is the actual cyclic node link. */
 q=tail.y;z=fol_witness(q,false);h=both(t.g,set_in(z,nl));Theorem iz=logic_and_right(logic_assume(h)),old=rewrite(iz,logic_eq_argument(sets.In,logic_weaken(h,same_length),z,true));
 row=use(fol_all_eliminate(logic_weaken(h,rows),z),old);row=fol_rewrite(row,opened(rowop,z,t.data));v=term(t.at,word,z);Theorem vd=less_member(s,v,t.d,logic_and_left(row),logic_weaken(h,t.number)),step=logic_and_left(logic_and_right(logic_and_right(row)));
 Symbol successor=unary(require_natural_successor(s),z),next=ite(eq_value(successor,n),boolean.False,successor);Theorem nextbound=use(truth(h,list_truth(s,"list-cyclic-index",word,z)),old);
 Theorem left=equal_chain(table_value(&t,2,v,vd),fol_object_congruence(logic_eq_symmetry(logic_weaken(h,nodeeq)),term(t.graph,context.Bvar0,ctx_lift(v))));
 Theorem zv=four_color_bounded_value(s,word,z,natural_member(s,n,z,logic_weaken(h,number),old),old);left=equal_chain(left,fol_object_congruence(zv,term(t.graph,ctx_lift(unary(node,map)),context.Bvar0)));
 Theorem right=four_color_bounded_value(s,word,next,natural_member(s,n,next,logic_weaken(h,number),nextbound),nextbound);
 Theorem next_eq=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,same_length)),ite(eq_value(ctx_lift(successor),context.Bvar0),boolean.False,ctx_lift(successor)));right=equal_chain(right,fol_object_congruence(next_eq,term(t.graph,ctx_lift(l),context.Bvar0)));
 step=equal_chain(equal_chain(logic_eq_symmetry(left),step),right);Theorem links=fol_all_intro(q,logic_curry(step));
 FolFold rawimage,rawinj;fol_unfold_begin(&rawimage,require_function_image(s));fol_unfold_begin(&rawinj,require_injective_function(s));Theorem result=fol_rewrite_reverse(bool_implications_conjoin(typed,bool_implications_conjoin(injection,links)),def);fol_fold_end(&rawinj);fol_fold_end(&rawimage);return result;
}
static Theorem table_orbit_list(DefinitionState*s,bool indexed,bool sparse,Symbol target){
 const char*valid_name=indexed?"indexed-structure-map-valid":"structure-map-valid",*cycles_name=sparse?(indexed?"indexed-structure-node-table-cycles":"structure-node-table-cycles"):(indexed?"indexed-structure-face-table-cycles":"structure-face-table-cycles");
 const char*deps[]={valid_name,cycles_name,"structure-intersection-cardinality","orbit-self"};for(unsigned j=0;j<4;++j)(void)fact(s,deps[j],X,Y);
 (void)cardinal_one_members(s,X,Y,X);(void)fun_injective_from_values(X);(void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_value(s,X,Y,X);(void)list_truth(s,"list-length-normalized",X,Y);(void)list_truth(s,"list-cyclic-index",X,Y);
 Symbol orbit=sparse?require_map_node_orbit(s):require_map_face_orbit(s),dart=require_map_darts(s),node=require_map_node(s),
  rowop=four_color_structure_require(s,sparse?SC_END_ROW:SC_RING_ROW),inter=four_color_structure_require(s,SC_INTER),
  card=require_cardinality(s),sel=require_select(s);
 FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_finite_orbit(s),0,2},{require_natural(s),0,1},{card,0,1},{require_injective_function(s),0,1},{dart,0,1},{node,0,1},{orbit,0,2},{rowop,0,2},{inter,0,2},{sel,2,2},{require_function_graph(s),2,2},{require_natural_successor(s),0,1},{require_function_image(s),0,1}};FolFold folds[17];fol_operators_begin(folds,17,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);
 Theorem valid=use(truth(t.g,fact(s,valid_name,X,Y)),logic_assume(t.g));
 Theorem cycles=use(truth(t.g,fact(s,cycles_name,X,Y)),logic_assume(t.g));
 Theorem result=table_orbit_list_rows(&t,sparse,valid,cycles);
 fol_fold_end(&row_scope);fol_operators_end(folds,17);return result;
}
/* The graph-level conclusions use the already checked table semantics. */
static Theorem table_plain_rows(Tables *table,Symbol map,Theorem valid,Theorem carrier){
 Tables t=*table;DefinitionState*s=t.s;
 Symbol plain=require_map_plain(s),dart=require_map_darts(s),edge=require_map_edge(s);
 Theorem edgeeq=table_map_selector(&t,map,edge,p0(p1(context.Bvar0)),t.fn[0],valid);
 Theorem pd=opened(plain,map,map);Symbol q=get_thm(pd)->f,x=fol_witness(q,false),h=both(t.g,set_in(x,unary(dart,map))),ex=term(t.at,t.tables[0],x);
 Theorem member=rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_weaken(h,carrier),x,true)),em=table_bound(&t,0,x,member),r=logic_and_left(logic_and_right(table_row(&t,x,member)));
 for(unsigned i=0;i<3;++i)r=logic_and_right(r);
 Theorem different=logic_and_left(r),involution=logic_and_left(logic_and_right(r));
 Theorem v=equal_chain(table_value(&t,0,x,member),fol_object_congruence(logic_eq_symmetry(logic_weaken(h,edgeeq)),term(t.graph,context.Bvar0,ctx_lift(x))));
 Theorem vv=equal_chain(table_value(&t,0,ex,em),fol_object_congruence(logic_eq_symmetry(logic_weaken(h,edgeeq)),term(t.graph,context.Bvar0,ctx_lift(ex))));
 vv=equal_chain(vv,fol_object_congruence(v,term(t.graph,ctx_lift(unary(edge,map)),context.Bvar0)));
 involution=equal_chain(logic_eq_symmetry(vv),involution);different=rewrite(different,fol_object_congruence(v,unary(boolean.Not,eq_value(context.Bvar0,ctx_lift(x)))));
 return fol_rewrite_reverse(fol_all_intro(q,logic_curry(bool_implications_conjoin(involution,different))),pd);
}
static Theorem table_plain_connected(DefinitionState*s,bool indexed,Symbol target){
 const char*valid_name=indexed?"indexed-structure-map-valid":"structure-map-valid",*connected_name=indexed?"indexed-structure-connected":"structure-connected";
 (void)fact(s,valid_name,X,Y);(void)fact(s,connected_name,X,Y);(void)fact(s,"component-family-singleton",X,Y);
 (void)cardinal_truth(s,"cardinality-singleton",X,Y);(void)arithmetic(s,"to-nat-identity",X,Y);(void)arithmetic_successor_zero(s);(void)set_fact(s,"nat-zero",X,Y);(void)set_fact(s,"nat-successor",X,Y);
 Symbol connected=require_map_connected(s),dart=require_map_darts(s),edge=require_map_edge(s),card=require_cardinality(s),nc=require_nat_cardinality(s),norm=require_to_nat(s),component=require_map_components(s);
 FolOperator ops[]={{require_list_length(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_natural(s),0,1},{card,0,1},{nc,0,1},{norm,0,1},{component,0,1},{dart,0,1},{edge,0,1}};FolFold folds[11];fol_operators_begin(folds,11,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);Symbol map=unary(four_color_structure_require(s,SC_MAP),t.data);
 Theorem valid=use(truth(t.g,fact(s,valid_name,X,Y)),logic_assume(t.g));
 Theorem carrier=table_map_selector(&t,map,dart,p0(context.Bvar0),t.d,valid);
 Theorem isplain=table_plain_rows(&t,map,valid,carrier);
 Theorem root=less_member(s,boolean.False,t.d,conjunct(t.lengths,term(t.lt,boolean.False,t.d)),t.number);
 root=rewrite(root,logic_eq_argument(sets.In,logic_eq_symmetry(carrier),boolean.False,true));
 Theorem reaches=use(truth(t.g,fact(s,connected_name,X,Y)),logic_assume(t.g));
 Theorem components=use(truth(t.g,fact(s,"component-family-singleton",map,boolean.False)),bool_implications_conjoin(root,reaches));
 Theorem size=equal_chain(fol_object_congruence(components,unary(card,context.Bvar0)),truth(t.g,cardinal_truth(s,"cardinality-singleton",unary(dart,map),Y)));
 Theorem one=use(truth(t.g,set_fact(s,"nat-successor",boolean.False,Y)),truth(t.g,set_fact(s,"nat-zero",X,Y)));one=fol_rewrite(one,proof_diagonal_congruence(require_natural(s),arithmetic_successor_zero(s)));
 size=equal_chain(eq_under(t.g,opened(nc,unary(component,map),unary(component,map))),fol_object_congruence(size,unary(norm,context.Bvar0)));size=equal_chain(size,number_normal(s,boolean.True,one));
 Theorem cd=opened(connected,map,map);Symbol two=view(get_thm(cd)->f,sets.In).y;
 Theorem member_one=truth(t.g,proof_symm(proof_trans(set_upair_membership(boolean.True,boolean.False,boolean.True),proof_trans(proof_congruence(boolean.Or,proof_refl(eq_value(boolean.True,boolean.False)),proof_symm(proof_equation(eq_reflexive(boolean.True)))),bool_or_true(eq_value(boolean.True,boolean.False))))));
 member_one=fol_rewrite_reverse(member_one,proof_congruence(sets.In,proof_refl(boolean.True),opened(two,X,Y)));
 Theorem isconnected=rewrite(member_one,logic_eq_argument(sets.In,logic_eq_symmetry(size),two,false));isconnected=fol_rewrite_reverse(isconnected,cd);
 Theorem result=bool_implications_conjoin(isplain,isconnected);fol_fold_end(&row_scope);fol_operators_end(folds,11);return result;
}
/* Symmetry of a finite permutation orbit connects the face-band union to
 * disjointness. This is a semantic set theorem, independent of table checks. */
static Theorem map_face_symmetric(DefinitionState*s,Symbol map,Symbol a,Symbol b,Theorem member){
 Symbol g=get_thm(member)->x,d=unary(require_map_darts(s),map),f=unary(require_map_face(s),map),orbit=require_map_face_orbit(s);
 Theorem parts=truth(g,fact(s,"map-permutations",map,Y)),finite=logic_and_left(parts),perm=logic_and_right(logic_and_right(logic_and_right(parts)));
 member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(b),opened(orbit,map,a)));
 Theorem result=use(truth(g,fact(s,"orbit-symmetric",pair(d,f),pair(a,b))),bool_implications_conjoin(finite,bool_implications_conjoin(perm,member)));
 return fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(a),opened(orbit,map,b)));
}
static Theorem band_membership(DefinitionState*s,Symbol map,Symbol word,Symbol x){
 Theorem def=opened(require_map_face_band(s),map,word);ThmBody un=view(get_thm(def)->f,sets.Iunion);
 return kernel_chain(proof_congruence(sets.In,proof_refl(x),def),set_iunion_membership(x,un.x,un.y));
}
static Theorem face_band_complement(DefinitionState*s){
 (void)fact(s,"map-permutations",X,Y);(void)fact(s,"orbit-symmetric",X,Y);
 Symbol orbit=require_map_face_orbit(s),band=require_map_face_band(s),image=require_function_image(s),normal=require_to_list(s);
 FolOperator ops[]={{orbit,0,2},{band,0,2},{image,0,1},{normal,0,1},{require_map_darts(s),0,1},{require_map_face(s),0,1},{require_finite_orbit(s),0,2},{require_permutation_on(s),0,2},{require_finite(s),0,1}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol map=p0(X),word=p1(X),a=term(orbit,map,Y),b=unary(image,unary(normal,word)),hit=set_in(Y,term(band,map,word)),no=unary(boolean.Not,hit),dis=set_disjoint(a,b);
 Theorem dd=set_disjoint_definition(a,b);Symbol q=get_thm(dd)->f,z=fol_witness(q,false),h=both(no,set_in(z,a)),k=both(h,set_in(z,b));
 Theorem reverse=map_face_symmetric(s,map,Y,z,logic_extract(k,set_in(z,a))),bm=band_membership(s,map,word,Y);Symbol ex=get_thm(bm)->f;
 Theorem there=fol_exists_intro(ex,z,bool_implications_conjoin(logic_and_right(logic_assume(k)),reverse));there=fol_rewrite_reverse(there,bm);
 Theorem forward=fol_rewrite_reverse(fol_all_intro(q,logic_curry(refute_last(logic_contradiction(there,logic_extract(k,no),boolean.False)))),dd);
 h=both(dis,hit);Theorem witness=fol_rewrite(logic_and_right(logic_assume(h)),bm);z=fol_witness(get_thm(witness)->y,true);Theorem parts=fol_exists_eliminate(witness);
 reverse=map_face_symmetric(s,map,z,Y,logic_and_right(parts));Theorem absent=set_disjoint_member(a,b,z,logic_weaken(h,logic_assume(dis)),reverse);
 Theorem backward=refute_last(logic_contradiction(logic_and_left(parts),absent,boolean.False));
 Theorem result=logic_close(logic_equivalence(truth(boolean.True,forward),truth(boolean.True,backward)));fol_operators_end(folds,9);return result;
}
typedef struct {Tables t;Symbol map,ring,cycle_table,input;Theorem valid,carrier,cycles,permutation,finite,index_check;bool indexed;} Patch;
static Patch patch_setup(DefinitionState*s,bool indexed,Symbol target,FolFold*rows){
 Patch p={.t=table_setup(s,indexed,target,rows),.indexed=indexed};Tables*t=&p.t;p.map=unary(four_color_structure_require(s,SC_MAP),t->data);p.ring=field(t->data,SC_RING);p.cycle_table=field(t->data,SC_FACE_ORBITS);
 p.valid=use(truth(t->g,fact(s,indexed?"indexed-structure-map-valid":"structure-map-valid",X,Y)),logic_assume(t->g));p.carrier=table_map_selector(t,p.map,require_map_darts(s),p0(context.Bvar0),t->d,p.valid);
 p.cycles=use(truth(t->g,fact(s,indexed?"indexed-structure-face-table-cycles":"structure-face-table-cycles",X,Y)),logic_assume(t->g));
 Theorem valid=fol_rewrite(p.valid,opened(require_is_finite_map(s),p.map,p.map));p.finite=match(logic_and_left(valid),unary(require_finite(s),t->d));p.permutation=logic_and_left(logic_and_right(logic_and_right(logic_and_right(valid))));p.permutation=match(p.permutation,term(require_permutation_on(s),t->d,t->fn[1]));
 if(indexed){p.input=pair(t->tables[1],pair(p.cycle_table,p1(p1(X))));p.index_check=logic_and_right(logic_and_right(fol_rewrite(logic_assume(t->g),opened(four_color_orbit_structure_require(s,OC_CHECK),X,X))));}
 return p;
}
static Theorem patch_image(Patch*p,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;Theorem image=logic_and_left(logic_and_right(use(fol_all_eliminate(logic_weaken(g,p->cycles),x),member)));
 return equal_chain(image,logic_eq_symmetry(logic_weaken(g,table_orbit_view(&p->t,p->map,1,x,p->valid))));
}
static Theorem patch_head(Patch*p,Symbol x,Theorem member){
 Tables*t=&p->t;DefinitionState*s=t->s;Symbol g=get_thm(member)->x,orb=require_finite_orbit(s),head=term(t->at,term(t->at,p->cycle_table,x),boolean.False);
 Theorem perm=rewrite(logic_weaken(g,p->permutation),fol_object_congruence(logic_eq_symmetry(logic_weaken(g,t->length[1])),term(require_permutation_on(s),context.Bvar0,ctx_lift(t->fn[1]))));
 Theorem bound=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,t->length[1])),x,true));
 Theorem result=use(truth(g,fact(s,"indexed-orbit-head",p->input,x)),bool_implications_conjoin(logic_weaken(g,p->index_check),bool_implications_conjoin(perm,bound)));
 Theorem carrier=fol_object_congruence(logic_weaken(g,t->length[1]),term(orb,pair(context.Bvar0,ctx_lift(t->fn[1])),ctx_lift(x)));
 return rewrite(result,logic_eq_argument(sets.In,carrier,head,true));
}
static Theorem patch_face_member(Patch*p,Symbol root,Symbol x,Theorem root_bound,Theorem x_bound,Theorem evidence){
 Tables*t=&p->t;DefinitionState*s=t->s;Symbol g=get_thm(evidence)->x;Theorem result;
 if(!p->indexed){Symbol c=term(t->at,p->cycle_table,root);result=rewrite(evidence,truth(g,fact(s,"structure-occurrence-membership",c,x)));return rewrite(result,logic_eq_argument(sets.In,patch_image(p,root,root_bound),x,true));}
 Symbol head=term(t->at,term(t->at,p->cycle_table,root),boolean.False),desc=pair(t->d,t->fn[1]),orb=require_finite_orbit(s);
 Theorem hr=patch_head(p,root,root_bound),hx=patch_head(p,x,x_bound);hx=rewrite(hx,logic_eq_argument(sets.In,logic_eq_symmetry(evidence),term(orb,desc,x),false));

 Theorem a=use(truth(g,fact(s,"orbit-equal",desc,pair(root,head))),bool_implications_conjoin(logic_weaken(g,p->finite),bool_implications_conjoin(logic_weaken(g,p->permutation),hr)));
 Theorem b=use(truth(g,fact(s,"orbit-equal",desc,pair(x,head))),bool_implications_conjoin(logic_weaken(g,p->finite),bool_implications_conjoin(logic_weaken(g,p->permutation),hx)));
 Theorem same=equal_chain(a,logic_eq_symmetry(b));result=use(truth(g,fact(s,"orbit-self",desc,x)),x_bound);result=rewrite(result,logic_eq_argument(sets.In,logic_eq_symmetry(same),x,true));
 result=rewrite(result,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,table_orbit_view(t,p->map,1,root,p->valid))),x,true));return result;
}
static Theorem select_operation_member(DefinitionState*s,Symbol operation,Symbol first,Symbol second,Symbol x){
 Theorem d=opened(operation,first,second);ThmBody selected=view(get_thm(d)->f,require_select(s));
 Theorem eq=kernel_chain(proof_congruence(sets.In,proof_refl(x),d),set_select_membership(x,selected.x,selected.y));
 return kernel_chain(eq,proof_congruence(boolean.And,proof_refl(set_in(x,selected.x)),fol_evaluate(x,selected.y)));
}
static Theorem patch_kernel(Patch*p,Symbol x,Theorem bound,Theorem zero){
 Tables*t=&p->t;DefinitionState*s=t->s;Symbol g=get_thm(bound)->x,c=term(t->at,p->cycle_table,x);
 Theorem dis=rewrite(zero,truth(g,fact(s,"structure-intersection-disjoint",c,p->ring)));Theorem im=patch_image(p,x,bound);dis=rewrite(dis,fol_object_congruence(im,set_disjoint(context.Bvar0,ctx_lift(unary(require_function_image(s),unary(t->norm,p->ring))))));
 Theorem no=rewrite(dis,logic_eq_symmetry(truth(g,fact(s,"map-face-band-complement",pair(p->map,p->ring),x))));
 Theorem md=rewrite(bound,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,p->carrier)),x,true));
 return fol_rewrite_reverse(bool_implications_conjoin(md,no),select_operation_member(s,require_map_ring_kernel(s),p->map,p->ring,x));
}
static Theorem patch_zero(Patch*p,Symbol x,Theorem bound,Theorem kernel_member){
 Tables*t=&p->t;DefinitionState*s=t->s;Symbol g=get_thm(bound)->x,c=term(t->at,p->cycle_table,x);Theorem parts=fol_rewrite(kernel_member,select_operation_member(s,require_map_ring_kernel(s),p->map,p->ring,x));
 Theorem dis=rewrite(logic_and_right(parts),truth(g,fact(s,"map-face-band-complement",pair(p->map,p->ring),x)));dis=rewrite(dis,fol_object_congruence(logic_eq_symmetry(patch_image(p,x,bound)),set_disjoint(context.Bvar0,ctx_lift(unary(require_function_image(s),unary(t->norm,p->ring))))));
 return rewrite(dis,logic_eq_symmetry(truth(g,fact(s,"structure-intersection-disjoint",c,p->ring))));
}
static Theorem patch_adjacent(Patch*p,Symbol a,Symbol b,Symbol v,Theorem in_a,Theorem across_in_b,Theorem bound){
 Tables*t=&p->t;DefinitionState*s=t->s;Symbol g=get_thm(bound)->x,edge=require_map_edge(s),adj=require_map_face_adjacent(s);
 Theorem ee=table_map_selector(t,p->map,edge,p0(p1(context.Bvar0)),t->fn[0],p->valid),value=equal_chain(table_value(t,0,v,bound),fol_object_congruence(logic_eq_symmetry(logic_weaken(g,ee)),term(t->graph,context.Bvar0,ctx_lift(v))));
 across_in_b=rewrite(across_in_b,logic_eq_argument(sets.In,value,term(require_map_face_orbit(s),p->map,b),false));
 Theorem def=opened(adj,p->map,pair(a,b));Theorem result=fol_exists_intro(get_thm(def)->f,v,bool_implications_conjoin(in_a,across_in_b));return fol_rewrite_reverse(result,def);
}
static Theorem table_radius(DefinitionState*s,bool indexed,Symbol target){
 const char*deps[]={indexed?"indexed-structure-map-valid":"structure-map-valid",indexed?"indexed-structure-face-table-cycles":"structure-face-table-cycles","map-face-band-complement","structure-intersection-disjoint","structure-occurrence-membership","orbit-equal","orbit-self"};for(unsigned j=0;j<7;++j)(void)fact(s,deps[j],X,Y);if(indexed)(void)fact(s,"indexed-orbit-head",X,Y);
 Symbol region=require_map_region(s),kernel=require_map_ring_kernel(s),radius=require_map_radius_two(s),at_radius=require_at_radius_two(s),orb=require_map_face_orbit(s),image=require_function_image(s);
 FolOperator ops[]={{region,0,2},{kernel,0,2},{radius,0,2},{at_radius,0,2},{orb,0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},{image,0,1},{require_map_face_adjacent(s),0,2},{sets.Disjoint,0,2}};FolFold folds[20];fol_operators_begin(folds,20,ops);
 FolFold row_scope;Patch p=patch_setup(s,indexed,target,&row_scope);Tables*t=&p.t;Symbol g=t->g,center=field(t->data,SC_CENTER),kset=term(kernel,p.map,p.ring),area=term(region,p.map,kset),inter=four_color_structure_require(s,SC_INTER),cc=term(t->at,p.cycle_table,center);
 Theorem cm=less_member(s,center,t->d,conjunct(t->check,term(t->lt,center,t->d)),t->number),cz=conjunct(t->check,eq_value(term(inter,unary(t->len,cc),pair(cc,p.ring)),boolean.False)),ck=patch_kernel(&p,center,cm,cz),cmd=rewrite(cm,logic_eq_argument(sets.In,logic_eq_symmetry(p.carrier),center,true));
 Theorem ca=fol_rewrite_reverse(bool_implications_conjoin(cmd,ck),select_operation_member(s,region,p.map,kset,center));
 Theorem rd=opened(radius,p.map,kset);Symbol exists=get_thm(rd)->f;ThmBody inst=view(get_thm(fol_evaluate(center,fol_body(exists,true)))->f,boolean.And);Symbol q=inst.y,x=fol_witness(q,false),h=both(g,set_in(x,area));
 Theorem xp=fol_rewrite(logic_and_right(logic_assume(h)),select_operation_member(s,region,p.map,kset,x)),xm=rewrite(logic_and_left(xp),logic_eq_argument(sets.In,logic_weaken(h,p.carrier),x,true));
 Theorem zero=patch_zero(&p,x,xm,logic_and_right(xp)),row=table_row(t,x,xm);for(unsigned j=0;j<5;++j)row=logic_and_right(row);ThmBody arms=view(get_thm(row)->y,boolean.Or);
 Symbol bad=both(h,arms.x),good=both(h,arms.y);Theorem positive=logic_and_right(logic_assume(good));
 Symbol w=term(t->at,field(t->data,SC_RADIUS),x),z=p0(w),a=p0(p1(w)),b=p1(p1(w)),zc=term(t->at,p.cycle_table,z),ea=term(t->at,t->tables[0],a),eb=term(t->at,t->tables[0],b);
 Theorem zm=less_member(s,z,t->d,conjunct(positive,term(t->lt,z,t->d)),logic_weaken(good,t->number)),am=less_member(s,a,t->d,conjunct(positive,term(t->lt,a,t->d)),logic_weaken(good,t->number)),bm=less_member(s,b,t->d,conjunct(positive,term(t->lt,b,t->d)),logic_weaken(good,t->number));
 Theorem zk=patch_kernel(&p,z,zm,conjunct(positive,eq_value(term(inter,unary(t->len,zc),pair(zc,p.ring)),boolean.False))),zmd=rewrite(zm,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(good,p.carrier)),z,true));
 Theorem za=fol_rewrite_reverse(bool_implications_conjoin(zmd,zk),select_operation_member(s,region,p.map,kset,z)),zi=fol_rewrite_reverse(bool_implications_conjoin(zmd,za),select_operation_member(s,region,p.map,area,z));
 Theorem evidence=positive;for(unsigned j=0;j<4;++j)evidence=logic_and_right(evidence);Theorem es[4];for(unsigned j=0;j<3;++j){es[j]=logic_and_left(evidence);evidence=logic_and_right(evidence);}es[3]=evidence;
 Theorem a1=patch_face_member(&p,center,a,logic_weaken(good,cm),am,es[0]),a2=patch_face_member(&p,z,ea,zm,table_bound(t,0,a,am),es[1]),b1=patch_face_member(&p,x,b,logic_weaken(good,xm),bm,es[2]),b2=patch_face_member(&p,z,eb,zm,table_bound(t,0,b,bm),es[3]);
 Theorem adj1=patch_adjacent(&p,center,z,a,a1,a2,am),adj2=patch_adjacent(&p,x,z,b,b1,b2,bm);
 Theorem ad=opened(at_radius,pair(p.map,area),pair(center,x)),az=fol_exists_intro(get_thm(ad)->f,z,bool_implications_conjoin(zi,bool_implications_conjoin(adj1,adj2)));az=fol_rewrite_reverse(az,ad);
 /* The native list-count alias may already have been introduced by the
  * computational prefix. Align its proved equation before contradiction. */
 Theorem denied=match(logic_and_right(logic_assume(bad)),unary(boolean.Not,get_thm(zero)->y));
 Theorem impossible=logic_contradiction(logic_weaken(bad,zero),denied,get_thm(az)->y),each=logic_or_cases(row,impossible,az),all=fol_all_intro(q,logic_curry(each));
 Theorem result=fol_rewrite_reverse(fol_exists_intro(exists,center,bool_implications_conjoin(ca,all)),rd);fol_fold_end(&row_scope);fol_operators_end(folds,20);return result;
}
/* Endpoint lists are characterized extensionally by their even and odd values.
 * One bounded induction appends two values; no concrete contract is traversed. */
static Theorem natural_sum_number(DefinitionState*s,Symbol a,Symbol b,Theorem na,Theorem nb){return logic_and_left(use(truth(get_thm(na)->x,arithmetic(s,"natural-add-interval",a,b)),bool_implications_conjoin(na,nb)));}
static Theorem natural_sum_next(DefinitionState*s,Symbol a,Symbol b,Theorem na,Theorem nb){
 Symbol g=get_thm(na)->x,sum=require_integer_add(s);Theorem ns=natural_sum_number(s,a,b,na,nb),next=use(truth(g,arithmetic(s,"int-succ-natural",b,Y)),nb);
 Theorem t=fol_object_congruence(logic_eq_symmetry(next),term(sum,ctx_lift(a),context.Bvar0));t=equal_chain(t,truth(g,arithmetic(s,"int-add-succ-right",a,b)));return equal_chain(t,use(truth(g,arithmetic(s,"int-succ-natural",term(sum,a,b),Y)),ns));
}
static Theorem double_next(DefinitionState*s,Symbol k,Theorem nk){
 Symbol g=get_thm(nk)->x,succ=require_successor(s),sn=unary(succ,k);Theorem ns=use(truth(g,set_fact(s,"nat-successor",k,Y)),nk);
 Theorem t=natural_sum_next(s,sn,k,ns,nk),comm=truth(g,arithmetic(s,"int-add-comm",sn,k));
 comm=equal_chain(comm,natural_sum_next(s,k,k,nk,nk));return equal_chain(t,fol_object_congruence(comm,unary(succ,context.Bvar0)));
}
static Theorem snoc_pair(DefinitionState*s,Symbol l,Symbol a,Symbol b){
 Symbol cat=require_list_concat(s),single=require_list_singleton(s),snoc=require_list_snoc(s),cons=require_list_cons(s),sa=unary(single,a),sb=unary(single,b),inner=term(snoc,l,a);
 Theorem t=opened(snoc,inner,b);t=kernel_chain(t,proof_congruence(cat,opened(snoc,l,a),proof_refl(sb)));t=kernel_chain(t,list_equation(s,"list-concat-assoc",pair(l,sa),sb));
 Theorem one=kernel_chain(opened(cons,b,boolean.False),list_equation(s,"list-concat-empty-right",sb,Y));
 Theorem fixed=use(truth(boolean.True,list_truth(s,"to-list-identity",sb,Y)),truth(boolean.True,list_truth(s,"list-singleton-valid",b,Y)));one=kernel_chain(one,exact(logic_close(fixed)));
 Theorem two=kernel_chain(opened(cons,a,term(cons,b,boolean.False)),proof_congruence(cat,proof_refl(sa),one));return kernel_chain(t,proof_congruence(cat,proof_refl(l),proof_symm(two)));
}
static Theorem graph_zero(DefinitionState*s,Symbol body){
 Theorem d=opened(require_function_graph(s),boolean.False,body);ThmBody im=view(get_thm(d)->f,sets.Image);return kernel_chain(d,set_image_empty(im.y));
}
typedef struct {DefinitionState*s;Symbol graph,word,body,n;Theorem length;} EndpointFinal;
static Theorem endpoint_final_value(Symbol i,Symbol h,void*data){
 EndpointFinal*c=data;DefinitionState*s=c->s;Theorem im=rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_weaken(h,c->length),i,true));
 Theorem value=use(truth(h,fun_graph_value(s,c->n,c->body,i)),im);value=equal_chain(value,eq_under(h,fol_value(i,c->body)));
 Theorem ni=natural_member(s,c->n,i,truth(h,list_truth(s,"list-length-natural",c->word,Y)),im);
 return equal_chain(value,four_color_bounded_value(s,c->word,i,ni,im));
}
static Theorem table_endpoints(DefinitionState*s,bool indexed,Symbol target){
 (void)fact(s,indexed?"indexed-structure-map-valid":"structure-map-valid",X,Y);(void)list_graph_snoc(s,X,Y);(void)four_color_add_natural(s,X,Y);
 const char*ld[]={"bounded-induction","list-length-natural","list-graph-shape","to-list-valid","list-concat-assoc","list-concat-empty-right","list-singleton-valid","to-list-identity"};for(unsigned j=0;j<8;++j)(void)list_truth(s,ld[j],X,Y);
 const char*sd[]={"nat-zero","nat-successor","nat-member","nat-recursion-zero","nat-recursion-successor"};for(unsigned j=0;j<5;++j)(void)set_fact(s,sd[j],X,Y);
 const char*ad[]={"natural-add-interval","int-succ-natural","int-add-succ-right","int-add-comm","int-add-zero-right","int-natural","to-int-identity"};for(unsigned j=0;j<7;++j)(void)arithmetic(s,ad[j],X,Y);
 Symbol ends=require_map_contract_darts(s),rec=require_natural_recursion(s),succ=require_successor(s),sum=require_integer_add(s),graph=require_function_graph(s),cat=require_list_concat(s),cons=require_list_cons(s),at=four_color_structure_require(s,SC_AT),nat=require_natural(s),snoc=require_list_snoc(s);
 FolOperator ops[]={{ends,0,2},{rec,2,2},{succ,0,1},{sum,0,2},{graph,2,2},{cat,0,2},{cons,0,2},{at,0,2},{nat,0,1},{snoc,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_map_edge(s),0,1},{four_color_structure_require(s,SC_ADD),0,2},{require_list_singleton(s),0,1},{require_natural_successor(s),0,1},{four_color_structure_require(s,SC_CONTRACT_ROW),0,2}};FolFold folds[18];fol_operators_begin(folds,18,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);Symbol g=t.g,map=unary(four_color_structure_require(s,SC_MAP),t.data),word=field(t.data,SC_CONTRACT),out=field(t.data,SC_ENDS),n=unary(t.len,word),m=unary(t.len,out),edge=require_map_edge(s);
 Theorem number=truth(g,list_truth(s,"list-length-natural",word,Y)),valid=use(truth(g,fact(s,indexed?"indexed-structure-map-valid":"structure-map-valid",X,Y)),logic_assume(g)),edgeeq=table_map_selector(&t,map,edge,p0(p1(context.Bvar0)),t.fn[0],valid);
 Symbol rowop=four_color_structure_require(s,SC_CONTRACT_ROW),allop=four_color_structure_require(s,SC_CONTRACT_ALL);Theorem rows=all_rows(s,allop,rowop,n,t.data,conjunct(t.check,term(allop,n,t.data)),number);
 Theorem definition=opened(ends,map,word);ThmBody recurrence=view(get_thm(definition)->f,rec);Symbol body=recurrence.y,prefixbody=term(at,ctx_lift(out),context.Bvar0),b=context.Bvar0;
 Symbol run=term(rec,pair(boolean.False,b),ctx_comp(body,ctx_keep(context.Tail))),prefix=term(graph,term(sum,b,b),ctx_comp(prefixbody,ctx_keep(context.Tail))),predicate=eq_value(run,prefix);
 Theorem induction=truth(g,list_truth(s,"bounded-induction",n,predicate));ThmBody prem=view(view(get_thm(induction)->y,boolean.Impl).x,boolean.And),rest=view(prem.y,boolean.And);Symbol q=rest.y,k=fol_witness(q,false),member=set_in(k,n),evaluated=get_thm(fol_evaluate(k,view(q,quantifiers.AllImpl).y))->f;ThmBody stepform=view(evaluated,boolean.Impl);Symbol h=both(both(g,member),stepform.x);
 Theorem nk=natural_member(s,n,k,logic_weaken(h,number),logic_extract(h,member)),nd=natural_sum_number(s,k,k,nk,nk);Symbol d=term(sum,k,k),d1=unary(succ,d);
 Theorem row=use(fol_all_eliminate(logic_weaken(h,rows),k),logic_extract(h,member));row=fol_rewrite(row,opened(rowop,k,t.data));Symbol v=term(at,word,k);Theorem vd=less_member(s,v,t.d,logic_and_left(row),logic_weaken(h,t.number));
 Theorem evdef=equal_chain(table_value(&t,0,v,vd),fol_object_congruence(logic_eq_symmetry(logic_weaken(h,edgeeq)),term(t.graph,context.Bvar0,ctx_lift(v))));
 Theorem vdef=four_color_bounded_value(s,word,k,nk,logic_extract(h,member));evdef=equal_chain(evdef,fol_object_congruence(vdef,term(t.graph,ctx_lift(unary(edge,map)),context.Bvar0)));
 Theorem indices=native_sum(s,k,k,nk,nk),first=logic_and_left(logic_and_right(row)),second=logic_and_left(logic_and_right(logic_and_right(row)));
 first=equal_chain(logic_eq_symmetry(fol_object_congruence(indices,term(at,ctx_lift(out),context.Bvar0))),first);
 Theorem nextindex=equal_chain(fol_object_congruence(indices,unary(require_natural_successor(s),context.Bvar0)),equal_chain(eq_under(h,opened(require_natural_successor(s),d,d)),fol_object_congruence(number_normal(s,d,nd),unary(succ,context.Bvar0))));
 second=equal_chain(logic_eq_symmetry(fol_object_congruence(nextindex,term(at,ctx_lift(out),context.Bvar0))),second);
 Symbol old=term(rec,pair(boolean.False,k),body),p=term(graph,d,prefixbody);Theorem ih=match(logic_extract(h,stepform.x),eq_value(old,p));
 Theorem step=use(truth(h,set_fact(s,"nat-recursion-successor",pair(boolean.False,k),body)),nk);step=equal_chain(step,eq_under(h,fol_value(pair(k,old),body)));
 Theorem pairvalues=object_two(cons,logic_eq_symmetry(vdef),object_two(cons,logic_eq_symmetry(evdef),truth(h,eq_reflexive(boolean.False))));step=equal_chain(step,object_two(cat,ih,pairvalues));
 Theorem pp=use(truth(h,list_graph_snoc(s,d1,prefixbody)),use(truth(h,set_fact(s,"nat-successor",d,Y)),nd));pp=equal_chain(pp,object_two(snoc,use(truth(h,list_graph_snoc(s,d,prefixbody)),nd),eq_under(h,fol_value(d1,prefixbody))));
 pp=equal_chain(pp,object_two(snoc,object_two(snoc,truth(h,eq_reflexive(p)),eq_under(h,fol_value(d,prefixbody))),truth(h,eq_reflexive(term(at,out,d1)))));
 pp=equal_chain(pp,eq_under(h,snoc_pair(s,p,term(at,out,d),term(at,out,d1))));pp=equal_chain(pp,object_two(cat,truth(h,eq_reflexive(p)),object_two(cons,first,object_two(cons,second,truth(h,eq_reflexive(boolean.False))))));
 step=equal_chain(step,logic_eq_symmetry(pp));Theorem doubled=double_next(s,k,nk);step=equal_chain(step,fol_object_congruence(logic_eq_symmetry(doubled),term(graph,context.Bvar0,ctx_comp(prefixbody,ctx_keep(context.Tail)))));
 step=match(step,stepform.y);Theorem all=fol_all_intro(q,logic_curry(logic_curry(step)));
 Theorem zero=truth(g,set_fact(s,"nat-zero",X,Y)),zi=use(truth(g,arithmetic(s,"int-natural",boolean.False,Y)),zero),zn=use(truth(g,arithmetic(s,"to-int-identity",boolean.False,Y)),zi),sumzero=equal_chain(truth(g,arithmetic(s,"int-add-zero-right",boolean.False,Y)),zn);
 Theorem base=truth(g,set_fact(s,"nat-recursion-zero",boolean.False,body)),pz=equal_chain(fol_object_congruence(sumzero,term(graph,context.Bvar0,ctx_comp(prefixbody,ctx_keep(context.Tail)))),eq_under(g,graph_zero(s,prefixbody)));base=equal_chain(base,logic_eq_symmetry(pz));base=fol_rewrite_reverse(base,rounded_value(boolean.False,predicate));
 Theorem done=use(induction,bool_implications_conjoin(number,bool_implications_conjoin(base,all)));done=fol_rewrite(done,rounded_value(n,predicate));done=equal_chain(eq_under(g,definition),done);
 Symbol twice=term(four_color_structure_require(s,SC_ADD),n,n);Theorem length=equal_chain(conjunct(t.check,eq_value(m,twice)),native_sum(s,n,n,number,number));done=equal_chain(done,fol_object_congruence(logic_eq_symmetry(length),term(graph,context.Bvar0,ctx_comp(prefixbody,ctx_keep(context.Tail)))));
 EndpointFinal f={s,term(graph,m,prefixbody),out,prefixbody,m,0};Theorem shape=use(truth(g,list_truth(s,"list-graph-shape",m,prefixbody)),truth(g,list_truth(s,"list-length-natural",out,Y)));f.length=logic_and_right(shape);Theorem lengths=equal_chain(f.length,logic_eq_symmetry(truth(g,list_truth(s,"list-length-normalized",out,Y))));
 Theorem identity=list_extensionality(s,f.graph,unary(t.norm,out),logic_and_left(shape),truth(g,list_truth(s,"to-list-valid",out,Y)),lengths,endpoint_final_value,&f);done=equal_chain(done,identity);
 fol_fold_end(&row_scope);fol_operators_end(folds,18);return done;
}

static Theorem endpoint_normal(Tables*t){
 DefinitionState*s=t->s;Symbol g=t->g,word=field(t->data,SC_CONTRACT),out=field(t->data,SC_ENDS),n=unary(t->len,word),m=unary(t->len,out),add=four_color_structure_require(s,SC_ADD),sum=require_integer_add(s);
 FolOperator op={sum,0,2};FolFold scope;fol_operators_begin(&scope,1,&op);
 Theorem nn=truth(g,list_truth(s,"list-length-natural",word,Y)),zero=less_member(s,boolean.False,n,conjunct(t->check,term(t->lt,boolean.False,n)),number_normal(s,n,nn));
 Theorem interval=use(truth(g,arithmetic(s,"natural-add-interval",n,n)),bool_implications_conjoin(nn,nn)),joined=logic_and_left(logic_and_right(interval));ThmBody u=view(view(get_thm(joined)->y,equality_axioms.Eq).x,sets.Union2);
 Theorem member=fol_rewrite_reverse(logic_or_intro(zero,set_in(boolean.False,u.y),false),set_union2_membership(boolean.False,n,u.y));member=rewrite(member,logic_eq_argument(sets.In,joined,boolean.False,true));
 Theorem length=equal_chain(conjunct(t->check,eq_value(m,term(add,n,n))),native_sum(s,n,n,nn,nn));member=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(length),boolean.False,true));
 Symbol h=both(g,eq_value(m,boolean.False));Theorem empty=rewrite(logic_weaken(h,member),logic_eq_argument(sets.In,logic_and_right(logic_assume(h)),boolean.False,true));empty=fol_rewrite(empty,set_empty(boolean.False));Theorem nz=refute_last(empty);
 Theorem valid=use(truth(g,list_truth(s,"list-nonempty-valid",out,Y)),nz),result=use(truth(g,list_truth(s,"to-list-identity",out,Y)),valid);fol_operators_end(&scope,1);return result;
}
static Theorem patch_orbit_bound(Patch*p,Symbol root,Symbol x,Theorem member){
 Tables*t=&p->t;Symbol g=get_thm(member)->x,o=term(require_finite_orbit(t->s),pair(t->d,t->fn[1]),root);
 member=rewrite(member,logic_eq_argument(sets.In,logic_weaken(g,table_orbit_view(t,p->map,1,root,p->valid)),x,true));
 return use(use(truth(g,set_subset_eliminate(x,o,t->d)),truth(g,fact(t->s,"orbit-subset",pair(t->d,t->fn[1]),root))),member);
}
/* Native nonzero intersection is precisely incidence with the semantic band. */
static Theorem patch_band(Patch*p,Symbol root,Symbol word,Theorem bound){
 Tables*t=&p->t;DefinitionState*s=t->s;Symbol g=get_thm(bound)->x,c=term(t->at,p->cycle_table,root),band=term(require_map_face_band(s),p->map,word),image=unary(require_function_image(s),unary(t->norm,word));
 Theorem e=truth(g,fact(s,"structure-intersection-disjoint",c,word));e=equal_chain(e,fol_object_congruence(patch_image(p,root,bound),term(sets.Disjoint,context.Bvar0,ctx_lift(image))));e=equal_chain(e,logic_eq_symmetry(truth(g,fact(s,"map-face-band-complement",pair(p->map,word),root))));
 e=fol_object_congruence(e,unary(boolean.Not,context.Bvar0));return equal_chain(e,eq_under(g,boolean_equation(unary(boolean.Not,unary(boolean.Not,set_in(root,band))),set_in(root,band),1,(Symbol[]){set_in(root,band)})));
}
static Theorem table_triad(DefinitionState*s,bool indexed,Symbol target){
 const char*deps[]={indexed?"indexed-structure-map-valid":"structure-map-valid",indexed?"indexed-structure-face-table-cycles":"structure-face-table-cycles",indexed?"indexed-structure-map-endpoints":"structure-map-endpoints","structure-intersection-disjoint","structure-occurrence-membership","map-face-band-complement","orbit-subset","structure-incidence-cardinality"};for(unsigned j=0;j<8;++j)(void)fact(s,deps[j],X,Y);
 (void)cardinal_truth(s,"injective-filter-cardinality",X,Y);(void)list_truth(s,"list-nonempty-valid",X,Y);(void)arithmetic(s,"natural-add-interval",X,Y);(void)four_color_add_natural(s,X,Y);
 Symbol triad=require_map_contract_triad(s),existsop=require_map_contract_triad_exists(s),sel=require_select(s),card=require_cardinality(s),nc=require_nat_cardinality(s),normal=require_to_nat(s),rowop=four_color_structure_require(s,SC_INCIDENCE_ROW),nonadj=four_color_structure_require(s,SC_NONADJ_ROW),orb=require_map_face_orbit(s),band=require_map_face_band(s),edge=require_map_edge(s),image=require_function_image(s),inj=require_injective_function(s);
 FolOperator ops[]={{triad,0,2},{existsop,0,2},{sel,2,2},{card,0,1},{nc,0,1},{normal,0,1},{rowop,0,2},{nonadj,0,2},{orb,0,2},{band,0,2},{edge,0,1},{image,0,1},{inj,0,1},{require_map_darts(s),0,1},{require_map_face(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{require_finite(s),0,1},{require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},{sets.Disjoint,0,2},{require_map_face_adjacent(s),0,2},{require_natural_successor(s),0,1}};FolFold folds[26];fol_operators_begin(folds,26,ops);
 FolFold row_scope;Patch p=patch_setup(s,indexed,target,&row_scope);Tables*t=&p.t;Symbol g=t->g,contract=field(t->data,SC_CONTRACT),ends=field(t->data,SC_ENDS),w=field(t->data,SC_TRIAD),root=p0(w),e=p1(w),cycle=term(t->at,p.cycle_table,root),l=unary(t->norm,cycle),n=unary(t->len,cycle),four=require_four_colors(s),condition=eq_value(unary(t->len,contract),four),h=both(g,condition);
 Symbol small[5];Theorem convert[5],numbers[5];native_small(s,h,4,small,convert,numbers);Theorem fourvalue=equal_chain(convert[4],eq_under(h,proof_symm(opened(four,X,Y))));
 Theorem size=equal_chain(logic_and_right(logic_assume(h)),logic_eq_symmetry(fourvalue));Theorem alternatives=t->check;for(unsigned j=0;j<4;++j)alternatives=logic_and_right(alternatives);ThmBody choices=view(get_thm(alternatives)->y,boolean.Or);
 Symbol bad=both(h,choices.x),good=both(h,choices.y);Theorem positive=logic_or_cases(logic_weaken(h,alternatives),logic_contradiction(logic_weaken(bad,size),logic_and_right(logic_assume(bad)),choices.y),logic_and_right(logic_assume(good)));
 Theorem rm=less_member(s,root,t->d,logic_and_left(positive),logic_weaken(h,t->number)),em=less_member(s,e,t->d,logic_and_left(logic_and_right(positive)),logic_weaken(h,t->number));
 Theorem tail=logic_and_right(logic_and_right(positive)),kernel=patch_kernel(&p,root,rm,logic_and_left(tail));tail=logic_and_right(tail);Theorem endpoint=logic_and_left(tail),order=logic_and_left(logic_and_right(tail)),narows=logic_and_right(logic_and_right(tail));
 endpoint=rewrite(endpoint,truth(h,fact(s,"structure-occurrence-membership",ends,e)));
 Theorem enumeration=use(fol_all_eliminate(logic_weaken(h,p.cycles),root),rm),injection=logic_and_left(enumeration),im=patch_image(&p,root,rm),nn=truth(h,list_truth(s,"list-length-natural",cycle,Y));
 Theorem td=opened(triad,pair(p.map,ends),root);ThmBody tf=view(get_thm(td)->f,boolean.And),selected=view(view(tf.x,sets.In).y,nc);Symbol incident=selected.x;ThmBody selection=view(incident,sel);Symbol predicate=selection.y;
 Theorem filtering=use(truth(h,cardinal_truth(s,"injective-filter-cardinality",l,predicate)),injection);ThmBody filtereq=view(get_thm(filtering)->y,equality_axioms.Eq),leftsel=view(view(filtereq.x,card).x,sel);Symbol pulled=leftsel.y,oldbody=term(rowop,context.Bvar0,ctx_lift(t->data));
 Theorem domain=list_domain_equation(s,cycle,h);filtering=equal_chain(logic_eq_symmetry(fol_object_congruence(domain,unary(card,term(sel,context.Bvar0,ctx_comp(pulled,ctx_keep(context.Tail)))))),filtering);
 filtering=equal_chain(filtering,fol_object_congruence(im,unary(card,term(sel,context.Bvar0,ctx_comp(predicate,ctx_keep(context.Tail))))));
 Theorem congr=truth(h,set_select_congruence(n,oldbody,pulled));Symbol q=view(get_thm(congr)->y,boolean.Impl).x,i=fol_witness(q,false),j=both(h,set_in(i,n));Theorem index=logic_and_right(logic_assume(j)),iv=list_at_image(s,cycle,i,index);FolFold rawimage;fol_unfold_begin(&rawimage,image);iv=rewrite(iv,logic_eq_argument(sets.In,logic_weaken(j,im),term(t->at,cycle,i),true));fol_fold_end(&rawimage);
 Symbol v=term(t->at,cycle,i),ev=term(t->at,t->tables[0],v);Theorem vm=patch_orbit_bound(&p,root,v,iv),evm=table_bound(t,0,v,vm),eq=patch_band(&p,ev,ends,evm);
 eq=equal_chain(eq_under(j,opened(rowop,i,t->data)),eq);Theorem edgeeq=table_map_selector(t,p.map,edge,p0(p1(context.Bvar0)),t->fn[0],p.valid),value=equal_chain(table_value(t,0,v,vm),fol_object_congruence(logic_eq_symmetry(logic_weaken(j,edgeeq)),term(t->graph,context.Bvar0,ctx_lift(v))));
 Theorem atvalue=four_color_bounded_value(s,cycle,i,natural_member(s,n,i,logic_weaken(j,nn),index),index);value=equal_chain(value,fol_object_congruence(atvalue,term(t->graph,ctx_lift(unary(edge,p.map)),context.Bvar0)));eq=equal_chain(eq,fol_object_congruence(value,set_in(context.Bvar0,ctx_lift(term(band,p.map,ends)))));
 FolFold raw;fol_unfold_begin(&raw,require_graph_apply(s));Theorem all=fol_all_intro(q,logic_curry(eq));fol_fold_end(&raw);Theorem same=use(congr,all);
 Theorem counted=use(truth(h,fact(s,"structure-incidence-cardinality",n,t->data)),nn);counted=equal_chain(counted,fol_object_congruence(same,unary(card,context.Bvar0)));counted=equal_chain(counted,filtering);
 Symbol count=term(four_color_structure_require(s,SC_INCIDENCE_COUNT),n,t->data);order=fol_rewrite(order,opened(t->lt,view(get_thm(order)->y,t->lt).x,count));
 Theorem normalized=fol_object_congruence(counted,unary(normal,context.Bvar0));normalized=equal_chain(normalized,eq_under(h,proof_symm(opened(nc,incident,incident))));order=rewrite(order,logic_eq_congruence(sets.In,convert[2],normalized));
 /* The supplied endpoint is not adjacent to the chosen face. A hypothetical
  * adjacency dart has an index in the checked face cycle. */
 Theorem rows=all_rows(s,four_color_structure_require(s,SC_NONADJ_ALL),nonadj,n,t->data,narows,nn);Symbol aq=view(tf.y,boolean.Not).x,k=both(h,aq);Theorem adj=use(fol_all_eliminate(logic_and_right(logic_assume(k)),e),logic_weaken(k,endpoint));Theorem ad=opened(require_map_face_adjacent(s),p.map,pair(root,e));adj=fol_rewrite(adj,ad);Symbol z=fol_witness(get_thm(adj)->y,true);Theorem parts=fol_exists_eliminate(adj),zface=logic_and_left(parts),ze=logic_and_right(parts);Symbol zi;
 Theorem zin=rewrite(zface,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(k,im)),z,true)),found=list_image_index(s,cycle,z,zin,&zi);Theorem row=use(fol_all_eliminate(logic_weaken(k,rows),zi),logic_and_left(found));row=fol_rewrite(row,opened(nonadj,zi,t->data));Symbol zv=term(t->at,cycle,zi),zedge=term(t->at,t->tables[0],zv),ec=term(t->at,p.cycle_table,e);
 Theorem absent=rewrite(row,fol_object_congruence(truth(k,fact(s,"structure-occurrence-membership",ec,zedge)),unary(boolean.Not,context.Bvar0)));absent=rewrite(absent,fol_object_congruence(logic_eq_argument(sets.In,patch_image(&p,e,logic_weaken(k,em)),zedge,true),unary(boolean.Not,context.Bvar0)));
 Theorem zm=patch_orbit_bound(&p,root,z,zface),zvm=rewrite(zm,logic_eq_argument(sets.In,logic_and_right(found),t->d,false));value=equal_chain(table_value(t,0,zv,zvm),fol_object_congruence(logic_eq_symmetry(logic_weaken(k,edgeeq)),term(t->graph,context.Bvar0,ctx_lift(zv))));value=equal_chain(value,fol_object_congruence(logic_eq_symmetry(logic_and_right(found)),term(t->graph,ctx_lift(unary(edge,p.map)),context.Bvar0)));
 absent=rewrite(absent,fol_object_congruence(value,unary(boolean.Not,set_in(context.Bvar0,ctx_lift(term(orb,p.map,e))))));Theorem notall=refute_last(logic_contradiction(ze,absent,boolean.False));Theorem tri=fol_rewrite_reverse(bool_implications_conjoin(order,notall),td);
 Theorem endseq=use(truth(g,fact(s,indexed?"indexed-structure-map-endpoints":"structure-map-endpoints",X,Y)),logic_assume(g));endseq=equal_chain(endseq,endpoint_normal(t));
 tri=rewrite(tri,fol_object_congruence(logic_eq_symmetry(logic_weaken(h,endseq)),term(triad,pair(ctx_lift(p.map),context.Bvar0),ctx_lift(root))));Theorem ed=opened(existsop,pair(p.map,p.ring),contract),result=fol_rewrite_reverse(fol_exists_intro(get_thm(ed)->f,root,bool_implications_conjoin(kernel,tri)),ed);
 fol_fold_end(&row_scope);fol_operators_end(folds,26);return logic_curry(result);
}

static Theorem table_contract(DefinitionState*s,bool indexed,Symbol target){
 const char*deps[]={indexed?"indexed-structure-map-valid":"structure-map-valid",indexed?"indexed-structure-map-simple-ring":"structure-map-simple-ring",indexed?"indexed-structure-map-endpoints":"structure-map-endpoints",indexed?"indexed-structure-endpoint-sparse":"structure-endpoint-sparse",indexed?"indexed-structure-map-triad":"structure-map-triad","structure-occurrence-membership"};for(unsigned j=0;j<6;++j)(void)fact(s,deps[j],X,Y);
 (void)list_truth(s,"list-nonempty-valid",X,Y);(void)arithmetic(s,"natural-add-interval",X,Y);(void)four_color_add_natural(s,X,Y);
 Symbol validop=require_map_valid_contract(s),off=require_map_contract_off_ring(s),sparse=require_map_contract_sparse(s),sizeop=require_contract_size(s),image=require_function_image(s),dart=require_map_darts(s);
 FolOperator ops[]={{validop,0,2},{off,0,2},{sparse,0,2},{sizeop,0,1},{image,0,1},{dart,0,1},{require_map_sparse(s),0,2},{require_map_simple_ring(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{four_color_structure_require(s,SC_CONTRACT_ROW),0,2},{four_color_structure_require(s,SC_END_ROW),0,2},{require_natural_successor(s),0,1},{sets.Disjoint,0,2},{require_successor(s),0,1}};FolFold folds[18];fol_operators_begin(folds,18,ops);
 FolFold row_scope;Tables t=table_setup(s,indexed,target,&row_scope);Symbol g=t.g,map=unary(four_color_structure_require(s,SC_MAP),t.data),ring=field(t.data,SC_RING),word=field(t.data,SC_CONTRACT),out=field(t.data,SC_ENDS),n=unary(t.len,word),m=unary(t.len,out),ri=unary(image,unary(t.norm,ring)),ei=unary(image,unary(t.norm,out)),ci=unary(image,unary(t.norm,word));
 Theorem valid=use(truth(g,fact(s,deps[0],X,Y)),logic_assume(g)),carrier=table_map_selector(&t,map,dart,p0(context.Bvar0),t.d,valid),simple=use(truth(g,fact(s,deps[1],X,Y)),logic_assume(g));simple=fol_rewrite(simple,opened(require_map_simple_ring(s),map,ring));Theorem typedring=logic_and_left(simple);
 Theorem nn=truth(g,list_truth(s,"list-length-natural",word,Y)),mn=truth(g,list_truth(s,"list-length-natural",out,Y));Symbol rowop=four_color_structure_require(s,SC_CONTRACT_ROW),allop=four_color_structure_require(s,SC_CONTRACT_ALL);Theorem rows=all_rows(s,allop,rowop,n,t.data,conjunct(t.check,term(allop,n,t.data)),nn);
 Symbol z=set_subset_witness(ci,unary(dart,map)),h=both(g,set_in(z,ci)),i;Theorem found=list_image_index(s,word,z,logic_and_right(logic_assume(h)),&i),row=use(fol_all_eliminate(logic_weaken(h,rows),i),logic_and_left(found));row=fol_rewrite(row,opened(rowop,i,t.data));Symbol v=term(t.at,word,i);Theorem member=less_member(s,v,t.d,logic_and_left(row),logic_weaken(h,t.number));member=rewrite(member,logic_eq_congruence(sets.In,logic_eq_symmetry(logic_and_right(found)),logic_eq_symmetry(logic_weaken(h,carrier))));Theorem typed=set_subset_intro(ci,unary(dart,map),logic_curry(member));
 rowop=four_color_structure_require(s,SC_END_ROW);allop=four_color_structure_require(s,SC_END_ALL);rows=all_rows(s,allop,rowop,m,t.data,conjunct(t.check,term(allop,m,t.data)),mn);
 Theorem dd=set_disjoint_definition(ei,ri);Symbol q=get_thm(dd)->f;z=fol_witness(q,false);h=both(g,set_in(z,ei));found=list_image_index(s,out,z,logic_and_right(logic_assume(h)),&i);row=use(fol_all_eliminate(logic_weaken(h,rows),i),logic_and_left(found));row=fol_rewrite(row,opened(rowop,i,t.data));v=term(t.at,out,i);Theorem absent=logic_and_left(logic_and_right(row));
 absent=rewrite(absent,fol_object_congruence(truth(h,fact(s,"structure-occurrence-membership",ring,v)),unary(boolean.Not,context.Bvar0)));absent=rewrite(absent,fol_object_congruence(logic_eq_symmetry(logic_and_right(found)),unary(boolean.Not,set_in(context.Bvar0,ctx_lift(ri)))));Theorem disjoint=fol_rewrite(fol_rewrite_reverse(fol_all_intro(q,logic_curry(absent)),dd),set_disjoint_symmetric(ei,ri));
 Theorem ends=use(truth(g,fact(s,deps[2],X,Y)),logic_assume(g)),enormal=endpoint_normal(&t);ends=equal_chain(ends,enormal);
 /* Off-ring uses the image of the actual endpoint list (already a list). */
 Theorem actualimage=fol_object_congruence(ends,unary(image,context.Bvar0)),storedimage=fol_object_congruence(enormal,unary(image,context.Bvar0));actualimage=equal_chain(actualimage,logic_eq_symmetry(storedimage));
 disjoint=rewrite(disjoint,fol_object_congruence(logic_eq_symmetry(actualimage),term(sets.Disjoint,ctx_lift(ri),context.Bvar0)));disjoint=fol_rewrite_reverse(disjoint,opened(off,pair(map,ring),word));
 Theorem sparsefact=use(truth(g,fact(s,deps[3],X,Y)),logic_assume(g));sparsefact=rewrite(sparsefact,fol_object_congruence(logic_eq_symmetry(ends),term(require_map_sparse(s),ctx_lift(map),context.Bvar0)));sparsefact=fol_rewrite_reverse(sparsefact,opened(sparse,map,word));
 Symbol values[6];Theorem convert[6],numbers[6];native_small(s,g,5,values,convert,numbers);Symbol raw5=view(get_thm(convert[5])->y,equality_axioms.Eq).x;Theorem raw5n=rewrite(numbers[5],fol_object_congruence(logic_eq_symmetry(convert[5]),unary(require_natural(s),context.Bvar0)));Theorem upper=less_member(s,n,raw5,conjunct(t.check,term(t.lt,n,raw5)),number_normal(s,raw5,raw5n));
 Theorem four=eq_under(g,opened(require_four_colors(s),X,Y)),five=equal_chain(convert[5],fol_object_congruence(logic_eq_symmetry(four),unary(require_successor(s),context.Bvar0)));upper=rewrite(upper,logic_eq_argument(sets.In,five,n,true));
 Theorem positive=less_member(s,boolean.False,n,conjunct(t.check,term(t.lt,boolean.False,n)),number_normal(s,n,nn));h=both(g,eq_value(n,boolean.False));Theorem impossible=rewrite(logic_weaken(h,positive),logic_eq_argument(sets.In,logic_and_right(logic_assume(h)),boolean.False,true));impossible=fol_rewrite(impossible,set_empty(boolean.False));Theorem size=fol_rewrite_reverse(bool_implications_conjoin(refute_last(impossible),upper),opened(sizeop,word,word));
 Theorem triad=use(truth(g,fact(s,deps[4],X,Y)),logic_assume(g));Theorem result=bool_implications_conjoin(bool_implications_conjoin(typedring,typed),bool_implications_conjoin(disjoint,bool_implications_conjoin(sparsefact,bool_implications_conjoin(size,triad))));
 FolFold raw;fol_unfold_begin(&raw,image);result=fol_rewrite_reverse(result,opened(validop,pair(map,ring),word));fol_fold_end(&raw);fol_fold_end(&row_scope);fol_operators_end(folds,18);return result;
}

/* Assembly consumes semantic facts, not the native structural rows. */
static Theorem table_patch_geometry(DefinitionState*s,bool indexed,Symbol target){
 const char*dense[]={"structure-map-planar","structure-map-bridgeless","structure-map-plain-connected","structure-map-simple-ring","structure-map-arities"};
 const char*sparse[]={"indexed-structure-map-planar","indexed-structure-map-bridgeless","indexed-structure-map-plain-connected","indexed-structure-map-simple-ring","indexed-structure-map-arities"};
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x;Theorem parts[5];
 for(unsigned i=0;i<5;++i)parts[i]=use(truth(g,fact(s,indexed?sparse[i]:dense[i],X,Y)),logic_assume(g));
 Theorem result=bool_implications_conjoin(logic_and_right(parts[0]),bool_implications_conjoin(parts[1],bool_implications_conjoin(logic_and_left(parts[2]),bool_implications_conjoin(logic_and_right(parts[2]),bool_implications_conjoin(parts[3],logic_and_left(parts[4]))))));
 Symbol data=indexed?p0(p0(X)):X,map=unary(four_color_structure_require(s,SC_MAP),data),ring=field(data,SC_RING);
 return fol_rewrite_reverse(result,opened(require_map_patch_geometry(s),map,ring));
}
/* Compact names are an actual injection, obtained from count-one fibers.
 * The quantified row law is shared; no concrete list is scanned again. */
static Theorem encoding_names(DefinitionState*s,Symbol target){
 (void)fact(s,"structure-occurrence-cardinality",X,Y);(void)cardinal_one_members(s,X,Y,X);(void)arithmetic_successor_zero(s);
 Symbol check=four_color_encoding_require(s,AD_CHECK),row=four_color_encoding_require(s,AD_VERTEX_ROW),all=four_color_encoding_require(s,AD_VERTEX_ALL),norm=require_to_list(s),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),graph=require_graph_apply(s),card=require_cardinality(s),count=four_color_structure_require(s,SC_COUNT);
 FolOperator ops[]={{row,0,2},{norm,0,1},{len,0,1},{at,0,2},{graph,0,2},{card,0,1},{require_natural(s),0,1},{require_select(s),2,2},{require_injective_function(s),0,1}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,c=p0(p1(X)),f=unary(norm,c),n=unary(len,c);
 Theorem checked=fol_rewrite(logic_assume(g),opened(check,X,X));
 ThmBody wrapper=*get_thm(theory_node(get_thm(checked)->y).definition);
 if(wrapper.f!=boolean.And)checked=fol_rewrite(checked,proof_expand(wrapper.f,wrapper.x,wrapper.y));
 Theorem number=truth(g,list_truth(s,"list-length-natural",c,Y));
 Theorem rows=all_rows(s,all,row,n,X,conjunct(checked,term(all,n,X)),number);
 Theorem fn=list_function(s,f,truth(g,list_truth(s,"to-list-valid",c,Y)));
 Symbol q=fun_value_injectivity(f),w=fol_witness(q,false),a=p0(w),b=p1(w),h=both(both(g,both(set_in(a,fun_domain(f)),set_in(b,fun_domain(f)))),eq_value(fun_apply(f,a),fun_apply(f,b)));
 Theorem indices[2],values[2];Symbol points[]={a,b};
 for(unsigned i=0;i<2;++i){indices[i]=rewrite(logic_extract(h,set_in(points[i],fun_domain(f))),logic_eq_argument(sets.In,list_domain_equation(s,c,h),points[i],true));Theorem ni=natural_member(s,n,points[i],logic_weaken(h,number),indices[i]);values[i]=four_color_bounded_value(s,c,points[i],ni,indices[i]);}
 Theorem eq=logic_and_right(logic_assume(h));FolFold raw;fol_unfold_begin(&raw,graph);eq=match(eq,eq_value(term(graph,f,a),term(graph,f,b)));fol_fold_end(&raw);eq=equal_chain(equal_chain(values[0],eq),logic_eq_symmetry(values[1]));
 Symbol ca=term(at,c,a),body=eq_value(term(at,ctx_lift(c),context.Bvar0),ctx_lift(ca)),fiber=set_select(n,body),cnt=term(count,n,pair(c,ca));
 Theorem r=use(fol_all_eliminate(logic_weaken(h,rows),a),indices[0]);
 r=fol_rewrite_reverse(r,kernel_chain(row_round(s,row,a,X),ite_round_definition(term(row,a,X))));
 r=fol_rewrite(r,opened(row,a,X));Theorem one=equal_chain(logic_and_left(r),native_one(s,h));
 Theorem counted=use(truth(h,fact(s,"structure-occurrence-cardinality",n,pair(c,ca))),logic_weaken(h,number));FolFold cr;fol_unfold_begin(&cr,four_color_structure_require(s,SC_COUNT_ROW));counted=match(counted,eq_value(cnt,unary(card,fiber)));fol_fold_end(&cr);
 one=equal_chain(logic_eq_symmetry(counted),one);
 Theorem am=selected_index(s,c,ca,a,indices[0],truth(h,eq_reflexive(ca))),bm=selected_index(s,c,ca,b,indices[1],logic_eq_symmetry(eq));
 eq=use(truth(h,cardinal_one_members(s,fiber,a,b)),bool_implications_conjoin(one,bool_implications_conjoin(am,bm)));
 Theorem injective=use(truth(g,fun_injective_from_values(f)),bool_implications_conjoin(fn,fol_all_intro(q,logic_curry(logic_curry(eq)))));
 Theorem result=bool_implications_conjoin(injective,list_domain_equation(s,c,g));fol_operators_end(folds,9);return result;
}
typedef struct {DefinitionState*s;Symbol names,layout,code,ring,groups,actual,n,row,left,right,first,second;Theorem rows,first_length,group_length,ring_length;} EncodingRing;
static Theorem encoding_ring_value(Symbol i,Symbol g,void*data){
 EncodingRing*r=data;DefinitionState*s=r->s;Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),graph=require_graph_apply(s),norm=require_to_list(s);
 Theorem bound=rewrite(logic_extract(g,set_in(i,unary(len,r->left))),logic_eq_argument(sets.In,logic_weaken(g,r->first_length),i,true));
 Theorem gi=rewrite(bound,logic_eq_argument(sets.In,logic_weaken(g,r->group_length),i,true)),ri=rewrite(gi,logic_eq_argument(sets.In,logic_weaken(g,r->ring_length),i,true));
 Theorem row=use(fol_all_eliminate(logic_weaken(g,r->rows),i),gi);row=fol_rewrite_reverse(row,kernel_chain(row_round(s,r->row,i,X),ite_round_definition(term(r->row,i,X))));row=fol_rewrite(row,opened(r->row,i,X));
 Symbol value=p0(term(at,r->groups,i));Theorem ringeq=conjunct(row,eq_value(value,term(at,r->ring,i)));
 Theorem label=conjunct(row,eq_value(term(at,r->names,value),pair(boolean.True,p0(term(at,r->actual,i)))));
 label=equal_chain(logic_eq_symmetry(fol_object_congruence(ringeq,term(at,ctx_lift(r->names),context.Bvar0))),label);
 Theorem num=truth(g,list_truth(s,"list-length-natural",r->actual,Y)),normalized=eq_under(g,list_equation(s,"list-length-normalized",r->actual,Y));
 Theorem original=rewrite(bound,logic_eq_argument(sets.In,normalized,i,true)),ni=natural_member(s,unary(len,r->actual),i,num,original),av=four_color_bounded_value(s,r->actual,i,ni,original);
 Theorem left=use(truth(g,fun_graph_value(s,r->n,r->first,i)),bound);left=equal_chain(left,eq_under(g,fol_value(i,r->first)));
 left=equal_chain(left,fol_object_congruence(logic_eq_symmetry(av),pair(boolean.True,p0(context.Bvar0))));
 Theorem right=use(truth(g,fun_graph_value(s,unary(len,r->ring),r->second,i)),ri);right=equal_chain(right,eq_under(g,fol_value(i,r->second)));
 (void)graph;(void)norm;return equal_chain(equal_chain(left,logic_eq_symmetry(label)),logic_eq_symmetry(right));
}
static Theorem encoding_ring_labels(DefinitionState*s,Symbol target){
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);(void)list_truth(s,"natural-and-fold-round",X,Y);
 (void)list_truth(s,"list-graph-shape",X,Y);(void)fun_graph_value(s,X,Y,X);
 Symbol check=four_color_encoding_require(s,AD_CHECK),row=four_color_encoding_require(s,AD_GROUP_ROW),all=four_color_encoding_require(s,AD_GROUP_ALL),len=require_list_length(s),graph=require_function_graph(s),norm=require_to_list(s),ringop=require_diagram_code_ring(s);
 FolOperator ops[]={{row,0,2},{len,0,1},{norm,0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{graph,2,2}};FolFold folds[7];fol_operators_begin(folds,7,ops);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,ds=p0(X);EncodingRing r={.s=s,.names=p0(p1(X)),.layout=p0(p1(p1(X))),.code=p0(p1(p1(p1(X)))),.ring=field(ds,SC_RING_LABELS),.row=row};r.groups=p0(p1(r.layout));r.actual=p0(p1(r.code));r.n=unary(len,unary(norm,r.actual));
 Theorem checked=fol_rewrite(logic_assume(g),opened(check,X,X));ThmBody wrapper=*get_thm(theory_node(get_thm(checked)->y).definition);checked=fol_rewrite(checked,proof_expand(wrapper.f,wrapper.x,wrapper.y));
 Theorem ng=truth(g,list_truth(s,"list-length-natural",r.groups,Y));r.rows=all_rows(s,all,row,unary(len,r.groups),X,conjunct(checked,term(all,unary(len,r.groups),X)),ng);
 Theorem decoded=opened(ringop,r.code,r.code);ThmBody left=view(get_thm(decoded)->f,graph);r.left=get_thm(decoded)->f;r.first=left.y;
 ThmBody goal=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,equality_axioms.Eq),right=view(goal.y,graph);r.right=goal.y;r.second=right.y;
 Theorem na=truth(g,list_truth(s,"list-length-natural",unary(norm,r.actual),Y)),nr=truth(g,list_truth(s,"list-length-natural",r.ring,Y));
 Theorem ls=use(truth(g,list_truth(s,"list-graph-shape",r.n,r.first)),na),rs=use(truth(g,list_truth(s,"list-graph-shape",unary(len,r.ring),r.second)),nr);r.first_length=logic_and_right(ls);
 r.group_length=equal_chain(eq_under(g,list_equation(s,"list-length-normalized",r.actual,Y)),logic_eq_symmetry(conjunct(checked,eq_value(unary(len,r.groups),unary(len,r.actual)))));
 r.ring_length=conjunct(checked,eq_value(unary(len,r.groups),unary(len,r.ring)));
 Theorem lengths=equal_chain(equal_chain(equal_chain(r.first_length,r.group_length),r.ring_length),logic_eq_symmetry(logic_and_right(rs)));
 Theorem result=list_extensionality(s,r.left,r.right,logic_and_left(ls),logic_and_left(rs),lengths,encoding_ring_value,&r);result=equal_chain(eq_under(g,decoded),result);fol_operators_end(folds,7);return result;
}
typedef struct {Tables*t;Symbol word,out,body,built,n,row;Theorem rows,length,normal;} LabelList;
static Theorem ring_label_value(Symbol i,Symbol g,void*data){
 LabelList*r=data;Tables*t=r->t;DefinitionState*s=t->s;
 Theorem member=rewrite(logic_extract(g,set_in(i,unary(t->len,r->built))),logic_eq_argument(sets.In,logic_weaken(g,r->length),i,true));
 Theorem row=use(fol_all_eliminate(logic_weaken(g,r->rows),i),member);row=fol_rewrite(row,opened(r->row,i,t->data));
 Symbol v=term(t->at,r->word,i),value=term(t->at,field(t->data,SC_LABEL),v);
 Theorem label=conjunct(row,eq_value(term(t->at,r->out,i),value));
 Theorem n=truth(g,list_truth(s,"list-length-natural",r->word,Y)),ni=natural_member(s,r->n,i,n,member);
 Theorem outlen=logic_weaken(g,conjunct(t->check,eq_value(unary(t->len,r->out),r->n))),bound=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(outlen),i,true));
 Theorem out=four_color_bounded_value(s,r->out,i,ni,bound);out=equal_chain(out,fol_object_congruence(logic_weaken(g,r->normal),term(t->graph,context.Bvar0,ctx_lift(i))));
 Theorem built=use(truth(g,fun_graph_value(s,r->n,r->body,i)),member);built=equal_chain(built,eq_under(g,fol_value(i,r->body)));
 return equal_chain(equal_chain(built,logic_eq_symmetry(label)),out);
}
static Theorem table_ring_labels(DefinitionState*s,bool indexed,Symbol target){
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);(void)list_truth(s,"natural-and-fold-round",X,Y);
 (void)list_truth(s,"list-graph-shape",X,Y);(void)fun_graph_value(s,X,Y,X);
 (void)list_truth(s,"list-nonempty-valid",X,Y);(void)arithmetic_successor_zero(s);(void)arithmetic_successor_one(s);
 Symbol row=four_color_structure_require(s,SC_RING_ROW),all=four_color_structure_require(s,SC_RING_ALL),graph=require_function_graph(s);
 FolOperator ops[]={{row,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{graph,2,2}};FolFold folds[7];fol_operators_begin(folds,7,ops);
 FolFold rs;Tables t=table_setup(s,indexed,target,&rs);Symbol word=field(t.data,SC_RING),out=field(t.data,SC_RING_LABELS),n=unary(t.len,word),labels=field(t.data,SC_LABEL),body=term(t.at,ctx_lift(labels),term(t.at,ctx_lift(word),context.Bvar0)),built=term(graph,n,body),g=t.g;
 Theorem number=truth(g,list_truth(s,"list-length-natural",word,Y)),shape=use(truth(g,list_truth(s,"list-graph-shape",n,body)),number);
 Symbol small[3];Theorem convert[3],numbers[3];native_small(s,g,2,small,convert,numbers);Symbol two=view(get_thm(convert[2])->y,equality_axioms.Eq).x;
 Theorem lower=less_member(s,two,n,conjunct(t.check,term(t.lt,two,n)),number_normal(s,n,number));Theorem nonzero=set_member_nonempty(n,two,lower);
 Theorem same=conjunct(t.check,eq_value(unary(t.len,out),n));nonzero=rewrite(nonzero,fol_object_congruence(logic_eq_symmetry(same),unary(boolean.Not,eq_value(context.Bvar0,boolean.False))));
 Theorem valid=use(truth(g,list_truth(s,"list-nonempty-valid",out,Y)),nonzero),normal=use(truth(g,list_truth(s,"to-list-identity",out,Y)),valid);
 Theorem rows=all_rows(s,all,row,n,t.data,conjunct(t.check,term(all,n,t.data)),number);
 LabelList request={&t,word,out,body,built,n,row,rows,logic_and_right(shape),normal};
 Theorem lengths=equal_chain(request.length,logic_eq_symmetry(same));Theorem result=list_extensionality(s,built,out,logic_and_left(shape),valid,lengths,ring_label_value,&request);
 fol_fold_end(&rs);fol_operators_end(folds,7);return result;
}
static Theorem image_witness(Symbol a,Symbol body,Symbol z,Theorem member,Symbol*i){
 Theorem ex=fol_rewrite(member,set_image_membership(z,a,body));*i=fol_witness(get_thm(ex)->y,true);return fol_exists_eliminate(ex);
}
static Theorem image_insert(Symbol a,Symbol body,Symbol z,Symbol i,Theorem member,Theorem value){
 Theorem meaning=set_image_membership(z,a,body);Symbol q=get_thm(meaning)->f;
 return fol_rewrite_reverse(fol_exists_intro(q,i,bool_implications_conjoin(member,value)),meaning);
}
/* Encoding rows describe actual vertex names. Only index witnesses are
 * selected here; their bounds and equations are kernel-proved. */
typedef struct {
 DefinitionState*s;Symbol g,names,layout,code,len,at,norm,n,word[2],actual[2],size[2],row[3];
 Theorem checked,number,rows[3],length[2];
} EncodingVertices;
static Theorem encoding_row(EncodingVertices*v,unsigned k,Symbol i,Theorem bound){
 Symbol g=get_thm(bound)->x;Theorem r=use(fol_all_eliminate(logic_weaken(g,v->rows[k]),i),bound);
 r=fol_rewrite_reverse(r,kernel_chain(row_round(v->s,v->row[k],i,X),ite_round_definition(term(v->row[k],i,X))));
 return fol_rewrite(r,opened(v->row[k],i,X));
}
static Theorem group_index(EncodingVertices*v,Symbol x,Theorem has,Symbol*i){
 DefinitionState*s=v->s;Symbol g=get_thm(has)->x,n=v->size[1],word=v->word[1],test=four_color_encoding_require(s,AD_GROUP_MEMBER_ROW),count=four_color_encoding_require(s,AD_GROUP_MEMBER_COUNT),card=require_cardinality(s);
 Symbol body=term(test,context.Bvar0,ctx_lift(pair(x,word))),fiber=set_select(n,body);
 Theorem number=truth(g,list_truth(s,"list-length-natural",word,Y));
 Theorem counted=use(truth(g,fact(s,"encoding-group-cardinality",n,pair(x,word))),number);
 has=rewrite(has,fol_object_congruence(counted,unary(boolean.Not,eq_value(context.Bvar0,boolean.False))));
 Symbol h=both(g,eq_value(fiber,boolean.False));Theorem zero=fol_object_congruence(logic_and_right(logic_assume(h)),unary(card,context.Bvar0));
 zero=equal_chain(zero,truth(h,cardinal_truth(s,"cardinality-empty",X,Y)));
 Theorem nonempty=refute_last(logic_contradiction(zero,logic_weaken(h,has),boolean.False));
 Theorem member=use(truth(g,set_nonempty_member(fiber)),nonempty);*i=set_nonempty_witness(fiber);
 member=fol_rewrite(member,set_select_membership(*i,n,body));
 member=fol_rewrite(member,proof_congruence(boolean.And,proof_refl(set_in(*i,n)),fol_evaluate(*i,body)));
 Theorem same=logic_and_right(member);same=fol_rewrite_reverse(same,kernel_chain(row_round(s,test,*i,pair(x,word)),ite_round_definition(term(test,*i,pair(x,word)))));same=fol_rewrite(same,opened(test,*i,pair(x,word)));
 (void)count;return bool_implications_conjoin(logic_and_left(member),same);
}
/* A vertex with no inside occurrence must have a group occurrence: the
 * checked sum is one. No positivity arithmetic or enumeration is needed. */
static Theorem encoding_missing_inside(EncodingVertices*v,Symbol x,Theorem xm,Theorem missing){
 DefinitionState*s=v->s;Symbol g=get_thm(missing)->x,count=four_color_structure_require(s,SC_COUNT),gc=four_color_encoding_require(s,AD_GROUP_MEMBER_COUNT),add=four_color_structure_require(s,SC_ADD);
 Symbol a=term(count,v->size[0],pair(v->word[0],x)),b=term(gc,v->size[1],pair(x,v->word[1]));
 Theorem r=encoding_row(v,0,x,xm),one=equal_chain(conjunct(r,eq_value(term(add,a,b),unary(require_natural_successor(s),boolean.False))),native_one(s,g));
 Theorem occurs=truth(g,fact(s,"structure-occurrence-membership",v->word[0],x));
 FolFold raw;fol_unfold_begin(&raw,require_function_image(s));missing=rewrite(missing,fol_object_congruence(logic_eq_symmetry(occurs),unary(boolean.Not,context.Bvar0)));fol_fold_end(&raw);
 missing=fol_rewrite_reverse(missing,proof_equation(proof_instantiate(boolean.involution,eq_value(a,boolean.False),Y)));
 Symbol h=both(g,eq_value(b,boolean.False));Theorem zeros=object_two(add,logic_weaken(h,missing),logic_and_right(logic_assume(h)));
 Theorem nz=truth(h,set_fact(s,"nat-zero",X,Y)),value=native_sum(s,boolean.False,boolean.False,nz,nz);
 value=equal_chain(value,truth(h,arithmetic(s,"int-add-zero-left",boolean.False,Y)));
 value=equal_chain(value,use(truth(h,arithmetic(s,"to-int-identity",boolean.False,Y)),use(truth(h,arithmetic(s,"int-natural",boolean.False,Y)),nz)));
 Theorem impossible=equal_chain(equal_chain(logic_eq_symmetry(logic_weaken(h,one)),zeros),value);
 return refute_last(use(use(truth(h,eq_implies(boolean.True,boolean.False)),impossible),truth(h,proof_refl(boolean.True))));
}
/* Turn a valid layout index into its named decoded vertex. The two cases
 * share this interface, so coverage below does not unfold the decoder. */
static Theorem encoding_vertex_value(EncodingVertices*v,unsigned kind,Symbol i,Theorem index,Symbol*point){
 DefinitionState*s=v->s;Symbol g=get_thm(index)->x,word=v->word[kind],actual=v->actual[kind],av=term(v->at,actual,i),tag=kind?boolean.True:boolean.False;
 *point=kind?p0(term(v->at,word,i)):term(v->at,word,i);
 Theorem row=encoding_row(v,kind+1,i,index),bound=less_member(s,*point,v->n,logic_and_left(row),number_normal(s,v->n,logic_weaken(g,v->number)));
 Symbol value=pair(tag,kind?p0(av):av),named=term(v->at,v->names,*point);
 return bool_implications_conjoin(bound,conjunct(row,eq_value(named,value)));
}
static Theorem encoding_vertices(DefinitionState*s,Symbol target){
 const char*arith[]={"int-add-zero-left","int-natural","to-int-identity","to-nat-identity"};for(unsigned j=0;j<4;++j)(void)arithmetic(s,arith[j],X,Y);
 const char*deps[]={"encoding-group-cardinality","structure-occurrence-membership"};for(unsigned j=0;j<2;++j)(void)fact(s,deps[j],X,Y);
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);(void)list_truth(s,"natural-and-fold-round",X,Y);(void)fun_graph_range(s,X,Y);(void)four_color_add_natural(s,X,Y);
 Symbol check=four_color_encoding_require(s,AD_CHECK),vertices=require_diagram_code_vertices(s),ring=require_diagram_code_ring(s),graph=require_function_graph(s),image=require_function_image(s),apply=require_graph_apply(s);
 EncodingVertices v={.s=s,.g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,.names=p0(p1(X)),.layout=p0(p1(p1(X))),.code=p0(p1(p1(p1(X)))),.len=require_list_length(s),.at=four_color_structure_require(s,SC_AT),.norm=require_to_list(s)};
 v.n=unary(v.len,v.names);v.word[0]=p1(p1(v.layout));v.word[1]=p0(p1(v.layout));v.actual[0]=p1(p1(v.code));v.actual[1]=p0(p1(v.code));
 unsigned rows[]={AD_VERTEX_ROW,AD_INSIDE_ROW,AD_GROUP_ROW};for(unsigned j=0;j<3;++j)v.row[j]=four_color_encoding_require(s,rows[j]);
 FolOperator ops[]={{v.row[0],0,2},{v.row[1],0,2},{v.row[2],0,2},{v.len,0,1},{v.norm,0,1},{v.at,0,2},{apply,0,2},{image,0,1},{graph,2,2},{require_natural(s),0,1},{require_cardinality(s),0,1},{require_select(s),2,2},{require_integer_add(s),0,2},{require_to_int(s),0,1},{require_to_nat(s),0,1},{four_color_structure_require(s,SC_ADD),0,2},{four_color_encoding_require(s,AD_GROUP_MEMBER_ROW),0,2}};FolFold folds[17];fol_operators_begin(folds,17,ops);
 v.checked=fol_rewrite(logic_assume(v.g),opened(check,X,X));ThmBody wrapper=*get_thm(theory_node(get_thm(v.checked)->y).definition);if(wrapper.f!=boolean.And)v.checked=fol_rewrite(v.checked,proof_expand(wrapper.f,wrapper.x,wrapper.y));
 v.number=truth(v.g,list_truth(s,"list-length-natural",v.names,Y));
 for(unsigned j=0;j<2;++j){v.size[j]=unary(v.len,v.word[j]);v.length[j]=conjunct(v.checked,eq_value(v.size[j],unary(v.len,v.actual[j])));}
 for(unsigned j=0;j<3;++j){Symbol n=j?v.size[j-1]:v.n,w=j?v.word[j-1]:v.names,op=four_color_encoding_require(s,rows[j]+1);v.rows[j]=all_rows(s,op,v.row[j],n,X,conjunct(v.checked,term(op,n,X)),truth(v.g,list_truth(s,"list-length-natural",w,Y)));}
 Theorem vd=opened(vertices,v.code,v.code);ThmBody un=view(get_thm(vd)->f,sets.Union2),inside=view(un.x,sets.Image);Symbol ri=unary(ring,v.code);Theorem rd=opened(ring,v.code,v.code);ThmBody rg=view(get_thm(rd)->f,graph);
 Theorem rr=kernel_chain(proof_diagonal_congruence(image,rd),opened(image,get_thm(rd)->f,get_thm(rd)->f));rr=kernel_chain(rr,exact(fun_graph_range(s,rg.x,rg.y)));
 ThmBody outer=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,equality_axioms.Eq),named=view(outer.y,sets.Image);Theorem inclusions[2];
 for(unsigned direction=0;direction<2;++direction){
  Symbol from=direction?outer.y:get_thm(vd)->f,to=direction?get_thm(vd)->f:outer.y,z=set_subset_witness(from,to),h=both(v.g,set_in(z,from));Theorem member=logic_and_right(logic_assume(h)),each;
  if(!direction){
   Theorem split=fol_rewrite(member,set_union2_membership(z,un.x,un.y)),branches[2];Symbol parts[]={un.x,un.y};
   for(unsigned k=0;k<2;++k){
    Symbol g=both(h,set_in(z,parts[k])),i,p;Theorem value,index;
    if(!k){Symbol a;Theorem hit=image_witness(inside.x,inside.y,z,logic_and_right(logic_assume(g)),&a),located=list_image_index(s,v.actual[0],a,logic_and_left(hit),&i);index=logic_and_left(located);value=equal_chain(logic_and_right(hit),fol_object_congruence(logic_and_right(located),pair(boolean.False,context.Bvar0)));}
    else{Theorem m=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(z),rr));ThmBody im=view(get_thm(rr)->f,sets.Image);Theorem hit=image_witness(im.x,im.y,z,m,&i);index=logic_and_left(hit);index=rewrite(index,logic_eq_argument(sets.In,eq_under(g,list_equation(s,"list-length-normalized",v.actual[1],Y)),i,true));Theorem val=four_color_bounded_value(s,v.actual[1],i,natural_member(s,unary(v.len,v.actual[1]),i,truth(g,list_truth(s,"list-length-natural",v.actual[1],Y)),index),index);value=equal_chain(logic_and_right(hit),fol_object_congruence(logic_eq_symmetry(val),pair(boolean.True,p0(context.Bvar0))));}
    index=rewrite(index,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,v.length[k])),i,true));Theorem entry=encoding_vertex_value(&v,k,i,index,&p);value=equal_chain(value,logic_eq_symmetry(logic_and_right(entry)));
    branches[k]=image_insert(named.x,named.y,z,p,logic_and_left(entry),value);
   }
   each=logic_or_cases(split,branches[0],branches[1]);
  }else{
   Symbol p;Theorem hit=image_witness(named.x,named.y,z,member,&p),pm=logic_and_left(hit),value=logic_and_right(hit);Symbol inside_member=set_in(p,fun_image(unary(v.norm,v.word[0])));Theorem branches[2];
   for(unsigned k=0;k<2;++k){
    Symbol g=both(h,k?unary(boolean.Not,inside_member):inside_member),i,q;Theorem found;
    if(!k){found=list_image_index(s,v.word[0],p,logic_and_right(logic_assume(g)),&i);found=bool_implications_conjoin(logic_and_left(found),logic_eq_symmetry(logic_and_right(found)));}
    else found=group_index(&v,p,encoding_missing_inside(&v,p,logic_weaken(g,pm),logic_and_right(logic_assume(g))),&i);
    Theorem entry=encoding_vertex_value(&v,k,i,logic_and_left(found),&q),label=equal_chain(fol_object_congruence(logic_eq_symmetry(logic_and_right(found)),term(v.at,ctx_lift(v.names),context.Bvar0)),logic_and_right(entry));
    label=equal_chain(logic_weaken(g,value),label);Theorem index=rewrite(logic_and_left(found),logic_eq_argument(sets.In,logic_weaken(g,v.length[k]),i,true)),out;
    if(!k){Symbol a=term(v.at,v.actual[0],i);Theorem im=list_at_image(s,v.actual[0],i,index);FolFold raw;fol_unfold_begin(&raw,image);out=image_insert(inside.x,inside.y,z,a,im,label);fol_fold_end(&raw);}
    else{Theorem val=four_color_bounded_value(s,v.actual[1],i,natural_member(s,unary(v.len,v.actual[1]),i,truth(g,list_truth(s,"list-length-natural",v.actual[1],Y)),index),index);label=equal_chain(label,fol_object_congruence(val,pair(boolean.True,p0(context.Bvar0))));index=rewrite(index,logic_eq_argument(sets.In,eq_under(g,proof_symm(list_equation(s,"list-length-normalized",v.actual[1],Y))),i,true));ThmBody im=view(get_thm(rr)->f,sets.Image);out=image_insert(im.x,im.y,z,i,index,label);out=fol_rewrite_reverse(out,proof_congruence(sets.In,proof_refl(z),rr));}
    branches[k]=fol_rewrite_reverse(logic_or_intro(out,set_in(z,k?un.x:un.y),k),set_union2_membership(z,un.x,un.y));
   }
   each=logic_or_cases(truth(h,proof_symm(bool_or_complement(inside_member))),branches[0],branches[1]);
  }
  inclusions[direction]=set_subset_intro(from,to,logic_curry(each));
 }
 Theorem result=fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(get_thm(vd)->f,outer.y));result=equal_chain(eq_under(v.g,vd),result);fol_operators_end(folds,17);(void)ri;return result;
}
static Theorem table_contract_labels(DefinitionState*s,bool indexed,Symbol target){
 (void)list_truth(s,"list-nonempty-valid",X,Y);
 Symbol row=four_color_structure_require(s,SC_CONTRACT_ROW),all=four_color_structure_require(s,SC_CONTRACT_ALL),image=require_function_image(s);
 FolOperator ops[]={{row,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{image,0,1}};FolFold folds[7];fol_operators_begin(folds,7,ops);
 FolFold rs;Tables t=table_setup(s,indexed,target,&rs);Symbol word=field(t.data,SC_CONTRACT),out=field(t.data,SC_CONTRACT_LABELS),n=unary(t.len,word),g=t.g;
 ThmBody goal=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,equality_axioms.Eq),actual=view(goal.x,sets.Image),given=view(goal.y,sets.Image);
 Theorem number=truth(g,list_truth(s,"list-length-natural",word,Y)),same=conjunct(t.check,eq_value(unary(t.len,out),n));
 Theorem positive=less_member(s,boolean.False,n,conjunct(t.check,term(t.lt,boolean.False,n)),number_normal(s,n,number));
 Theorem nz=set_member_nonempty(n,boolean.False,positive);nz=rewrite(nz,fol_object_congruence(logic_eq_symmetry(same),unary(boolean.Not,eq_value(context.Bvar0,boolean.False))));
 Theorem valid=use(truth(g,list_truth(s,"list-nonempty-valid",out,Y)),nz),normal=use(truth(g,list_truth(s,"to-list-identity",out,Y)),valid);
 Theorem rows=all_rows(s,all,row,n,t.data,conjunct(t.check,term(all,n,t.data)),number),inclusions[2];
 for(unsigned direction=0;direction<2;++direction){
  Symbol from=direction?goal.y:goal.x,to=direction?goal.x:goal.y,z=set_subset_witness(from,to),h=both(g,set_in(z,from)),i,v;
  Theorem index,value,found;
  if(!direction){found=image_witness(actual.x,actual.y,z,logic_and_right(logic_assume(h)),&i);index=logic_and_left(found);value=logic_and_right(found);v=term(t.at,out,i);}
  else{
   found=image_witness(given.x,given.y,z,logic_and_right(logic_assume(h)),&v);value=logic_and_right(found);
   Theorem normalized=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,normal)),unary(image,context.Bvar0));
   Theorem member=rewrite(logic_and_left(found),logic_eq_argument(sets.In,normalized,v,true));
   Theorem locate=list_image_index(s,out,v,member,&i);index=rewrite(logic_and_left(locate),logic_eq_argument(sets.In,logic_weaken(h,same),i,true));
   value=equal_chain(value,fol_object_congruence(logic_and_right(locate),set_upair(p0(context.Bvar0),p1(context.Bvar0))));v=term(t.at,out,i);
  }
  Theorem r=use(fol_all_eliminate(logic_weaken(h,rows),i),index);r=fol_rewrite(r,opened(row,i,t.data));
  Theorem choices=logic_and_right(logic_and_right(logic_and_right(r)));ThmBody alternatives=view(get_thm(choices)->y,boolean.Or);Theorem equations[2];Symbol branches[]={alternatives.x,alternatives.y};
  for(unsigned j=0;j<2;++j){Symbol k=both(h,branches[j]);Theorem parts=logic_and_right(logic_assume(k));equations[j]=object_two(sets.Upair,logic_and_left(parts),logic_and_right(parts));if(j){ThmBody e=view(get_thm(equations[j])->y,equality_axioms.Eq),p=view(e.y,sets.Upair);equations[j]=equal_chain(equations[j],eq_under(k,set_upair_commutative(p.x,p.y)));}}
  Theorem identified=logic_or_cases(choices,equations[0],equations[1]);Theorem member;
  if(!direction){
   value=equal_chain(value,logic_eq_symmetry(identified));Theorem il=rewrite(index,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,same)),i,true));
   member=list_at_image(s,out,i,il);member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(v),opened(image,unary(t.norm,out),unary(t.norm,out))));member=rewrite(member,fol_object_congruence(logic_weaken(h,normal),set_in(ctx_lift(v),unary(image,context.Bvar0))));
   member=image_insert(given.x,given.y,z,v,member,value);
  }else{value=equal_chain(value,identified);member=image_insert(actual.x,actual.y,z,i,index,value);}
  inclusions[direction]=set_subset_intro(from,to,logic_curry(member));
 }
 Theorem result=fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(goal.x,goal.y));fol_fold_end(&rs);fol_operators_end(folds,7);return result;
}
static Theorem table_contract_label_bounds(DefinitionState*s,bool indexed,Symbol target){
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);(void)list_truth(s,"natural-and-fold-round",X,Y);
 Symbol row=four_color_structure_require(s,SC_CONTRACT_ROW),all=four_color_structure_require(s,SC_CONTRACT_ALL);
 FolOperator ops[]={{row,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1}};FolFold folds[6];fol_operators_begin(folds,6,ops);
 FolFold rs;Tables t=table_setup(s,indexed,target,&rs);Symbol word=field(t.data,SC_CONTRACT),cc=field(t.data,SC_CONTRACT_LABELS),labels=field(t.data,SC_LABEL),reps=field(t.data,SC_REPS),n=unary(t.len,word),nv=unary(t.len,reps),q=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,i=fol_witness(q,false),g=both(t.g,set_in(i,unary(t.len,cc)));
 Theorem length=conjunct(t.check,eq_value(unary(t.len,cc),n)),index=rewrite(logic_and_right(logic_assume(g)),logic_eq_argument(sets.In,logic_weaken(g,length),i,true));
 Theorem rows=all_rows(s,all,row,n,t.data,conjunct(t.check,term(all,n,t.data)),truth(t.g,list_truth(s,"list-length-natural",word,Y))),r=use(fol_all_eliminate(logic_weaken(g,rows),i),index);r=fol_rewrite(r,opened(row,i,t.data));
 Symbol c=term(t.at,word,i),e=term(t.at,t.tables[0],c),actual=term(t.at,cc,i);Theorem cm=less_member(s,c,t.d,logic_and_left(r),logic_weaken(g,t.number)),em=table_bound(&t,0,c,cm),normal=number_normal(s,nv,truth(g,list_truth(s,"list-length-natural",reps,Y))),bounds[2];Symbol points[]={c,e};Theorem members[]={cm,em};
 for(unsigned j=0;j<2;++j){Theorem dr=table_row(&t,points[j],members[j]);Symbol label=term(t.at,labels,points[j]);bounds[j]=less_member(s,label,nv,conjunct(dr,term(t.lt,label,nv)),normal);}
 Theorem choices=logic_and_right(logic_and_right(logic_and_right(r)));ThmBody split=view(get_thm(choices)->y,boolean.Or);Symbol cases[]={split.x,split.y};Theorem branches[2];
 for(unsigned j=0;j<2;++j){Symbol h=both(g,cases[j]);Theorem parts=logic_and_right(logic_assume(h)),left=logic_and_left(parts),right=logic_and_right(parts);Theorem a=rewrite(logic_weaken(h,bounds[j]),logic_eq_argument(sets.In,logic_eq_symmetry(left),nv,false)),b=rewrite(logic_weaken(h,bounds[1-j]),logic_eq_argument(sets.In,logic_eq_symmetry(right),nv,false));branches[j]=bool_implications_conjoin(a,b);}
 Theorem result=fol_all_intro(q,logic_curry(logic_or_cases(choices,branches[0],branches[1])));fol_fold_end(&rs);fol_operators_end(folds,6);(void)actual;return result;
}
static Theorem encoding_contract(DefinitionState*s,bool indexed,Symbol target){
 const char*dep=indexed?"indexed-structure-contract-label-bounds":"structure-contract-label-bounds";
 (void)fact(s,dep,X,Y);(void)list_truth(s,"natural-and-fold-round-map",X,Y);(void)list_truth(s,"natural-and-fold-round",X,Y);(void)set_image_upair(X,Y,context.Bvar0);
 Symbol data=indexed?p0(p0(p0(X))):p0(X),enc=indexed?pair(data,p1(X)):X,check=four_color_encoding_require(s,AD_CHECK),row=four_color_encoding_require(s,AD_CONTRACT_ROW),all=four_color_encoding_require(s,AD_CONTRACT_ALL),cset=four_color_encoding_require(s,AD_CONTRACT_SET),relabel=require_graph_relabel(s),len=require_list_length(s),norm=require_to_list(s),at=four_color_structure_require(s,SC_AT),apply=require_graph_apply(s),range=require_function_image(s),names=p0(p1(enc)),cc=field(data,SC_CONTRACT_LABELS),contracts=p1(p1(p1(p1(enc)))),n=unary(len,names),m=unary(len,cc),f=unary(norm,names);
 FolOperator ops[]={{row,0,2},{len,0,1},{norm,0,1},{at,0,2},{apply,0,2},{range,0,1},{require_natural(s),0,1},{relabel,0,2},{cset,0,1}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 ThmBody claim=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=claim.x;
 Theorem checked=fol_rewrite(logic_and_right(logic_assume(g)),opened(check,enc,enc));ThmBody wrapper=*get_thm(theory_node(get_thm(checked)->y).definition);if(wrapper.f!=boolean.And)checked=fol_rewrite(checked,proof_expand(wrapper.f,wrapper.x,wrapper.y));
 Theorem nn=truth(g,list_truth(s,"list-length-natural",names,Y)),mn=truth(g,list_truth(s,"list-length-natural",cc,Y)),length=conjunct(checked,eq_value(m,unary(len,contracts))),nv=conjunct(checked,eq_value(n,unary(len,field(data,SC_REPS))));
 Theorem bounds=use(truth(g,fact(s,dep,p0(X),Y)),logic_and_left(logic_assume(g))),rows=all_rows(s,all,row,m,enc,conjunct(checked,term(all,m,enc)),mn);
 Theorem ld=opened(cset,contracts,contracts),cd=opened(cset,cc,cc);ThmBody left=view(get_thm(ld)->f,sets.Image),source=view(get_thm(cd)->f,sets.Image);
 Symbol body=term(apply,ctx_lift(f),context.Bvar0),edgebody=set_image(context.Bvar0,ctx_comp(body,ctx_keep(context.Tail))),nested=set_image(unary(cset,cc),edgebody);
 Theorem rd=proof_diagonal_congruence(boolean.P1,opened(relabel,pair(n,unary(cset,cc)),f));rd=kernel_chain(rd,fol_equal(get_thm(rd)->f,nested));
 rd=kernel_chain(rd,proof_congruence(sets.Image,cd,proof_refl(edgebody)));rd=kernel_chain(rd,set_image_composition(source.x,source.y,edgebody));ThmBody right=view(get_thm(rd)->f,sets.Image);
 Theorem inclusions[2];Symbol expressions[]={get_thm(ld)->f,get_thm(rd)->f};ThmBody images[]={left,right};Symbol words[]={contracts,cc};
 for(unsigned direction=0;direction<2;++direction){
  Symbol from=expressions[direction],to=expressions[1-direction],z=set_subset_witness(from,to),h=both(g,set_in(z,from)),a,i;
  Theorem found=image_witness(images[direction].x,images[direction].y,z,logic_and_right(logic_assume(h)),&a),located=list_image_index(s,words[direction],a,logic_and_left(found),&i),index=logic_and_left(located),value=logic_and_right(found);
  value=equal_chain(value,fol_object_congruence(logic_and_right(located),images[direction].y));
  if(!direction)index=rewrite(index,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,length)),i,true));
  Symbol c=term(at,cc,i),actual=term(at,contracts,i),ends[]={p0(c),p1(c)};Theorem bs=use(fol_all_eliminate(logic_weaken(h,bounds),i),index),vals[2];
  for(unsigned k=0;k<2;++k){Theorem b=k?logic_and_right(bs):logic_and_left(bs);b=rewrite(b,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,nv)),ends[k],true));vals[k]=four_color_bounded_value(s,names,ends[k],natural_member(s,n,ends[k],logic_weaken(h,nn),b),b);}
  Theorem r=use(fol_all_eliminate(logic_weaken(h,rows),i),index);r=fol_rewrite(r,opened(row,i,enc));ThmBody split=view(get_thm(r)->y,boolean.Or);Symbol alternatives[]={split.x,split.y};Theorem choices[2];
  for(unsigned k=0;k<2;++k){Symbol j=both(h,alternatives[k]);Theorem p=logic_and_right(logic_assume(j));choices[k]=object_two(sets.Upair,logic_and_left(p),logic_and_right(p));if(k)choices[k]=equal_chain(choices[k],eq_under(j,set_upair_commutative(p1(actual),p0(actual))));}
  Theorem same=logic_or_cases(r,choices[0],choices[1]);same=equal_chain(logic_eq_symmetry(object_two(sets.Upair,vals[0],vals[1])),same);
  Theorem eval=fol_value(c,right.y);Symbol expected=set_image(set_upair(ends[0],ends[1]),body);eval=kernel_chain(eval,fol_equal(get_thm(eval)->f,expected));eval=kernel_chain(eval,set_image_upair(ends[0],ends[1],body));eval=kernel_chain(eval,proof_congruence(sets.Upair,fol_value(ends[0],body),fol_value(ends[1],body)));
  same=equal_chain(eq_under(h,eval),same);same=equal_chain(same,eq_under(h,proof_symm(fol_value(actual,left.y))));
  value=equal_chain(value,direction?same:logic_eq_symmetry(same));
  Symbol other=direction?actual:c;Theorem oi=direction?rewrite(index,logic_eq_argument(sets.In,logic_weaken(h,length),i,true)):index,om=list_at_image(s,words[1-direction],i,oi),out;
  FolFold raw;fol_unfold_begin(&raw,range);out=image_insert(images[1-direction].x,images[1-direction].y,z,other,om,value);fol_fold_end(&raw);
  inclusions[direction]=set_subset_intro(from,to,logic_curry(out));
 }
 Theorem result=fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(expressions[0],expressions[1]));result=equal_chain(equal_chain(eq_under(g,ld),result),eq_under(g,proof_symm(rd)));fol_operators_end(folds,9);return result;
}
/* Both directions use the native incidence witnesses. The reverse direction
 * uses exactly the stored dart position, not a search over vertex pairs. */
static Theorem indexed_graph_labels(DefinitionState*s,Symbol target,bool ordered){
 Symbol source=four_color_sparse_structure_require(s,SS_SOURCE_ROW),sources=four_color_sparse_structure_require(s,SS_SOURCE_ALL),neighbor=four_color_sparse_structure_require(s,SS_NEIGHBOR_ROW),neighbors=four_color_sparse_structure_require(s,SS_NEIGHBOR_ALL),dart=four_color_sparse_structure_require(s,SS_DART_ROW),darts=four_color_sparse_structure_require(s,SS_DART_ALL),graph=four_color_structure_require(s,SC_GRAPH);
 FolOperator ops[]={{source,0,2},{neighbor,0,2},{dart,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{require_function_image(s),0,1}};FolFold folds[9];fol_operators_begin(folds,9,ops);
 FolFold rs;Tables t=table_setup(s,true,target,&rs);Symbol g=t.g,w=p0(X),labels=field(t.data,SC_LABEL),ns=field(t.data,SC_NEIGHBORS),vcount=unary(t.len,field(t.data,SC_REPS));
 ThmBody goal=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,equality_axioms.Eq),dual=view(goal.y,boolean.Pair);Theorem gd=ordered?proof_refl(goal.x):opened(graph,t.data,t.data);ThmBody gp=view(get_thm(gd)->f,boolean.Pair),uniondef=view(gp.y,sets.Iunion),actual=view(dual.y,sets.Image);
 Theorem sparse=logic_and_left(fol_rewrite(logic_assume(g),opened(four_color_orbit_structure_require(s,OC_CHECK),X,X)));sparse=fol_rewrite(sparse,opened(four_color_orbit_structure_require(s,OC_SPARSE_CHECK),w,w));
 Theorem vn=truth(g,list_truth(s,"list-length-natural",field(t.data,SC_REPS),Y)),srcrows=all_rows(s,sources,source,vcount,w,conjunct(sparse,term(sources,vcount,w)),vn),dartrows=all_rows(s,darts,dart,t.d,w,conjunct(sparse,term(darts,t.d,w)),t.natural),inclusions[2];
 for(unsigned direction=0;direction<2;++direction){
  Symbol from=direction?dual.y:gp.y,to=direction?gp.y:dual.y,z=set_subset_witness(from,to),h=both(g,set_in(z,from)),d,u,v;Theorem dm,um,vm,value,result;
  if(!direction){
   Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),set_iunion_membership(z,uniondef.x,uniondef.y));u=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);um=logic_and_left(parts);
   Theorem local=fol_rewrite(logic_and_right(parts),proof_congruence(sets.In,proof_refl(z),fol_value(u,uniondef.y)));ThmBody im=view(view(get_thm(local)->y,sets.In).y,sets.Image);
   Theorem found=image_witness(im.x,im.y,z,local,&v);vm=logic_and_left(found);value=logic_and_right(found);Symbol row=term(t.at,ns,u),j;
   Theorem index=list_image_index(s,row,v,vm,&j);
   Theorem sr=use(fol_all_eliminate(logic_weaken(h,srcrows),u),um);sr=fol_rewrite_reverse(sr,kernel_chain(row_round(s,source,u,w),ite_round_definition(term(source,u,w))));sr=fol_rewrite(sr,opened(source,u,w));
   Theorem rn=truth(h,list_truth(s,"list-length-natural",row,Y));Theorem nr=all_rows(s,neighbors,neighbor,unary(t.len,row),pair(u,w),logic_and_right(sr),rn);
   nr=use(fol_all_eliminate(nr,j),logic_and_left(index));nr=fol_rewrite(nr,opened(neighbor,j,pair(u,w)));ThmBody nb=view(get_thm(logic_and_left(nr))->y,t.lt);d=nb.x;dm=less_member(s,d,t.d,logic_and_left(nr),logic_weaken(h,t.number));
   Theorem lu=logic_and_left(logic_and_right(nr)),lv=equal_chain(logic_and_right(logic_and_right(nr)),logic_eq_symmetry(logic_and_right(index)));
   value=equal_chain(value,logic_eq_symmetry(object_two(ordered?boolean.Pair:sets.Upair,lu,lv)));result=image_insert(actual.x,actual.y,z,d,dm,value);
  }else{
   Theorem found=image_witness(actual.x,actual.y,z,logic_and_right(logic_assume(h)),&d);dm=logic_and_left(found);value=logic_and_right(found);u=term(t.at,labels,d);v=term(t.at,labels,term(t.at,t.tables[0],d));
   Theorem dr=table_row(&t,d,dm);um=less_member(s,u,vcount,conjunct(dr,term(t.lt,u,vcount)),number_normal(s,vcount,logic_weaken(h,vn)));
   Theorem incidence=use(fol_all_eliminate(logic_weaken(h,dartrows),d),dm);incidence=fol_rewrite(incidence,opened(dart,d,w));Symbol row=term(t.at,ns,u),pos=view(get_thm(logic_and_left(incidence))->y,t.lt).x;
   Theorem bound=less_member(s,pos,unary(t.len,row),logic_and_left(incidence),number_normal(s,unary(t.len,row),truth(h,list_truth(s,"list-length-natural",row,Y))));vm=list_at_image(s,row,pos,bound);vm=rewrite(vm,logic_eq_argument(sets.In,logic_and_right(incidence),fun_image(unary(t.norm,row)),false));
   Theorem eval=fol_value(u,uniondef.y);ThmBody im=view(get_thm(eval)->f,sets.Image);
   FolFold raw;fol_unfold_begin(&raw,require_function_image(s));vm=match(vm,set_in(v,im.x));fol_fold_end(&raw);
   result=image_insert(im.x,im.y,z,v,vm,value);result=fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(z),eval));
   Theorem meaning=set_iunion_membership(z,uniondef.x,uniondef.y);result=fol_rewrite_reverse(fol_exists_intro(get_thm(meaning)->f,u,bool_implications_conjoin(um,result)),meaning);
  }
  inclusions[direction]=set_subset_intro(from,to,logic_curry(result));
 }
 Theorem edges=fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(gp.y,dual.y));Theorem result=equal_chain(eq_under(g,gd),object_two(boolean.Pair,truth(g,eq_reflexive(vcount)),edges));fol_fold_end(&rs);fol_operators_end(folds,9);return result;
}
static Theorem table_structure_soundness(DefinitionState*s,bool indexed){
 const char*names[]={"structure-map-valid","structure-map-embeddable","structure-map-contract","structure-graph-labels","structure-ring-labels","structure-contract-labels"};
 const char*indexed_names[]={"indexed-structure-map-valid","indexed-structure-map-embeddable","indexed-structure-map-contract","indexed-structure-graph-labels","indexed-structure-ring-labels","indexed-structure-contract-labels"};
 Symbol g=unary(indexed?four_color_orbit_structure_require(s,OC_CHECK):four_color_structure_require(s,SC_CHECK),X),data=indexed?p0(p0(X)):X;Theorem parts[6];for(unsigned j=0;j<6;++j)parts[j]=use(truth(g,fact(s,indexed?indexed_names[j]:names[j],X,Y)),logic_assume(g));
 Theorem result=parts[5];for(unsigned j=5;j-->0;)result=bool_implications_conjoin(parts[j],result);
 return fol_rewrite_reverse(result,opened(four_color_structure_require(s,SC_CONCLUSION),data,data));
}
typedef struct {Tables*t;Symbol labels,reps,n,row;Theorem rows,natural;} LabelVertices;
static Theorem vertex_row_at(LabelVertices*v,Symbol x,Theorem member){
 Symbol g=get_thm(member)->x;DefinitionState*s=v->t->s;
 Theorem row=use(fol_all_eliminate(logic_weaken(g,v->rows),x),member);
 row=fol_rewrite_reverse(row,kernel_chain(row_round(s,v->row,x,v->t->data),ite_round_definition(term(v->row,x,v->t->data))));
 return fol_rewrite(row,opened(v->row,x,v->t->data));
}
static LabelVertices label_vertices(Tables*t){
 DefinitionState*s=t->s;LabelVertices v={.t=t,.labels=field(t->data,SC_LABEL),.reps=field(t->data,SC_REPS),.row=four_color_structure_require(s,SC_VERTEX_ROW)};v.n=unary(t->len,v.reps);v.natural=truth(t->g,list_truth(s,"list-length-natural",v.reps,Y));
 Symbol all=four_color_structure_require(s,SC_VERTEX_ALL);v.rows=all_rows(s,all,v.row,v.n,t->data,conjunct(t->check,term(all,v.n,t->data)),v.natural);return v;
}
/* The label of the recorded face head is the label of the dart. The two
 * inverse equations come from the dart and vertex rows, respectively. */
static Theorem label_at_head(LabelVertices*v,Symbol x,Theorem member){
 Tables*t=v->t;Symbol g=get_thm(member)->x,label=term(t->at,v->labels,x),head=term(t->at,term(t->at,field(t->data,SC_FACE_ORBITS),x),boolean.False);
 Theorem d=table_row(t,x,member),bound=less_member(t->s,label,v->n,conjunct(d,term(t->lt,label,v->n)),number_normal(t->s,v->n,logic_weaken(g,v->natural)));
 Theorem r=vertex_row_at(v,label,bound),representative=conjunct(d,eq_value(head,term(t->at,v->reps,label)));
 return equal_chain(fol_object_congruence(representative,term(t->at,ctx_lift(v->labels),context.Bvar0)),conjunct(r,eq_value(term(t->at,v->labels,term(t->at,v->reps,label)),label)));
}
static Theorem structure_face_labels(DefinitionState*s,Symbol target){
 (void)fact(s,"structure-map-valid",X,Y);(void)fact(s,"orbit-invariant",X,Y);(void)fact(s,"orbit-subset",X,Y);
 Symbol vertex=four_color_structure_require(s,SC_VERTEX_ROW),orb=require_finite_orbit(s),cl=require_closed_under(s),graph=require_graph_apply(s);
 FolOperator ops[]={{vertex,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{graph,0,2},{require_natural(s),0,1},{orb,0,2},{cl,0,2}};FolFold folds[8];fol_operators_begin(folds,8,ops);
 /* table_setup's consumer has just the check as guard; add the root bound
  * only when specializing the invariant theorem. */
 Symbol base=definition_require(s,&four_color_finitary_challenge("structure-map-valid")->recipe);FolFold rs;Tables t=table_setup(s,false,base,&rs);LabelVertices v=label_vertices(&t);
 Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,hfun=unary(t.norm,v.labels);Theorem rule=truth(g,fact(s,"orbit-invariant",pair(t.d,t.fn[1]),pair(hfun,Y)));Symbol premise=view(get_thm(rule)->y,boolean.Impl).x,q=view(view(premise,boolean.And).y,boolean.And).y;
 Symbol x=fol_witness(q,false),h=both(g,set_in(x,t.d)),next=term(t.at,t.tables[1],x);Theorem member=logic_and_right(logic_assume(h)),nextmember=table_bound(&t,1,x,member),row=table_row(&t,x,member),heads=logic_and_right(logic_and_left(row));
 Theorem same=fol_object_congruence(heads,term(t.at,ctx_lift(v.labels),context.Bvar0));same=equal_chain(equal_chain(logic_eq_symmetry(label_at_head(&v,next,nextmember)),same),label_at_head(&v,x,member));
 same=equal_chain(equal_chain(logic_eq_symmetry(extra_table_value(&t,v.labels,next,nextmember)),same),extra_table_value(&t,v.labels,x,member));
 Theorem advance=fol_object_congruence(table_value(&t,1,x,member),term(graph,ctx_lift(hfun),context.Bvar0));same=equal_chain(logic_eq_symmetry(advance),same);
 FolFold raw;fol_unfold_begin(&raw,graph);Theorem invariant=fol_all_intro(q,logic_curry(same));fol_fold_end(&raw);
 Theorem closed=table_closed(&t,1),root=logic_and_right(logic_assume(g));Theorem all=use(rule,bool_implications_conjoin(logic_weaken(g,closed),bool_implications_conjoin(root,invariant)));
 Symbol targetq=view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,z=fol_witness(targetq,false),k=both(g,set_in(z,term(orb,pair(t.d,t.fn[1]),Y)));Theorem zm=logic_and_right(logic_assume(k));
 Theorem zd=use(use(truth(k,set_subset_eliminate(z,term(orb,pair(t.d,t.fn[1]),Y),t.d)),truth(k,fact(s,"orbit-subset",pair(t.d,t.fn[1]),Y))),zm);
 Theorem values=use(fol_all_eliminate(logic_weaken(k,all),z),zm);fol_unfold_begin(&raw,graph);values=match(values,eq_value(term(graph,hfun,z),term(graph,hfun,Y)));fol_fold_end(&raw);
 values=equal_chain(equal_chain(extra_table_value(&t,v.labels,z,zd),values),logic_eq_symmetry(extra_table_value(&t,v.labels,Y,logic_weaken(k,root))));
 Theorem result=fol_all_intro(targetq,logic_curry(values));fol_fold_end(&rs);fol_operators_end(folds,8);return result;
}
#include "embedding-encoding-rows.inc"

static Theorem dense_pair_row(LabelVertices*v,Symbol u,Symbol z,Theorem um,Theorem zm){
 Tables*t=v->t;DefinitionState*s=t->s;Symbol g=get_thm(um)->x,all=four_color_structure_require(s,SC_PAIR_ALL),row=four_color_structure_require(s,SC_PAIR_ROW),data=pair(u,t->data);
 Theorem vertices=vertex_row_at(v,u,um),checked=conjunct(vertices,term(all,v->n,data));
 Theorem rows=all_rows(s,all,row,v->n,data,checked,logic_weaken(g,v->natural));
 return fol_rewrite(use(fol_all_eliminate(rows,z),zm),opened(row,z,data));
}
static Theorem adjacency_counted(DefinitionState*s,Symbol word,Symbol data,Symbol g){
 return use(truth(g,fact(s,"structure-adjacency-cardinality",unary(require_list_length(s),word),data)),truth(g,list_truth(s,"list-length-natural",word,Y)));
}
static Theorem adjacency_index(DefinitionState*s,Symbol word,Symbol data,Theorem positive,Symbol*i){
 Symbol g=get_thm(positive)->x,row=four_color_structure_require(s,SC_ADJ_ROW),card=require_cardinality(s),n=unary(require_list_length(s),word),body=term(row,context.Bvar0,ctx_lift(data)),fiber=set_select(n,body);
 Theorem counted=adjacency_counted(s,word,data,g);positive=rewrite(positive,fol_object_congruence(counted,unary(boolean.Not,eq_value(context.Bvar0,boolean.False))));
 Symbol h=both(g,eq_value(fiber,boolean.False));Theorem zero=fol_object_congruence(logic_and_right(logic_assume(h)),unary(card,context.Bvar0));zero=equal_chain(zero,truth(h,cardinal_truth(s,"cardinality-empty",X,Y)));
 Theorem nz=refute_last(logic_contradiction(zero,logic_weaken(h,positive),boolean.False));Theorem member=use(truth(g,set_nonempty_member(fiber)),nz);*i=set_nonempty_witness(fiber);
 member=fol_rewrite(member,set_select_membership(*i,n,body));return fol_rewrite(member,proof_congruence(boolean.And,proof_refl(set_in(*i,n)),fol_evaluate(*i,body)));
}
static Theorem adjacency_positive(DefinitionState*s,Symbol word,Symbol data,Symbol i,Theorem index,Theorem row){
 Symbol g=get_thm(index)->x,op=four_color_structure_require(s,SC_ADJ_ROW),n=unary(require_list_length(s),word),body=term(op,context.Bvar0,ctx_lift(data)),fiber=set_select(n,body),count=term(four_color_structure_require(s,SC_ADJ_COUNT),n,data);
 Theorem member=fol_rewrite_reverse(bool_implications_conjoin(index,row),kernel_chain(set_select_membership(i,n,body),proof_congruence(boolean.And,proof_refl(set_in(i,n)),fol_evaluate(i,body))));
 Symbol h=both(g,eq_value(count,boolean.False));Theorem zero=equal_chain(logic_eq_symmetry(logic_weaken(h,adjacency_counted(s,word,data,g))),logic_and_right(logic_assume(h)));
 Theorem empty=use(truth(h,cardinal_zero_empty(s,fiber)),zero);member=rewrite(logic_weaken(h,member),logic_eq_argument(sets.In,empty,i,true));return refute_last(fol_rewrite(member,set_empty(i)));
}
static Theorem dense_graph_labels(DefinitionState*s,Symbol target,bool ordered){
 const char*deps[]={"structure-face-labels","structure-face-table-cycles","structure-adjacency-cardinality","structure-cycle-member-orbit","structure-occurrence-membership"};for(unsigned j=0;j<5;++j)(void)fact(s,deps[j],X,Y);
 Symbol vertex=four_color_structure_require(s,SC_VERTEX_ROW),boundrow=four_color_structure_require(s,SC_BOUND_ROW),pairrow=four_color_structure_require(s,SC_PAIR_ROW),adjrow=four_color_structure_require(s,SC_ADJ_ROW),graph=four_color_structure_require(s,SC_GRAPH),orbit=require_finite_orbit(s),image=require_function_image(s);
 FolOperator ops[]={{vertex,0,2},{boundrow,0,2},{pairrow,0,2},{adjrow,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_graph_apply(s),0,2},{require_natural(s),0,1},{image,0,1},{orbit,0,2},{require_cardinality(s),0,1},{require_select(s),2,2},{require_closed_under(s),0,2}};FolFold folds[14];fol_operators_begin(folds,14,ops);
 FolFold rs;Tables t=table_setup(s,false,target,&rs);LabelVertices labels=label_vertices(&t);Symbol g=t.g,ns=field(t.data,SC_NEIGHBORS),faces=field(t.data,SC_FACE_ORBITS),desc=pair(t.d,t.fn[1]);
 Theorem cycles=use(truth(g,fact(s,deps[1],X,Y)),logic_assume(g)),closed=table_closed(&t,1);
 ThmBody goal=view(view(get_thm(opened(target,X,Y))->f,boolean.Impl).y,equality_axioms.Eq),dual=view(goal.y,boolean.Pair);Theorem gd=ordered?proof_refl(goal.x):opened(graph,t.data,t.data);ThmBody gp=view(get_thm(gd)->f,boolean.Pair),uniondef=view(gp.y,sets.Iunion),actual=view(dual.y,sets.Image);Theorem inclusions[2];
 for(unsigned direction=0;direction<2;++direction){
  Symbol from=direction?dual.y:gp.y,to=direction?gp.y:dual.y,z=set_subset_witness(from,to),h=both(g,set_in(z,from)),d,u,v,rep,c,adjdata;Theorem dm,um,vm,value,result,vr,rm;
  if(!direction){
   Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),set_iunion_membership(z,uniondef.x,uniondef.y));u=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);um=logic_and_left(parts);
   Theorem local=fol_rewrite(logic_and_right(parts),proof_congruence(sets.In,proof_refl(z),fol_value(u,uniondef.y)));ThmBody im=view(view(get_thm(local)->y,sets.In).y,sets.Image);Theorem found=image_witness(im.x,im.y,z,local,&v);value=logic_and_right(found);
   Symbol row=term(t.at,ns,u),j;Theorem locate=list_image_index(s,row,v,logic_and_left(found),&j);vr=vertex_row_at(&labels,u,um);
   Symbol bounds=four_color_structure_require(s,SC_BOUND_ALL);Theorem br=all_rows(s,bounds,boundrow,unary(t.len,row),pair(row,labels.n),logic_and_left(vr),truth(h,list_truth(s,"list-length-natural",row,Y)));
   br=use(fol_all_eliminate(br,j),logic_and_left(locate));br=fol_rewrite(br,opened(boundrow,j,pair(row,labels.n)));vm=less_member(s,term(t.at,row,j),labels.n,br,number_normal(s,labels.n,logic_weaken(h,labels.natural)));vm=rewrite(vm,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(locate)),labels.n,false));
   rep=term(t.at,labels.reps,u);rm=less_member(s,rep,t.d,conjunct(vr,term(t.lt,rep,t.d)),logic_weaken(h,t.number));c=term(t.at,faces,rep);adjdata=pair(u,pair(v,t.data));
   Theorem has=rewrite(logic_and_left(found),logic_eq_symmetry(truth(h,fact(s,"structure-occurrence-membership",row,v))));Theorem positive=rewrite(has,dense_pair_row(&labels,u,v,um,vm));Symbol i;
   Theorem position=adjacency_index(s,c,adjdata,positive,&i);d=term(t.at,c,i);Theorem inimage=list_at_image(s,c,i,logic_and_left(position));
   Theorem ce=logic_and_left(logic_and_right(use(fol_all_eliminate(logic_weaken(h,cycles),rep),rm)));FolFold raw;fol_unfold_begin(&raw,image);inimage=rewrite(inimage,logic_eq_argument(sets.In,ce,d,true));fol_fold_end(&raw);
   dm=use(use(truth(h,set_subset_eliminate(d,term(orbit,desc,rep),t.d)),truth(h,fact(s,"orbit-subset",desc,rep))),inimage);
   Theorem eq=use(truth(h,fact(s,"structure-face-labels",X,rep)),bool_implications_conjoin(logic_weaken(h,logic_assume(g)),rm));eq=use(fol_all_eliminate(eq,d),inimage);eq=equal_chain(eq,conjunct(vr,eq_value(term(t.at,labels.labels,rep),u)));
   Theorem mate=fol_rewrite(logic_and_right(position),opened(adjrow,i,adjdata));value=equal_chain(value,logic_eq_symmetry(object_two(ordered?boolean.Pair:sets.Upair,eq,mate)));result=image_insert(actual.x,actual.y,z,d,dm,value);
  }else{
   Theorem found=image_witness(actual.x,actual.y,z,logic_and_right(logic_assume(h)),&d);dm=logic_and_left(found);value=logic_and_right(found);Symbol e=term(t.at,t.tables[0],d);u=term(t.at,labels.labels,d);v=term(t.at,labels.labels,e);
   Theorem dr=table_row(&t,d,dm),er=table_row(&t,e,table_bound(&t,0,d,dm));Theorem normal=number_normal(s,labels.n,logic_weaken(h,labels.natural));um=less_member(s,u,labels.n,conjunct(dr,term(t.lt,u,labels.n)),normal);vm=less_member(s,v,labels.n,conjunct(er,term(t.lt,v,labels.n)),normal);vr=vertex_row_at(&labels,u,um);
   rep=term(t.at,labels.reps,u);rm=less_member(s,rep,t.d,conjunct(vr,term(t.lt,rep,t.d)),logic_weaken(h,t.number));c=term(t.at,faces,rep);adjdata=pair(u,pair(v,t.data));Symbol dc=term(t.at,faces,d),cycop=four_color_structure_require(s,SC_CYCLE),has=unary(boolean.Not,eq_value(term(four_color_structure_require(s,SC_COUNT),unary(t.len,dc),pair(dc,d)),boolean.False));
   Theorem close=rewrite(logic_weaken(h,closed),fol_object_congruence(logic_eq_symmetry(logic_weaken(h,t.length[1])),term(require_closed_under(s),context.Bvar0,ctx_lift(t.fn[1]))));
   Theorem inorbit=use(truth(h,fact(s,"structure-cycle-member-orbit",pair(dc,t.tables[1]),d)),bool_implications_conjoin(conjunct(dr,term(cycop,dc,t.tables[1])),bool_implications_conjoin(close,conjunct(dr,has))));
   Theorem head=conjunct(dr,eq_value(term(t.at,dc,boolean.False),rep));Theorem transport=object_two(orbit,object_two(boolean.Pair,logic_weaken(h,t.length[1]),truth(h,eq_reflexive(t.fn[1]))),head);inorbit=rewrite(inorbit,logic_eq_argument(sets.In,transport,d,true));
   Theorem ce=logic_and_left(logic_and_right(use(fol_all_eliminate(logic_weaken(h,cycles),rep),rm)));Theorem inimage=rewrite(inorbit,logic_eq_argument(sets.In,logic_eq_symmetry(ce),d,true));Symbol i;Theorem locate=list_image_index(s,c,d,inimage,&i);
   Theorem mate=fol_object_congruence(logic_eq_symmetry(logic_and_right(locate)),term(t.at,ctx_lift(labels.labels),term(t.at,ctx_lift(t.tables[0]),context.Bvar0)));mate=fol_rewrite_reverse(mate,opened(adjrow,i,adjdata));
   Theorem positive=adjacency_positive(s,c,adjdata,i,logic_and_left(locate),mate);Theorem present=rewrite(positive,logic_eq_symmetry(dense_pair_row(&labels,u,v,um,vm)));present=rewrite(present,truth(h,fact(s,"structure-occurrence-membership",term(t.at,ns,u),v)));
   Theorem eval=fol_value(u,uniondef.y);ThmBody im=view(get_thm(eval)->f,sets.Image);result=image_insert(im.x,im.y,z,v,present,value);result=fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(z),eval));Theorem meaning=set_iunion_membership(z,uniondef.x,uniondef.y);result=fol_rewrite_reverse(fol_exists_intro(get_thm(meaning)->f,u,bool_implications_conjoin(um,result)),meaning);
  }
  inclusions[direction]=set_subset_intro(from,to,logic_curry(result));
 }
 Theorem edges=fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(gp.y,dual.y));Theorem result=equal_chain(eq_under(g,gd),object_two(boolean.Pair,truth(g,eq_reflexive(labels.n)),edges));fol_fold_end(&rs);fol_operators_end(folds,14);return result;
}
#include "sparse-structure-transport.inc"
#include "indexed-dense-structure.inc"
#include "native-orbit-count.inc"
#include "native-euler-cardinality.inc"
#include "encoding-incidences.inc"
#include "encoding-counts.inc"
#include "encoding-edges.inc"
#include "encoding-uniqueness.inc"
#include "encoding-exhaustion.inc"
#include "encoding-final.inc"
#include "encoding-soundness.inc"
#include "quiz-source-tables.inc"
Theorem four_color_map_foundation(DefinitionState*s,const char*name,Symbol target){
 if(!strcmp(name,"indexed-cycle-valid"))return indexed_cycle_validity(s,target);
 if(!strcmp(name,"indexed-cycle-membership"))return indexed_cycle_presence(s,target);
 if(!strcmp(name,"indexed-structure-dense"))return indexed_dense_check(s,target);
 if(!strcmp(name,"structure-quiz-face-view"))return quiz_source_face_view(s,target);
 if(!strcmp(name,"structure-quiz-rotations"))return quiz_source_rotations(s,target);
 if(!strcmp(name,"structure-quiz-face-count"))return four_color_count_cardinality_operations(s,four_color_quiz_require(s,QZ_FACE_COUNT),four_color_quiz_require(s,QZ_FACE_ROW),false,target);
 if(!strcmp(name,"structure-quiz-parent-count"))return four_color_count_cardinality_operations(s,four_color_quiz_require(s,QZ_PARENT_COUNT),four_color_quiz_require(s,QZ_PARENT_ROW),false,target);
 if(!strcmp(name,"sparse-structure-soundness"))return sparse_structure_soundness(s,target);
 if(strstr(name,"structure-edge-distinct"))return structure_edge_distinct(s,target,!strncmp(name,"indexed-",8));
 if(strstr(name,"structure-neighbor-distinct"))return structure_neighbor_symmetry(s,target,!strncmp(name,"indexed-",8),true);
 if(strstr(name,"structure-neighbor-symmetry"))return structure_neighbor_symmetry(s,target,!strncmp(name,"indexed-",8),false);
 if(!strcmp(name,"structure-directed-labels"))return dense_graph_labels(s,target,true);
 if(!strcmp(name,"indexed-structure-directed-labels"))return indexed_graph_labels(s,target,true);
 if(!strcmp(name,"encoding-edge-cardinality"))return four_color_count_cardinality_operations(s,four_color_encoding_require(s,AD_EDGE_MATCH_COUNT),four_color_encoding_require(s,AD_EDGE_MATCH_ROW),false,target);
 if(!strcmp(name,"encoding-boundary-unique"))return encoding_boundary_unique(s,target);
 if(!strcmp(name,"encoding-internal-unique"))return encoding_internal_unique(s,target);
 if(strstr(name,"encoding-neighbor-condition"))return encoding_neighbor_condition(s,target,!strncmp(name,"indexed-",8));
 if(strstr(name,"encoding-soundness"))return encoding_soundness(s,target,!strncmp(name,"indexed-",8));
 if(!strcmp(name,"encoding-edges-equal"))return encoding_edges_equal(s,target);
 if(!strcmp(name,"encoding-incidence-exhaustion"))return encoding_exhaustion(s,target);
 if(!strcmp(name,"encoding-neighbor-incidences")||!strcmp(name,"encoding-cross-incidences"))return encoding_incidences(s,target,!strcmp(name,"encoding-cross-incidences"));
 if(!strcmp(name,"structure-cyclic-no-two-cycle"))return structure_cyclic_no_two_cycle(s,target);
 if(!strcmp(name,"structure-count-injective"))return structure_count_injective(s,target);
 if(!strcmp(name,"encoding-neighbors-injective")||!strcmp(name,"encoding-cross-injective"))return encoding_row_injective(s,target,!strcmp(name,"encoding-cross-injective"));
 if(!strcmp(name,"encoding-group-injective"))return encoding_group_injective(s,target);
 if(!strcmp(name,"encoding-edges-subset"))return encoding_edges_subset(s,target);
 if(!strcmp(name,"encoding-degree-cardinality")||!strcmp(name,"encoding-cross-degree-cardinality"))return encoding_degree_cardinality(s,!strcmp(name,"encoding-cross-degree-cardinality"),target);
 if(!strcmp(name,"encoding-contract")||!strcmp(name,"indexed-encoding-contract"))return encoding_contract(s,!strncmp(name,"indexed-",8),target);
 if(strstr(name,"contract-label-bounds"))return table_contract_label_bounds(s,!strncmp(name,"indexed-",8),target);
 if(!strcmp(name,"encoding-vertices"))return encoding_vertices(s,target);
 if(!strcmp(name,"encoding-group-cardinality"))return four_color_count_cardinality_operations(s,four_color_encoding_require(s,AD_GROUP_MEMBER_COUNT),four_color_encoding_require(s,AD_GROUP_MEMBER_ROW),false,target);
 if(!strcmp(name,"structure-graph-labels"))return dense_graph_labels(s,target,false);
 if(!strcmp(name,"structure-face-labels"))return structure_face_labels(s,target);
 if(!strcmp(name,"structure-diagram-label-rows"))return structure_diagram_label_rows(s,target);
 if(!strcmp(name,"structure-diagram-face-representatives"))return structure_diagram_face_representatives(s,target);
 if(!strcmp(name,"structure-adjacency-cardinality"))return count_cardinality(s,SC_ADJ_COUNT,SC_ADJ_ROW,target);
 if(!strcmp(name,"indexed-structure-soundness")||!strcmp(name,"structure-soundness"))return table_structure_soundness(s,!strncmp(name,"indexed-",8));
 if(!strcmp(name,"indexed-structure-graph-labels"))return indexed_graph_labels(s,target,false);
 if(!strcmp(name,"encoding-names"))return encoding_names(s,target);
 if(!strcmp(name,"encoding-ring-labels"))return encoding_ring_labels(s,target);
 if(strstr(name,"ring-labels"))return table_ring_labels(s,!strncmp(name,"indexed-",8),target);
 if(strstr(name,"contract-labels"))return table_contract_labels(s,!strncmp(name,"indexed-",8),target);
 if(strstr(name,"map-contract"))return table_contract(s,!strncmp(name,"indexed-",8),target);
 if(strstr(name,"map-triad"))return table_triad(s,!strncmp(name,"indexed-",8),target);
 if(strstr(name,"endpoint-sparse"))return table_orbit_list(s,!strncmp(name,"indexed-",8),true,target);
 if(strstr(name,"map-endpoints"))return table_endpoints(s,!strncmp(name,"indexed-",8),target);
 if(strstr(name,"map-embeddable")){
  bool indexed=!strncmp(name,"indexed-",8);Symbol g=view(get_thm(opened(target,X,Y))->f,boolean.Impl).x,data=indexed?p0(p0(X)):X,map=unary(four_color_structure_require(s,SC_MAP),data),ring=field(data,SC_RING);
  Theorem geometry=use(truth(g,fact(s,indexed?"indexed-structure-map-patch-geometry":"structure-map-patch-geometry",X,Y)),logic_assume(g));
  Theorem arities=use(truth(g,fact(s,indexed?"indexed-structure-map-arities":"structure-map-arities",X,Y)),logic_assume(g));
  Theorem radius=use(truth(g,fact(s,indexed?"indexed-structure-map-radius":"structure-map-radius",X,Y)),logic_assume(g));
  return fol_rewrite_reverse(bool_implications_conjoin(geometry,bool_implications_conjoin(logic_and_right(arities),radius)),opened(require_map_embeddable(s),map,ring));
 }
 if(strstr(name,"map-radius"))return table_radius(s,!strncmp(name,"indexed-",8),target);
 if(!strcmp(name,"map-face-band-complement"))return face_band_complement(s);
 if(strstr(name,"map-patch-geometry"))return table_patch_geometry(s,!strncmp(name,"indexed-",8),target);
 if(!strcmp(name,"structure-intersection-disjoint"))return intersection_disjoint(s);
 if(strstr(name,"map-simple-ring"))return table_orbit_list(s,!strncmp(name,"indexed-",8),false,target);
 if(strstr(name,"map-arities"))return table_arities(s,!strncmp(name,"indexed-",8),target);
 if(!strcmp(name,"structure-incidence-cardinality"))return count_cardinality(s,SC_INCIDENCE_COUNT,SC_INCIDENCE_ROW,target);
 if(!strcmp(name,"structure-intersection-cardinality"))return count_cardinality(s,SC_INTER,SC_INTER_ROW,target);
 if(strstr(name,"map-bridgeless"))return table_bridgeless(s,!strncmp(name,"indexed-",8),target);
 if(strstr(name,"table-cycles"))return table_cycle_bijections(s,!strncmp(name,"indexed-",8),strstr(name,"node-")?2:1,target);
 if(strstr(name,"map-plain-connected"))return table_plain_connected(s,!strncmp(name,"indexed-",8),target);
 if(!strcmp(name,"structure-occurrence-membership"))return occurrence_membership(s,target);
 if(!strcmp(name,"structure-cycle-bijection")||!strcmp(name,"indexed-cycle-bijection"))return cycle_bijection(s,!strncmp(name,"indexed-",8),target);
 if(!strcmp(name,"indexed-cycle-enumeration"))return indexed_enumeration(s,target);
 if(!strcmp(name,"indexed-orbit-head-position"))return indexed_head(s,target,true);
 if(!strcmp(name,"indexed-cycle-invariant"))return indexed_cycle_invariant(s,target);
 if(!strcmp(name,"structure-cycle-orbit-image"))return cycle_image(s,target);
 if(strstr(name,"map-planar"))return map_planarity(s,!strncmp(name,"indexed-",8),target);
 if(strstr(name,"orbit-count"))return head_count(s,!strncmp(name,"indexed-",8),strstr(name,"node-")?2:strstr(name,"face-")?1:0,target);
 if(!strcmp(name,"indexed-orbit-head"))return indexed_head(s,target,false);
 if(!strcmp(name,"structure-cycle-member-orbit"))return cycle_member(s,target);
 if(!strcmp(name,"structure-cycle-index-orbit"))return cycle_index(s,target);
 if(strstr(name,"head-cardinality")||!strcmp(name,"structure-occurrence-cardinality")){
  unsigned count=SC_COUNT,row=SC_COUNT_ROW;
  if(strstr(name,"node-head")){count=SC_NODE_HEAD_COUNT;row=SC_NODE_HEAD_ROW;}
  if(strstr(name,"face-head")){count=SC_FACE_HEAD_COUNT;row=SC_FACE_HEAD_ROW;}
  if(strstr(name,"edge-head")){count=SC_EDGE_HEAD_COUNT;row=SC_EDGE_HEAD_ROW;}
  return count_cardinality(s,count,row,target);
 }
 if(strcmp(name,"map-from-functions")){
  (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("map-from-functions"));
  (void)require_list_theorem(s,list_challenge("natural-and-fold-round"));
  (void)require_list_theorem(s,list_challenge("natural-and-fold-round-map"));
  (void)require_list_theorem(s,list_challenge("to-list-valid"));
  (void)require_list_theorem(s,list_challenge("list-length-natural"));
  (void)cardinal_natural_value(s,X);
  bool indexed=!strncmp(name,"indexed-",8),connected=strstr(name,"connected")!=NULL;
  if(!indexed)(void)cycle_meaning(s);
  if(connected){
   (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(indexed?"indexed-structure-map-valid":"structure-map-valid"));
   (void)require_four_color_finitary_theorem(s,four_color_finitary_challenge("component-ranked-cover"));
  }
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-member"));
  FolOperator ops[]={{require_finite(s),0,1},{require_natural(s),0,1},{require_cardinality(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{four_color_structure_require(s,SC_AT),0,2},{four_color_structure_require(s,SC_LT),0,2},{require_natural_recursion(s),2,2}};
  FolFold folds[9];fol_operators_begin(folds,9,ops);
  Theorem result=connected?table_connected(s,indexed,target):table_valid(s,indexed,target);
  fol_operators_end(folds,9);return result;
 }
 (void)require_cardinal_theorem(s,cardinal_challenge("finite-injective-endomorphism"));
 FolOperator ops[]={{require_finite(s),0,1},{require_is_finite_map(s),0,1}};
 FolFold folds[2];fol_operators_begin(folds,2,ops);
 Theorem result=system_valid(s,target);fol_operators_end(folds,2);return result;
}

static Theorem complement_member(Symbol d,Symbol c,Symbol x){
 Symbol body=unary(boolean.Not,set_in(context.Bvar0,ctx_lift(c)));
 Theorem t=set_select_membership(x,d,body);
 return kernel_chain(t,proof_congruence(boolean.And,proof_refl(set_in(x,d)),fol_evaluate(x,body)));
}
static Theorem closed_step(DefinitionState*s,Symbol map,Symbol carrier,Symbol point,unsigned i,Theorem closed,Theorem member){
 Symbol op=require_closed_under(s),fn[]={unary(require_map_edge(s),map),unary(require_map_node(s),map),unary(require_map_face(s),map)};
 Theorem parts=fol_rewrite(closed,opened(require_map_closed(s),map,carrier));
 Theorem one=i==0?logic_and_left(parts):i==1?logic_and_left(logic_and_right(parts)):logic_and_right(logic_and_right(parts));
 one=fol_rewrite(one,opened(op,carrier,fn[i]));
 return use(fol_all_eliminate(one,point),member);
}
Theorem four_color_component_ranked_cover(DefinitionState*s,Symbol target){
 const char*deps[]={"component-self","component-subset","component-closed","component-closed-complement"};
 for(unsigned i=0;i<4;++i)(void)require_four_color_finitary_theorem(s,four_color_finitary_challenge(deps[i]));
 (void)set_theory_rank_descent(s,X,Y);
 Symbol darts=require_map_darts(s),at=require_graph_apply(s),component=require_map_component(s),cl=require_map_closed(s),sel=require_select(s);
 FolOperator ops[]={{darts,0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{component,0,2},{cl,0,2},{require_closed_under(s),0,2},{at,0,2},{sel,2,2}};
 FolFold folds[9];fol_operators_begin(folds,9,ops);
 Symbol d=unary(darts,X),root=p0(Y),parent=p0(p1(Y)),rank=p1(p1(Y)),c=term(component,X,root),outside=term(sel,d,unary(boolean.Not,set_in(context.Bvar0,ctx_lift(c))));
 ThmBody claim=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=claim.x;
 Theorem rooted=logic_and_left(logic_assume(g)),rows=logic_and_right(logic_assume(g));
 Theorem self=use(truth(g,fact(s,"component-self",X,root)),rooted);
 Theorem subset=truth(g,fact(s,"component-subset",X,root)),closed=truth(g,fact(s,"component-closed",X,root));
 closed=use(truth(g,fact(s,"component-closed-complement",X,c)),bool_implications_conjoin(subset,closed));
 Theorem descent=truth(g,set_theory_rank_descent(s,outside,rank));
 Symbol q=view(get_thm(descent)->y,boolean.Impl).x,x=fol_witness(q,false),h=both(g,set_in(x,outside));
 Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),complement_member(d,c,x));
 Theorem alternatives=use(fol_all_eliminate(logic_weaken(h,rows),x),logic_and_left(parts));
 ThmBody split=view(get_thm(alternatives)->y,boolean.Or);Symbol k=both(h,split.x);
 Theorem is_root=logic_and_right(logic_assume(k));
 Theorem in_component=rewrite(logic_weaken(k,self),logic_eq_argument(sets.In,logic_eq_symmetry(is_root),c,false));
 Symbol goal=view(get_thm(fol_evaluate(x,fol_body(q,false)))->f,boolean.Impl).y;
 Theorem root_case=logic_contradiction(in_component,logic_weaken(k,logic_and_right(parts)),goal);
 k=both(h,split.y);Theorem lower=logic_and_left(logic_and_right(logic_assume(k))),adj=logic_and_right(logic_and_right(logic_assume(k)));
 Symbol px=term(at,parent,x);Theorem cases[3];Symbol alternatives2=get_thm(adj)->y;
 ThmBody a=view(alternatives2,boolean.Or),b=view(a.y,boolean.Or);Symbol equality[]={a.x,b.x,b.y};
 for(unsigned i=0;i<3;++i){
  Symbol local=both(i==0?k:both(k,a.y),equality[i]);
  Theorem next=closed_step(s,X,outside,x,i,logic_weaken(local,closed),logic_extract(local,set_in(x,outside)));
  Theorem eq=logic_and_right(logic_assume(local));
  next=rewrite(next,logic_eq_argument(sets.In,logic_eq_symmetry(eq),outside,false));
  cases[i]=next;
 }
 Theorem tail=logic_or_cases(logic_and_right(logic_assume(both(k,a.y))),cases[1],cases[2]);
 Theorem parent_member=logic_or_cases(adj,cases[0],tail);
 FolFold raw_values;fol_unfold_begin(&raw_values,at);
 Theorem witness=fol_exists_intro(goal,px,bool_implications_conjoin(parent_member,lower));
 fol_fold_end(&raw_values);
 Theorem each=logic_or_cases(alternatives,root_case,witness);
 Theorem all=fol_all_intro(q,logic_curry(each));
 Theorem empty=use(descent,all);
 Symbol z=set_subset_witness(d,c);h=both(g,set_in(z,d));Symbol yes=set_in(z,c),no=unary(boolean.Not,yes),denied=both(h,no);
 Theorem oz=bool_implications_conjoin(logic_extract(denied,set_in(z,d)),logic_and_right(logic_assume(denied)));
 oz=fol_rewrite_reverse(oz,complement_member(d,c,z));
 oz=rewrite(oz,logic_eq_argument(sets.In,logic_weaken(denied,empty),z,true));
 Theorem empty_false=fol_rewrite(oz,set_empty(z));
 Theorem impossible=use(truth(denied,boolean_tautology(term(boolean.Impl,boolean.False,yes),1,&yes)),empty_false);
 Theorem in_c=logic_or_cases(truth(h,proof_symm(bool_or_complement(yes))),logic_and_right(logic_assume(both(h,yes))),impossible);
 Theorem reverse=set_subset_intro(d,c,logic_curry(in_c));
 Theorem result=fol_rewrite(bool_implications_conjoin(subset,reverse),set_extensionality(c,d));
 fol_operators_end(folds,9);return result;
}
