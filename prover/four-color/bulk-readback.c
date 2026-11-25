/* Global proofs for the specialized tree interpreters. Generated table
 * certificates consume native constructor/readback equations only. */
#include "internal.h"
#include "structural-laws.h"
#include "prover/core/lemma-store.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/four-color/structure.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/logic/ite-rewrite.h"

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Theorem chain(Theorem a,Theorem b){
 a=proof_equation(a);b=proof_equation(b);ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t){
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(proof_equation(t))));}
static Theorem eqchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
/* Evaluate exactly one algebra branch. Keep the child folds and list/scalar
 * operators named; no traversal of a concrete tree occurs in this module. */
static Theorem branch(DefinitionState*s,unsigned op,unsigned kind,Symbol g,
                      Symbol node,Symbol a,Symbol b,Symbol table,Symbol rhs){
 Symbol f=four_color_bulk_require(s,op),fold=four_color_bulk_fold_require(s);
 Theorem opened_op=opened(f,node,table);ThmBody call=view(get_thm(opened_op)->f,fold);
 Theorem row;
 if(kind){
  row=exact(four_color_bulk_fact(s,kind==1?"bulk-fold-leaf":"bulk-fold-fork",kind==1?a:pair(a,b),call.y));
  row=under(g,row);
 }else{
  row=four_color_bulk_fact(s,"bulk-fold-default",node,call.y);
  ThmBody impl=view(get_thm(row)->f,boolean.Impl);
  ThmBody conditions=view(impl.x,boolean.And);
  Theorem premise=bool_implications_conjoin(logic_extract(g,conditions.x),logic_extract(g,conditions.y));
  row=logic_apply(logic_from_truth(g,row),premise);
 }
 row=eqchain(under(g,opened_op),row);
 ThmBody sides=view(get_thm(row)->y,equality_axioms.Eq),body=view(sides.y,context.Let);
 Theorem eval=fol_value(body.x,body.y);
 FolFold child_view;fol_unfold_begin(&child_view,f);
 eval=chain(eval,fol_equal(get_thm(eval)->f,rhs));
 fol_fold_end(&child_view);
 return eqchain(row,under(g,eval));
}
static size_t folds_begin(DefinitionState*s,FolFold*folds){
 FolOperator ops[]={{require_list_cons(s),0,2},{require_list_concat(s),0,2},
  {require_list_length(s),0,1},{require_is_list(s),0,1},{require_to_nat(s),0,1},
  {require_natural_successor(s),0,1},{four_color_structure_require(s,SC_AT),0,2},
  {four_color_bulk_require(s,BT_LIST),0,1},{four_color_bulk_fold_require(s),2,2}};
 fol_operators_begin(folds,9,ops);return 9;
}
static Theorem list_case(DefinitionState*s,Symbol g,unsigned kind,Symbol node,
 Symbol a,Symbol b,Theorem left,Theorem right,void*data){
 (void)left;(void)right;(void)data;
 Symbol list=four_color_bulk_require(s,BT_LIST),result=boolean.False;Theorem valid;
 if(kind==1){result=term(require_list_cons(s),p1(a),boolean.False);valid=list_truth(s,"list-cons-valid",p1(a),boolean.False);}
 else if(kind==2){result=term(require_list_concat(s),unary(list,a),unary(list,b));valid=list_truth(s,"list-concat-valid",unary(list,a),unary(list,b));}
 else valid=list_truth(s,"list-empty",X,Y);
 Theorem eq=branch(s,BT_LIST,kind,g,node,a,b,boolean.False,result);
 eq=fol_predicate_congruence(eq,unary(require_is_list(s),context.Bvar0));
 return logic_eq_rewrite(logic_from_truth(g,valid),logic_eq_symmetry(eq));
}
Theorem four_color_bulk_list_valid(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 four_color_bulk_fact(s,"bulk-fold-leaf",X,Y);four_color_bulk_fact(s,"bulk-fold-fork",X,Y);
 four_color_bulk_fact(s,"bulk-fold-default",X,Y);
 list_truth(s,"list-cons-valid",X,Y);list_truth(s,"list-concat-valid",X,Y);list_truth(s,"list-empty",X,Y);
 FolFold folds[9];size_t n=folds_begin(s,folds);
 Symbol predicate=unary(require_is_list(s),unary(four_color_bulk_require(s,BT_LIST),context.Bvar0));
 Theorem result=logic_close(four_color_bulk_cases(s,predicate,X,list_case,NULL));
 fol_operators_end(folds,n);return theory_scratch_return(mark,result);
}

static Theorem arithmetic(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=arithmetic_challenge(name);Theorem t=require_arithmetic_theorem(s,c);
 return proof_equation(proof_template_instantiate(chain(t,opened(definition_require(s,&c->recipe),X,Y)),a,b));
}
static Theorem use(Theorem law,Theorem premise){
 ThmBody impl=view(get_thm(proof_equation(law))->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(premise)->x,law),fol_align_conclusion(premise,impl.x));
}
static Theorem zero_normal(DefinitionState*s){
 const DefinitionChallenge*c=set_theory_challenge("nat-zero");
 Theorem zero=chain(require_set_theory_theorem(s,c),opened(definition_require(s,&c->recipe),X,Y));
 return exact(logic_close(use(arithmetic(s,"to-nat-identity",boolean.False,Y),logic_from_truth(boolean.True,zero))));
}
static Theorem mapped(Symbol op,Theorem eq){return fol_object_congruence(eq,unary(op,context.Bvar0));}
static Theorem binary(Symbol op,Theorem a,Theorem b){
 return fol_object_congruence(logic_eq_congruence(boolean.Pair,a,b),term(op,p0(context.Bvar0),p1(context.Bvar0)));
}
static Symbol flag(DefinitionState*s,Symbol node){return p0(unary(four_color_bulk_require(s,BT_RANGE),node));}
static Symbol rounded_flag(DefinitionState*s,Symbol node){return ite_round(flag(s,node));}
static Symbol lo(DefinitionState*s,Symbol node){return p0(p1(unary(four_color_bulk_require(s,BT_RANGE),node)));}
static Symbol hi(DefinitionState*s,Symbol node){return p1(p1(unary(four_color_bulk_require(s,BT_RANGE),node)));}
static Symbol size(DefinitionState*s,Symbol node){return unary(require_list_length(s),unary(four_color_bulk_require(s,BT_LIST),node));}
static Symbol length_eq(DefinitionState*s,Symbol node){return eq_value(hi(s,node),term(require_integer_add(s),lo(s,node),size(s,node)));}
static Theorem range_branch(DefinitionState*s,unsigned kind,Symbol g,Symbol node,Symbol a,Symbol b){
 Symbol rhs;
 if(kind==1)rhs=pair(boolean.True,pair(unary(require_to_nat(s),p0(a)),unary(require_natural_successor(s),p0(a))));
 else if(kind==2)rhs=pair(both(flag(s,a),both(flag(s,b),eq_value(hi(s,a),lo(s,b)))),pair(lo(s,a),hi(s,b)));
 else rhs=pair(boolean.False,pair(boolean.False,boolean.False));
 return branch(s,BT_RANGE,kind,g,node,a,b,boolean.False,rhs);
}
static Theorem range_length_case(DefinitionState*s,Symbol g,unsigned kind,Symbol node,
 Symbol a,Symbol b,Theorem left,Theorem right,void*data){
 (void)data;
 Symbol h=both(g,rounded_flag(s,node)),add=require_integer_add(s),list=four_color_bulk_require(s,BT_LIST),len=require_list_length(s);
 Theorem range=logic_weaken(h,range_branch(s,kind,g,node,a,b));
 Theorem flags=fol_predicate_congruence(range,p0(context.Bvar0)),los=mapped(boolean.P0,mapped(boolean.P1,range)),his=mapped(boolean.P1,mapped(boolean.P1,range));
 Theorem value=logic_eq_rewrite(logic_extract(h,rounded_flag(s,node)),flags),result;
 if(!kind){
  value=fol_align_conclusion(value,boolean.False);
  result=logic_contradiction(value,logic_from_truth(h,proof_refl(boolean.True)),length_eq(s,node));
 }else if(kind==1){
  Symbol n=unary(require_to_nat(s),p0(a)),ns=require_natural_successor(s),cons=require_list_cons(s),ord=require_successor(s);
  Theorem natural=logic_from_truth(h,arithmetic(s,"to-nat-closed",p0(a),Y));
  Theorem step=arithmetic_natural_successor_add(s,natural);
  result=eqchain(his,under(h,opened(ns,p0(a),p0(a))));result=eqchain(result,step);
  Theorem words=logic_weaken(h,branch(s,BT_LIST,kind,g,node,a,b,boolean.False,term(cons,p1(a),boolean.False)));
  Theorem length=eqchain(mapped(len,words),under(h,list_equation(s,"list-cons-length",p1(a),boolean.False)));
  Theorem one=proof_diagonal_congruence(ns,list_equation(s,"list-length-empty",X,Y));
  one=chain(one,opened(ns,boolean.False,boolean.False));
  one=chain(one,proof_diagonal_congruence(ord,zero_normal(s)));
  one=chain(one,arithmetic_successor_zero(s));
  length=eqchain(length,under(h,one));
  los=fol_align_conclusion(los,eq_value(lo(s,node),n));
  result=eqchain(result,logic_eq_symmetry(binary(add,los,length)));
 }else{
  Symbol seam_formula=eq_value(hi(s,a),lo(s,b)),tail=both(flag(s,b),seam_formula);
  Theorem round=ite_round_and(flag(s,a),tail);
  round=chain(round,proof_congruence(boolean.And,proof_refl(rounded_flag(s,a)),ite_round_and(flag(s,b),seam_formula)));
  round=chain(round,proof_congruence(boolean.And,proof_refl(rounded_flag(s,a)),
    proof_congruence(boolean.And,proof_refl(rounded_flag(s,b)),proof_symm(logic_proposition(seam_formula)))));
  value=fol_rewrite(value,round);
  value=fol_align_conclusion(value,both(rounded_flag(s,a),both(rounded_flag(s,b),eq_value(hi(s,a),lo(s,b)))));
  Theorem first=logic_apply(logic_weaken(h,left),logic_and_left(value));
  Theorem second=logic_apply(logic_weaken(h,right),logic_and_left(logic_and_right(value)));
  first=fol_align_conclusion(first,length_eq(s,a));second=fol_align_conclusion(second,length_eq(s,b));
  Theorem seam=logic_eq_symmetry(logic_and_right(logic_and_right(value)));
  seam=eqchain(seam,first);
  result=eqchain(his,second);
  result=eqchain(result,binary(add,seam,under(h,proof_refl(size(s,b)))));
  result=eqchain(result,under(h,exact(arithmetic(s,"int-add-assoc",pair(lo(s,a),size(s,a)),size(s,b)))));
  Symbol cat=require_list_concat(s),ta=unary(list,a),tb=unary(list,b);
  Theorem words=logic_weaken(h,branch(s,BT_LIST,kind,g,node,a,b,boolean.False,term(cat,ta,tb)));
  Theorem length=eqchain(mapped(len,words),under(h,list_equation(s,"list-concat-length",ta,tb)));
  result=eqchain(result,logic_eq_symmetry(binary(add,los,length)));
 }
 result=fol_align_conclusion(result,length_eq(s,node));
 return logic_curry(result);
}
Theorem four_color_bulk_range_length(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 four_color_bulk_fact(s,"bulk-fold-leaf",X,Y);four_color_bulk_fact(s,"bulk-fold-fork",X,Y);four_color_bulk_fact(s,"bulk-fold-default",X,Y);
 list_equation(s,"list-cons-length",X,Y);list_equation(s,"list-concat-length",X,Y);list_equation(s,"list-length-empty",X,Y);
 arithmetic(s,"to-nat-closed",X,Y);zero_normal(s);arithmetic(s,"int-add-assoc",X,Y);
 arithmetic_natural_successor_add(s,logic_assume(unary(require_natural(s),X)));arithmetic_successor_zero(s);
 FolFold base[9];size_t n=folds_begin(s,base);
 FolOperator ops[]={{four_color_bulk_require(s,BT_RANGE),0,1},{require_integer_add(s),0,2},{require_successor(s),0,1},{require_natural(s),0,1}};
 FolFold extra[4];fol_operators_begin(extra,4,ops);
 Symbol predicate=term(boolean.Impl,rounded_flag(s,context.Bvar0),length_eq(s,context.Bvar0));
 Theorem all=four_color_bulk_induct(s,predicate,range_length_case,NULL);
 Theorem result=logic_close(fol_all_eliminate(logic_from_truth(boolean.True,all),X));
 result=chain(result,proof_congruence(boolean.Impl,proof_symm(ite_round_definition(flag(s,X))),proof_refl(length_eq(s,X))));
 const DefinitionChallenge*c=four_color_finitary_challenge("bulk-range-length");
 Symbol expected=get_thm(opened(definition_require(s,&c->recipe),X,Y))->f;
 result=chain(result,fol_equal(get_thm(proof_equation(result))->f,expected));
 fol_operators_end(extra,4);fol_operators_end(base,n);
 return theory_scratch_return(mark,result);
}
/* A cached native boundary access; prepared once, never per leaf. */
static Theorem append_head_build(void*data){
 DefinitionState*s=data;
 Symbol at=four_color_structure_require(s,SC_AT),add=four_color_structure_require(s,SC_ADD),
  cat=require_list_concat(s),cons=require_list_cons(s),len=require_list_length(s),sum=require_integer_add(s),
  pre=p0(X),v=p1(X),tail=term(cons,v,Y),n=unary(len,pre);
 Symbol generic=term(at,term(cat,boolean.P0,boolean.P1),term(add,unary(len,boolean.P0),Y));
 Theorem offset=four_color_structural_law(s,"at-concat-right",generic,term(at,boolean.P1,Y));
 offset=proof_equation(proof_template_instantiate(offset,pair(pre,tail),boolean.False));
 Theorem natural=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",pre,Y));
 Theorem index=use(four_color_add_natural(s,n,boolean.False),natural);
 Theorem value=proof_congruence(sum,proof_refl(n),zero_normal(s));
 value=chain(value,exact(arithmetic(s,"int-add-zero-right",n,Y)));
 Theorem integer=use(arithmetic(s,"int-natural",n,Y),natural);
 value=chain(value,exact(logic_close(use(arithmetic(s,"to-int-identity",n,Y),integer))));
 index=eqchain(index,under(boolean.True,value));
 Theorem reduced=exact(logic_close(index));
 Symbol word=term(cat,pre,tail);
 Theorem result=proof_congruence(at,proof_refl(word),proof_symm(reduced));
 result=chain(result,offset);
 Theorem head=four_color_structural_law(s,"at-head",term(at,term(cons,X,Y),boolean.False),X);
 return chain(result,proof_equation(proof_template_instantiate(head,v,Y)));
}
static Theorem append_head(DefinitionState*s,Symbol pre,Symbol v,Symbol tail){
 Symbol at=four_color_structure_require(s,SC_AT),cat=require_list_concat(s),cons=require_list_cons(s),len=require_list_length(s);
 Symbol lhs=term(at,term(cat,p0(X),term(cons,p1(X),Y)),unary(len,p0(X)));
 Theorem t=lemma_require("lemma.fourcolor.bulk.append-head.v1",(ThmBody){lhs,p1(X),X,Y},append_head_build,s);
 return proof_equation(proof_template_instantiate(t,pair(pre,v),tail));
}
static Theorem index_normal(DefinitionState*s,Symbol word,Symbol key){
 Symbol at=four_color_structure_require(s,SC_AT),norm=require_to_nat(s),n=unary(norm,key);
 Theorem d=opened(at,word,n);ThmBody sel=view(get_thm(d)->f,conditional.Ite),branches=view(sel.y,boolean.Pair),
  condition=view(sel.x,sets.In),value=view(branches.x,require_graph_apply(s));
 Theorem id=exact(arithmetic(s,"to-nat-idempotent",key,Y));
 d=chain(d,ite_rewrite(proof_congruence(sets.In,id,proof_refl(condition.y)),
  proof_congruence(value.f,proof_refl(value.x),id),proof_refl(branches.y)));
 return proof_symm(chain(d,proof_symm(opened(at,word,key))));
}
static Theorem cons_empty(DefinitionState*s,Symbol v){
 Symbol single=unary(require_list_singleton(s),v);
 Theorem t=chain(opened(require_list_cons(s),v,boolean.False),list_equation(s,"list-concat-empty-right",single,Y));
 return chain(t,exact(logic_close(use(list_truth(s,"to-list-identity",single,Y),
  logic_from_truth(boolean.True,list_truth(s,"list-singleton-valid",v,Y))))));
}
static Theorem flags_of_fork(DefinitionState*s,Theorem flags,Symbol a,Symbol b){
 Symbol seam=eq_value(hi(s,a),lo(s,b)),tail=both(flag(s,b),seam);
 Theorem t=ite_round_and(flag(s,a),tail);
 t=chain(t,proof_congruence(boolean.And,proof_refl(rounded_flag(s,a)),ite_round_and(flag(s,b),seam)));
 t=chain(t,proof_congruence(boolean.And,proof_refl(rounded_flag(s,a)),
  proof_congruence(boolean.And,proof_refl(rounded_flag(s,b)),proof_symm(logic_proposition(seam)))));
 return fol_rewrite(flags,t);
}
static Symbol block_table(DefinitionState*s,Symbol node,Symbol pre,Symbol suffix){
 Symbol cat=require_list_concat(s),list=four_color_bulk_require(s,BT_LIST);
 return term(cat,pre,term(cat,unary(list,node),suffix));
}
static Symbol block_all(DefinitionState*s,Symbol node){
 Symbol b=context.Bvar0,n=ctx_lift(node),len=require_list_length(s),cat=require_list_concat(s),
  read=four_color_bulk_require(s,BT_READ),values=four_color_bulk_require(s,BT_VALUES);
 Symbol body=term(boolean.Impl,eq_value(unary(len,p0(b)),ctx_lift(lo(s,node))),
  eq_value(term(read,n,term(cat,p0(b),term(cat,ctx_lift(unary(four_color_bulk_require(s,BT_LIST),node)),p1(b)))),ctx_lift(unary(values,node))));
 return quant_all(body);
}
static Theorem child_read(DefinitionState*s,Theorem all,Symbol node,Symbol pre,Symbol suffix,Theorem offset){
 Theorem t=fol_all_eliminate(all,pair(pre,suffix));
 ThmBody impl=view(get_thm(t)->y,boolean.Impl);
 t=logic_apply(t,fol_align_conclusion(offset,impl.x));
 Symbol rhs=eq_value(term(four_color_bulk_require(s,BT_READ),node,block_table(s,node,pre,suffix)),unary(four_color_bulk_require(s,BT_VALUES),node));
 return fol_align_conclusion(t,rhs);
}
static Theorem readback_case(DefinitionState*s,Symbol g,unsigned kind,Symbol node,
 Symbol a,Symbol b,Theorem left,Theorem right,void*data){
 (void)data;
 Symbol h=both(g,rounded_flag(s,node)),all=block_all(s,node),w=fol_witness(all,false),pre=p0(w),suffix=p1(w),
  bound=eq_value(unary(require_list_length(s),pre),lo(s,node)),j=both(h,bound),
  read=four_color_bulk_require(s,BT_READ),values=four_color_bulk_require(s,BT_VALUES),list=four_color_bulk_require(s,BT_LIST),
  cat=require_list_concat(s),len=require_list_length(s),table=block_table(s,node,pre,suffix);
 Theorem range=logic_weaken(j,range_branch(s,kind,g,node,a,b));
 Theorem los=mapped(boolean.P0,mapped(boolean.P1,range));
 Theorem flags=fol_predicate_congruence(range,p0(context.Bvar0));
 flags=logic_eq_rewrite(logic_extract(j,rounded_flag(s,node)),flags);
 Theorem offset=logic_extract(j,bound),result;
 if(!kind){
  flags=fol_align_conclusion(flags,boolean.False);
  result=logic_contradiction(flags,logic_from_truth(j,proof_refl(boolean.True)),eq_value(term(read,node,table),unary(values,node)));
 }else if(kind==1){
  Symbol v=p1(a),key=p0(a),cons=require_list_cons(s),at=four_color_structure_require(s,SC_AT),normal=unary(require_to_nat(s),key);
  Theorem words=logic_weaken(j,branch(s,BT_LIST,kind,g,node,a,b,boolean.False,term(cons,v,boolean.False)));
  words=eqchain(words,under(j,cons_empty(s,v)));
  words=binary(cat,words,under(j,proof_refl(suffix)));
  words=eqchain(words,under(j,proof_symm(opened(cons,v,suffix))));
  words=binary(cat,under(j,proof_refl(pre)),words);
  result=branch(s,BT_READ,kind,j,node,a,b,table,term(at,table,key));
  result=eqchain(result,binary(at,words,under(j,proof_refl(key))));
  Symbol simplified=term(cat,pre,term(cons,v,suffix));
  result=eqchain(result,under(j,index_normal(s,simplified,key)));
  Theorem index=logic_eq_symmetry(eqchain(offset,los));
  index=fol_align_conclusion(index,eq_value(normal,unary(len,pre)));
  result=eqchain(result,binary(at,under(j,proof_refl(simplified)),index));
  result=eqchain(result,under(j,append_head(s,pre,v,suffix)));
  Theorem value=branch(s,BT_VALUES,kind,j,node,a,b,boolean.False,v);
  result=eqchain(result,logic_eq_symmetry(value));
 }else{
  flags=flags_of_fork(s,flags,a,b);
  Symbol ta=unary(list,a),tb=unary(list,b),right_prefix=term(cat,pre,ta),left_suffix=term(cat,tb,suffix);
  Theorem leftflag=logic_and_left(flags),rightflag=logic_and_left(logic_and_right(flags));
  Theorem leftall=logic_apply(logic_weaken(j,left),leftflag),rightall=logic_apply(logic_weaken(j,right),rightflag);
  Theorem start=eqchain(offset,los);
  start=fol_align_conclusion(start,eq_value(unary(len,pre),lo(s,a)));
  Theorem first=child_read(s,leftall,a,pre,left_suffix,start);
  Theorem length=use(four_color_bulk_fact(s,"bulk-range-length",a,Y),fol_rewrite_reverse(leftflag,ite_round_definition(flag(s,a))));
  Theorem next=under(j,list_equation(s,"list-concat-length",pre,ta));
  next=eqchain(next,binary(require_integer_add(s),start,under(j,proof_refl(size(s,a)))));
  next=eqchain(next,logic_eq_symmetry(length));
  next=eqchain(next,logic_and_right(logic_and_right(flags)));
  next=fol_align_conclusion(next,eq_value(unary(len,right_prefix),lo(s,b)));
  Theorem second=child_read(s,rightall,b,right_prefix,suffix,next);
  Theorem words=logic_weaken(j,branch(s,BT_LIST,kind,g,node,a,b,boolean.False,term(cat,ta,tb)));
  words=binary(cat,words,under(j,proof_refl(suffix)));
  words=eqchain(words,under(j,list_equation(s,"list-concat-assoc",pair(ta,tb),suffix)));
  words=binary(cat,under(j,proof_refl(pre)),words);
  first=eqchain(binary(read,under(j,proof_refl(a)),words),first);
  Theorem rightword=under(j,proof_symm(list_equation(s,"list-concat-assoc",pair(pre,ta),term(cat,tb,suffix))));
  rightword=eqchain(words,rightword);
  second=eqchain(binary(read,under(j,proof_refl(b)),rightword),second);
  result=branch(s,BT_READ,kind,j,node,a,b,table,pair(term(read,a,table),term(read,b,table)));
  result=eqchain(result,logic_eq_congruence(boolean.Pair,first,second));
  Theorem value=branch(s,BT_VALUES,kind,j,node,a,b,boolean.False,pair(unary(values,a),unary(values,b)));
  result=eqchain(result,logic_eq_symmetry(value));
 }
 result=fol_align_conclusion(result,eq_value(term(read,node,table),unary(values,node)));
 Theorem every=fol_all_intro(all,logic_curry(result));
 return logic_curry(every);
}
static void readback_prepare(DefinitionState*s){
 four_color_bulk_fact(s,"bulk-range-length",X,Y);four_color_bulk_fact(s,"bulk-list-valid",X,Y);
 const char*ls[]={"list-concat-assoc","list-concat-empty-left","list-concat-empty-right","to-list-identity","list-singleton-valid"};
 for(size_t i=0;i<sizeof(ls)/sizeof(*ls);++i)list_truth(s,ls[i],X,Y);
 append_head(s,X,Y,X);cons_empty(s,X);arithmetic(s,"to-nat-idempotent",X,Y);
}
static size_t readback_folds(DefinitionState*s,FolFold*folds){
 FolOperator ops[]={{four_color_bulk_require(s,BT_RANGE),0,1},{four_color_bulk_require(s,BT_VALUES),0,1},
  {four_color_bulk_require(s,BT_READ),0,2},{require_integer_add(s),0,2},
  {require_to_list(s),0,1},{require_list_singleton(s),0,1},{require_graph_apply(s),0,2}};
 fol_operators_begin(folds,7,ops);return 7;
}
Theorem four_color_bulk_readback_block(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();readback_prepare(s);
 FolFold base[9],extra[7];size_t nb=folds_begin(s,base),ne=readback_folds(s,extra);
 Symbol predicate=term(boolean.Impl,rounded_flag(s,context.Bvar0),block_all(s,context.Bvar0));
 Theorem all=four_color_bulk_induct(s,predicate,readback_case,NULL);
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,all),X);
 Symbol condition=eq_value(unary(require_list_length(s),p0(Y)),lo(s,X)),g=both(rounded_flag(s,X),condition);
 at=logic_apply(logic_from_truth(g,logic_close(at)),logic_extract(g,rounded_flag(s,X)));
 Theorem result=child_read(s,at,X,p0(Y),p1(Y),logic_extract(g,condition));
 result=proof_equation(result);
 Theorem guard=proof_congruence(boolean.And,proof_symm(ite_round_definition(flag(s,X))),proof_refl(condition));
 result=chain(result,proof_congruence(boolean.Impl,guard,proof_refl(view(get_thm(result)->f,boolean.Impl).y)));
 const DefinitionChallenge*c=four_color_finitary_challenge("bulk-readback-block");
 Symbol expected=get_thm(opened(definition_require(s,&c->recipe),X,Y))->f;
 result=chain(result,fol_equal(get_thm(proof_equation(result))->f,expected));
 fol_operators_end(extra,ne);fol_operators_end(base,nb);
 return theory_scratch_return(mark,result);
}
Theorem four_color_bulk_readback(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 four_color_bulk_fact(s,"bulk-readback-block",X,Y);four_color_bulk_fact(s,"bulk-list-valid",X,Y);
 FolFold base[9],extra[7];size_t nb=folds_begin(s,base),ne=readback_folds(s,extra);
 Symbol valid=unary(four_color_bulk_require(s,BT_VALID),X),g=ite_round(valid),
  read=four_color_bulk_require(s,BT_READ),table=unary(four_color_bulk_require(s,BT_LIST),X),
  value=unary(four_color_bulk_require(s,BT_VALUES),X),seam=eq_value(lo(s,X),boolean.False);
 Theorem def=opened(four_color_bulk_require(s,BT_VALID),X,X);
 Theorem rounding=ite_rewrite(def,proof_refl(boolean.True),proof_refl(boolean.False));
 rounding=chain(rounding,ite_round_and(flag(s,X),seam));
 rounding=chain(rounding,proof_congruence(boolean.And,proof_refl(rounded_flag(s,X)),proof_symm(logic_proposition(seam))));
 Theorem parts=fol_rewrite(logic_assume(g),rounding);
 Theorem offset=eqchain(under(g,list_equation(s,"list-length-empty",X,Y)),logic_eq_symmetry(logic_and_right(parts)));
 Theorem premise=bool_implications_conjoin(fol_rewrite_reverse(logic_and_left(parts),ite_round_definition(flag(s,X))),offset);
 Theorem result=use(four_color_bulk_fact(s,"bulk-readback-block",X,pair(boolean.False,boolean.False)),premise);
 Theorem norm=exact(logic_close(use(list_truth(s,"to-list-identity",table,Y),
  logic_from_truth(boolean.True,four_color_bulk_fact(s,"bulk-list-valid",X,Y)))));
 Theorem word=chain(list_equation(s,"list-concat-empty-right",table,Y),norm);
 word=proof_congruence(require_list_concat(s),proof_refl(boolean.False),word);
 word=chain(word,list_equation(s,"list-concat-empty-left",table,Y));word=chain(word,norm);
 Theorem change=binary(read,under(g,proof_refl(X)),under(g,word));
 result=eqchain(logic_eq_symmetry(change),result);
 result=eq_conditional_select(logic_eq_symmetry(result));
 result=chain(proof_symm(ite_round_condition(valid,value,term(read,X,table))),result);
 result=proof_symm(result);
 fol_operators_end(extra,ne);fol_operators_end(base,nb);
 return theory_scratch_return(mark,result);
}
