#include "internal.h"
#include "bounded-rows.h"
#include "presentation-logic.h"
#include "definitions/four-color/presentation-scope.h"
#include "definitions/four-color/presentation-root.h"
#include "definitions/four-color/contracts.h"
#include "definitions/cardinals.h"
#include "definitions/functions.h"
#include "definitions/four-color/presentation-logic.h"
#include "definitions/four-color/part-map.h"
#include "definitions/four-color/part-split.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/quiz-support.h"
#include "definitions/four-color/spoke.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/lemma-store.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/algebra.h"
#include <string.h>

static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}

static Theorem apply(Theorem law,Theorem input){
  Symbol premise=view(get_thm(law)->y,boolean.Impl).x;
  return logic_apply(law,fol_align_conclusion(input,premise));
}

/* Read a semantic universal at the same ambient map/dart witness. */
static Theorem at(Symbol op,Symbol x,Symbol y,Symbol witness,Theorem law,Theorem valid){
  Theorem rows=fol_rewrite(law,opened(op,x,y));
  return apply(fol_all_eliminate(rows,witness),valid);
}

static Theorem reject(Theorem contradiction,Symbol premise){
  Theorem result=logic_curry(contradiction);
  return fol_rewrite(result,boolean_equation(get_thm(result)->y,unary(boolean.Not,premise),1,&premise));
}

static Theorem cover_rule(Symbol target,Symbol cover,Symbol forced,Symbol success,bool right){
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x;Theorem given=logic_assume(g);
  ThmBody call=view(rule.y,right?forced:success);
  Theorem definition=opened(call.f,call.x,call.y);
  Symbol all=get_thm(definition)->f,w=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);Theorem live=logic_and_right(logic_assume(h));
  Symbol parent=right?p1(X):p0(X),args=right?Y:pair(p1(X),Y),hub=right?p1(p1(Y)):p1(Y);
  Theorem covers=at(cover,parent,args,w,logic_weaken(h,logic_and_left(given)),live);
  ThmBody fitRule=view(get_thm(covers)->y,boolean.Impl);
  Theorem noLeft=at(success,right?p0(Y):p1(X),hub,w,
    logic_weaken(h,right?logic_and_right(logic_and_right(given)):logic_and_left(logic_and_right(given))),live);
  Symbol premise=right?view(row.y,boolean.Impl).x:fitRule.x,local=both(h,premise);
  Theorem input=logic_and_right(logic_assume(local));
  if(right){
    Theorem carry=at(forced,X,hub,w,logic_weaken(h,logic_and_left(logic_and_right(given))),live);
    input=apply(logic_weaken(local,carry),input);
  }
  Theorem alternatives=apply(logic_weaken(local,covers),input);
  ThmBody branches=view(get_thm(alternatives)->y,boolean.Or);
  Symbol l=both(local,branches.x),r=both(local,branches.y);
  Theorem notL=fol_align_conclusion(logic_weaken(l,noLeft),unary(boolean.Not,branches.x));
  Symbol finish=right?view(row.y,boolean.Impl).y:boolean.False;
  Theorem left=logic_contradiction(logic_and_right(logic_assume(l)),notL,finish),other;
  if(right)other=fol_align_conclusion(logic_and_right(logic_assume(r)),finish);
  else{
    Theorem noRight=at(success,p0(Y),hub,w,logic_weaken(h,logic_and_right(logic_and_right(given))),live);
    noRight=fol_align_conclusion(logic_weaken(r,noRight),unary(boolean.Not,branches.y));
    other=logic_contradiction(logic_and_right(logic_assume(r)),noRight,boolean.False);
  }
  Theorem value=logic_or_cases(alternatives,left,other);
  value=right?logic_curry(value):reject(value,premise);
  value=fol_align_conclusion(value,row.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(value)),definition);
}

static Theorem scope_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return logic_from_truth(g,proof_equation(four_color_finitary_fact(s,name,x,y)));
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody aa=*get_thm(a),bb=*get_thm(b);
  if(aa.f!=bb.out)a=proof_trans(a,fol_equal(aa.f,bb.out));
  return proof_trans(a,b);
}
static Theorem exact(Theorem t){
  t=proof_equation(t);ThmBody q=view(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,q.x,q.y));
}
static Theorem rounded_from_meaning(Theorem meaning){
  Theorem result=chain(meaning,logic_proposition(get_thm(meaning)->f));
  return chain(result,proof_congruence(conditional.Ite,proof_symm(meaning),proof_refl(pair(boolean.True,boolean.False))));
}
static Theorem scalar_fact(DefinitionState *s,const char *name,Symbol x,Symbol y,bool arithmetic){
  const DefinitionChallenge *c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem t=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
  t=chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
  return proof_equation(proof_template_instantiate(t,x,y));
}
static Symbol label_body(DefinitionState *s,Symbol info){
  Symbol node=term(four_color_structure_require(s,SC_AT),ctx_lift(p0(info)),
                   unary(require_to_nat(s),context.Bvar0));
  for(unsigned i=0;i<5;++i)node=p1(node);
  return term(four_color_presentation_scope_require(s,PS_SUCCESS),p0(node),ctx_lift(p1(info)));
}

/* One shared conversion to the library's ordinary list conjunction. This is
 * independent of presentation tables and introduces no interpreter semantics. */
static Theorem hypotheses_list_build(void *data){
  DefinitionState *s=data;
  Symbol all=four_color_presentation_scope_require(s,PS_HYP_ALL),row=four_color_presentation_scope_require(s,PS_HYP_ROW),
    good=four_color_presentation_scope_require(s,PS_SUCCESS),prefix=require_natural_and_fold(s),
    fold=require_list_and_fold(s),rec=require_natural_recursion(s),len=require_list_length(s),nat=require_to_nat(s),
    graph=require_graph_apply(s),normal=require_to_list(s),at=four_color_structure_require(s,SC_AT),
    n=unary(len,X),info=pair(X,Y),body=term(row,context.Bvar0,ctx_lift(info)),values=label_body(s,Y);
  (void)list_truth(s,"natural-and-fold-congruence",X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)scalar_fact(s,"to-nat-identity",X,Y,true);
  (void)scalar_fact(s,"nat-member",X,Y,false);
  FolOperator ops[]={{good,0,2},{row,0,2},{len,0,1},{nat,0,1},{graph,0,2},{normal,0,1},{at,0,2}};
  FolFold scopes[9];fol_operators_begin(scopes,7,ops);
  fol_fold_function_data_begin(scopes+7,rec);fol_fold_function_data_begin(scopes+8,prefix);
  Theorem nn=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
  Theorem normalized=apply(logic_from_truth(boolean.True,scalar_fact(s,"to-nat-identity",n,Y,true)),nn);
  Theorem number=exact(logic_close(normalized));
  Theorem native=opened(all,n,info),nf=opened(prefix,n,body);
  ThmBody call=view(get_thm(nf)->f,rec),args=view(call.x,boolean.Pair);
  nf=chain(nf,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(args.x),number),proof_refl(call.y)));
  {FolFold expose;fol_unfold_begin(&expose,row);native=chain(native,proof_symm(nf));fol_fold_end(&expose);}
  Theorem list=opened(fold,X,values);ThmBody listcall=view(get_thm(list)->f,prefix);
  Theorem law=list_truth(s,"natural-and-fold-congruence",n,pair(body,listcall.y));
  Symbol q=view(get_thm(proof_equation(law))->f,boolean.Impl).x,i=fol_witness(q,false);
  ThmBody item=view(get_thm(fol_evaluate(i,fol_body(q,false)))->f,boolean.Impl);
  Symbol h=both(boolean.True,item.x);
  Theorem bound=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(i),number));
  Theorem ni=apply(logic_from_truth(h,scalar_fact(s,"nat-member",n,i,false)),
                    bool_implications_conjoin(logic_weaken(h,nn),bound));
  Theorem access=four_color_bounded_value(s,X,i,ni,bound);
  Theorem equal=fol_object_congruence(access,ctx_let(context.Bvar0,ctx_comp(values,ctx_keep(context.Tail))));
  {FolFold expose;fol_unfold_begin(&expose,row);equal=fol_align_conclusion(equal,item.y);fol_fold_end(&expose);}
  Theorem same=apply(logic_from_truth(boolean.True,law),fol_all_intro(q,logic_curry(equal)));
  native=chain(native,exact(logic_close(same)));native=chain(native,proof_symm(list));
  Symbol expected=term(all,n,info),result=term(fold,X,values);
  native=chain(fol_equal(expected,get_thm(native)->out),native);
  native=chain(native,fol_equal(get_thm(native)->f,result));
  fol_operators_end(scopes,9);return native;
}
static Theorem hypotheses_list(DefinitionState *s,Symbol labels,Symbol info){
  Symbol all=four_color_presentation_scope_require(s,PS_HYP_ALL),len=require_list_length(s),fold=require_list_and_fold(s);
  /* The cache contract must use the canonical unary node even on a cold
   * entry, before the builder's operator scopes prepare arity laws. */
  (void)fol_prove_unary(len);
  Symbol lhs=term(all,unary(len,X),pair(X,Y)),rhs=term(fold,X,label_body(s,Y));
  Theorem law=lemma_require("four-color.presentation-hypotheses-list.v1",(ThmBody){lhs,rhs,X,Y},hypotheses_list_build,s);
  return proof_equation(proof_template_instantiate(law,labels,info));
}
static Theorem hypotheses(DefinitionState *s,const char *name){
  Symbol all=four_color_presentation_scope_require(s,PS_HYP_ALL);
  if(!strcmp(name,"presentation-hypotheses-empty")){
    Theorem d=opened(all,boolean.False,Y);
    return eq_introduce(chain(d,four_color_recursion_at_zero(s,get_thm(d)->f)));
  }
  (void)hypotheses_list(s,X,Y);
  (void)list_equation(s,"list-and-fold-raw-cons",X,Y);
  FolOperator ops[]={{four_color_presentation_scope_require(s,PS_SUCCESS),0,2},
    {require_list_length(s),0,1},{require_to_nat(s),0,1},
    {four_color_structure_require(s,SC_AT),0,2},{all,0,2},{require_list_and_fold(s),2,2}};
  FolFold scopes[6];fol_operators_begin(scopes,6,ops);
  Symbol labels=term(require_list_cons(s),p0(X),p1(X)),values=label_body(s,Y);
  Theorem result=hypotheses_list(s,labels,Y);
  result=chain(result,list_equation(s,"list-and-fold-raw-cons",X,values));
  result=chain(result,proof_congruence(boolean.And,fol_value(p0(X),values),proof_symm(hypotheses_list(s,p1(X),Y))));
  result=eq_introduce(result);fol_operators_end(scopes,6);return result;
}

static Theorem fit_same_box(DefinitionState *s,Symbol fit){
  Symbol same=four_color_local_bound_require(s,LB_BOX_EQ),part=require_part_map_fit(s),
    raw=four_color_parts_require(s,PT_FIT),g=term(same,p0(X),p1(X));
  Theorem lengths=logic_and_left(fol_rewrite(logic_assume(g),opened(same,p0(X),p1(X))));
  Theorem left=opened(fit,p0(X),Y),right=opened(fit,p1(X),Y);
  ThmBody la=view(get_thm(left)->f,part),ra=view(get_thm(right)->f,part);
  left=chain(left,opened(part,la.x,la.y));right=chain(right,opened(part,ra.x,ra.y));
  ThmBody lhs=view(get_thm(left)->f,boolean.And),rhs=view(get_thm(right)->f,boolean.And),
    size=view(lhs.x,equality_axioms.Eq),lf=view(lhs.y,raw);
  Theorem sizeEq=logic_eq_argument(equality_axioms.Eq,lengths,size.y,false);
  sizeEq=fol_align_conclusion(sizeEq,eq_value(lhs.x,rhs.x));
  Theorem fits=apply(scope_law(s,"part-fit-same-box",X,lf.y,g),logic_assume(g));
  Theorem result=logic_eq_congruence(boolean.And,sizeEq,fits);
  return fol_rewrite(result,proof_congruence(equality_axioms.Eq,proof_symm(left),proof_symm(right)));
}
static Theorem fit_round_build(void *data){
  DefinitionState *s=data;Symbol fit=four_color_presentation_scope_require(s,PS_FIT),part=require_part_map_fit(s),raw=four_color_parts_require(s,PT_FIT);
  (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
  Theorem meaning=opened(fit,X,Y);ThmBody call=view(get_thm(meaning)->f,part);
  meaning=chain(meaning,opened(part,call.x,call.y));ThmBody parts=view(get_thm(meaning)->f,boolean.And),rawcall=view(parts.y,raw);
  meaning=chain(meaning,proof_congruence(boolean.And,proof_refl(parts.x),exact(four_color_finitary_fact(s,"part-fit-rows",rawcall.x,rawcall.y))));
  return rounded_from_meaning(meaning);
}
static Theorem fit_round(DefinitionState *s,Symbol box,Symbol info){
  Symbol fit=four_color_presentation_scope_require(s,PS_FIT);
  Theorem law=lemma_require("four-color.presentation-fit-rounded.v1",(ThmBody){fit,ite(fit,boolean.True,boolean.False),X,Y},fit_round_build,s);
  return proof_equation(proof_template_instantiate(law,box,info));
}
static Theorem forced_same_box(DefinitionState *s,Symbol forced){
  Symbol same=four_color_local_bound_require(s,LB_BOX_EQ),g=term(same,p0(X),p1(X));
  Theorem directions[2];
  for(unsigned reverse=0;reverse<2;++reverse){
    Symbol args=reverse?pair(p1(X),p0(X)):X;
    Theorem definition=opened(forced,args,Y);Symbol all=get_thm(definition)->f,w=fol_witness(all,false);
    ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl),rule=view(row.y,boolean.Impl);
    Symbol h=both(g,row.x),local=both(h,rule.x);
    Theorem equal=apply(scope_law(s,"presentation-fit-same-box",X,pair(Y,w),local),logic_extract(local,g));
    if(reverse)equal=logic_eq_symmetry(equal);
    Theorem value=fol_rewrite_reverse(logic_and_right(logic_assume(local)),fit_round(s,reverse?p1(X):p0(X),pair(Y,w)));
    value=fol_align_conclusion(value,view(get_thm(equal)->y,equality_axioms.Eq).x);
    value=logic_eq_rewrite(value,equal);
    value=fol_rewrite(value,fit_round(s,reverse?p0(X):p1(X),pair(Y,w)));
    value=fol_align_conclusion(value,rule.y);
    directions[reverse]=fol_rewrite_reverse(fol_all_intro(all,logic_curry(logic_curry(value))),definition);
  }
  return bool_implications_conjoin(directions[0],directions[1]);
}

static Theorem extract(Theorem given,Symbol item){
  return bool_implication_transitive(given,logic_extract(get_thm(given)->y,item));
}
static Theorem semantic_root(DefinitionState *s,Symbol target,Symbol forced,Symbol success,Symbol obligation){
  Symbol root=four_color_presentation_scope_require(s,PS_DIRECT_ROOT),header=four_color_presentation_scope_require(s,PS_HEADER),
    claim=four_color_presentation_scope_require(s,PS_PROVED_CLAIM),conclusion=four_color_presentation_scope_require(s,PS_CONCLUSION),
    same=four_color_local_bound_require(s,LB_BOX_EQ),hyps=four_color_presentation_scope_require(s,PS_HYP_ALL),len=require_list_length(s);
  FolFold hyp_scope;fol_fold_begin(&hyp_scope,hyps);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=statement.x;
  Theorem given=fol_rewrite(logic_assume(g),opened(root,X,X)),head=logic_and_left(given),proved=logic_and_right(given);
  head=fol_rewrite(head,opened(header,X,X));
  ThmBody pc=view(get_thm(proved)->y,claim);
  proved=fol_rewrite(proved,opened(claim,pc.x,pc.y));
  Theorem out=opened(conclusion,X,X);ThmBody safety=view(get_thm(out)->f,boolean.Impl),goal=view(safety.y,boolean.Impl);
  Symbol h=both(g,safety.x),local=both(h,goal.x);
  proved=apply(logic_weaken(local,proved),logic_extract(local,safety.x));
  ThmBody oc=view(get_thm(proved)->y,obligation);
  Symbol hub=p0(oc.x),base=p0(p1(oc.x)),box=p0(p1(p1(oc.x))),hypothesisBody=p1(p1(p1(oc.x)));
  ThmBody hc=view(hypothesisBody,hyps);Symbol labels=p0(hc.y);
  Theorem empty=extract(head,eq_value(unary(len,labels),boolean.False));
  /* Instantiate the empty conjunction law after rewriting its count. */
  Theorem zero=logic_from_truth(local,proof_equation(four_color_finitary_fact(s,"presentation-hypotheses-empty",X,hc.y)));
  Theorem changed=fol_object_congruence(logic_eq_symmetry(logic_weaken(local,empty)),term(hyps,context.Bvar0,ctx_lift(hc.y)));
  Theorem eqChange=logic_eq_argument(equality_axioms.Eq,changed,boolean.True,false);
  zero=fol_align_conclusion(zero,view(get_thm(eqChange)->y,equality_axioms.Eq).x);
  zero=logic_eq_rewrite(zero,eqChange);
  Theorem hypothesis=logic_eq_rewrite(logic_from_truth(local,proof_refl(boolean.True)),logic_eq_symmetry(zero));
  proved=fol_rewrite(proved,opened(obligation,oc.x,oc.x));proved=apply(proved,hypothesis);
  ThmBody assumed=view(goal.x,forced);Symbol rootBase=p0(assumed.x),decoded=p1(assumed.x);
  Theorem baseSame=extract(head,term(same,base,rootBase)),boxSame=extract(head,term(same,box,decoded));
  Theorem bases=apply(scope_law(s,"presentation-forced-same-box",pair(base,rootBase),hub,local),logic_weaken(local,baseSame));
  Theorem boxes=apply(scope_law(s,"presentation-forced-same-box",pair(box,decoded),hub,local),logic_weaken(local,boxSame));
  Theorem rootToBox=apply(scope_law(s,"presentation-forced-transitive",pair(rootBase,decoded),pair(box,hub),local),
    bool_implications_conjoin(logic_and_right(logic_assume(local)),logic_and_right(boxes)));
  Theorem baseToBox=apply(scope_law(s,"presentation-forced-transitive",pair(base,rootBase),pair(box,hub),local),
    bool_implications_conjoin(logic_and_left(bases),rootToBox));
  Theorem good=apply(proved,baseToBox);
  good=apply(scope_law(s,"presentation-success-pullback",pair(rootBase,box),hub,local),bool_implications_conjoin(rootToBox,good));
  good=fol_align_conclusion(good,goal.y);
  (void)success;
  Theorem result=fol_rewrite_reverse(logic_curry(logic_curry(good)),out);
  fol_fold_end(&hyp_scope);return result;
}

typedef struct {DefinitionState *s;unsigned level;} SafeFold;
static Theorem safe_fold_meaning(DefinitionState *,unsigned,Symbol);
static Symbol safe_operation(DefinitionState *s,unsigned level){
  const unsigned ops[]={GB_SAFE_ALL,HA_SAFE_ALL,PP_SAFE_HUB_ALL};
  theory_require(level<3,"presentation safety fold level");
  return four_color_presentation_scope_require(s,ops[level]);
}
static Symbol safe_row(DefinitionState *s,unsigned level){
  const unsigned ops[]={GB_SAFE_ROW,HA_SAFE_ROW,PP_SAFE_HUB_ROW};
  return four_color_presentation_scope_require(s,ops[level]);
}
static Theorem safe_fold_build(void *data){
  SafeFold *request=data;DefinitionState *s=request->s;unsigned level=request->level;
  Symbol op=safe_operation(s,level),row=safe_row(s,level),len=require_list_length(s),n=unary(len,X);
  (void)list_truth(s,"list-length-natural",X,Y);
  if(level)(void)safe_fold_meaning(s,level-1,X);
  FolOperator ops[]={{len,0,1},{row,0,2}};FolFold scopes[2];fol_operators_begin(scopes,2,ops);
  Theorem round=0;
  if(level){
    Theorem meaning=opened(row,context.Bvar0,ctx_lift(X));
    ThmBody call=view(get_thm(meaning)->f,safe_operation(s,level-1));
    meaning=chain(meaning,safe_fold_meaning(s,level-1,call.y));
    round=chain(rounded_from_meaning(meaning),proof_symm(ite_round_definition(get_thm(meaning)->out)));
  }
  Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
  Theorem result=exact(logic_close(four_color_bounded_row_law_with_round(s,op,row,n,X,number,round)));
  fol_operators_end(scopes,2);return result;
}
static Theorem safe_fold_meaning(DefinitionState *s,unsigned level,Symbol word){
  Symbol len=require_list_length(s);(void)fol_prove_unary(len);
  Symbol op=safe_operation(s,level),row=safe_row(s,level),n=unary(len,X),lhs=term(op,n,X),
    rhs=quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),term(row,context.Bvar0,ctx_lift(X)));
  const char *keys[]={"four-color.match-exclusions-quantified.v1","four-color.hubcap-exclusions-quantified.v1","four-color.presentation-exclusions-quantified.v1"};
  SafeFold request={s,level};Theorem law=lemma_require(keys[level],(ThmBody){lhs,rhs,X,Y},safe_fold_build,&request);
  return proof_equation(proof_template_instantiate(law,word,Y));
}
Theorem four_color_guarded_safe_meaning(DefinitionState *s,Symbol matches){
  return safe_fold_meaning(s,0,matches);
}
Theorem four_color_presentation_root_law(DefinitionState *s,Symbol lhs,Symbol rhs){
  ScratchMark mark=theory_scratch_mark();
  Theorem law=proof_equation(four_color_finitary_fact(s,"presentation-semantic-root",X,Y));
  ThmBody implication=view(get_thm(law)->f,boolean.Impl);Symbol claim=implication.y;
  Symbol conclusion=four_color_presentation_scope_require(s,PS_CONCLUSION);
  Theorem meaning=opened(conclusion,X,Y);ThmBody outer=view(get_thm(meaning)->f,boolean.Impl),safe=view(outer.x,boolean.And);
  ThmBody hub=view(safe.x,safe_operation(s,2)),matches=view(safe.y,safe_operation(s,0));
  Theorem checks=proof_congruence(boolean.And,safe_fold_meaning(s,2,hub.y),safe_fold_meaning(s,0,matches.y));
  meaning=chain(meaning,proof_congruence(boolean.Impl,checks,proof_refl(outer.y)));
  Theorem round=rounded_from_meaning(meaning);
  Theorem eq=eq_symmetric_values(boolean.True,claim);
  eq=chain(eq,proof_congruence(equality_axioms.Eq,round,proof_refl(boolean.True)));
  eq=chain(eq,eq_round_true(claim));eq=chain(eq,proof_symm(round));
  law=proof_as_application(law,boolean.Impl,implication.x,claim);
  Theorem result=proof_symm(eq_conditional_select(fol_rewrite_reverse(law,eq)));
  result=chain(fol_equal(lhs,get_thm(result)->out),result);
  result=chain(result,fol_equal(get_thm(result)->f,rhs));
  return theory_scratch_return(mark,result);
}

static Theorem asymmetric_split(DefinitionState *s,Symbol target,Symbol forced,Symbol success,Symbol obligation){
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,hub=p0(X),base=p0(p1(X)),parent=p0(p1(p1(X))),kids=p1(p1(p1(X))),
    left=p0(kids),right=p0(p1(kids)),leftBase=p1(p1(kids));
  Theorem given=logic_assume(g),covers=logic_and_left(given),rest=logic_and_right(given),
    transfer=logic_and_left(rest),claims=logic_and_right(rest),first=logic_and_left(claims),second=logic_and_right(claims);
  ThmBody goal=view(rule.y,obligation);
  Theorem definition=opened(obligation,goal.x,goal.x);
  ThmBody outer=view(get_thm(definition)->f,boolean.Impl),inner=view(outer.y,boolean.Impl);
  Symbol h=both(g,outer.x),local=both(h,inner.x);
  Theorem hyp=logic_extract(local,outer.x),parentForced=logic_and_right(logic_assume(local));
  Theorem leftForced=apply(logic_weaken(local,transfer),parentForced);
  ThmBody firstCall=view(get_thm(first)->y,obligation);
  first=fol_rewrite(logic_weaken(local,first),opened(obligation,firstCall.x,firstCall.x));
  Theorem leftGood=apply(apply(first,hyp),leftForced);
  Theorem leftBaseGood=apply(scope_law(s,"presentation-success-pullback",pair(leftBase,left),hub,local),
    bool_implications_conjoin(leftForced,leftGood));
  Theorem rightForced=apply(scope_law(s,"presentation-cover-forced-right",pair(base,parent),pair(left,pair(right,hub)),local),
    bool_implications_conjoin(logic_weaken(local,covers),bool_implications_conjoin(parentForced,leftGood)));
  ThmBody secondCall=view(get_thm(second)->y,obligation);
  second=fol_rewrite(logic_weaken(local,second),opened(obligation,secondCall.x,secondCall.x));
  Theorem rightGood=apply(apply(second,bool_implications_conjoin(hyp,leftBaseGood)),rightForced);
  Theorem result=apply(scope_law(s,"presentation-cover-success",pair(parent,left),pair(right,hub),local),
    bool_implications_conjoin(logic_weaken(local,covers),bool_implications_conjoin(leftGood,rightGood)));
  result=fol_align_conclusion(result,inner.y);
  (void)forced;(void)success;
  return fol_rewrite_reverse(logic_curry(logic_curry(result)),definition);
}

#include "presentation-degree-root.inc"
#include "presentation-plain-split.inc"
#include "presentation-typed-split.inc"
#include "presentation-split-step.inc"
#include "presentation-native-split.inc"
#include "presentation-native-dispatch.inc"
#include "presentation-rotation.inc"
#include "presentation-rotation-fit.inc"
#include "presentation-mirror-valid.inc"
#include "presentation-mirror-fit.inc"
#include "presentation-reuse.inc"
#include "presentation-terminals.inc"
#include "presentation-native-step.inc"

Theorem four_color_presentation_logic(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"presentation-degree-root"))
    return theory_scratch_return(mark,presentation_degree_root(s,target));
  if(!strcmp(name,"presentation-valid-same-face"))
    return theory_scratch_return(mark,presentation_valid_same_face(s,target));
  if(!strcmp(name,"presentation-valid-mirror"))
    return theory_scratch_return(mark,presentation_valid_mirror(s,target));
  if(!strcmp(name,"presentation-checked-mirror-fit"))
    return theory_scratch_return(mark,presentation_checked_mirror_fit(s,target));
  if(!strcmp(name,"presentation-fit-subset"))
    return theory_scratch_return(mark,presentation_subset_fit(s,target));
  if(!strcmp(name,"presentation-step-hubcap")||!strcmp(name,"presentation-step-reducibility"))
    return theory_scratch_return(mark,presentation_step_terminal(s,target,!strcmp(name,"presentation-step-hubcap")));
  if(!strcmp(name,"presentation-step-soundness"))
    return theory_scratch_return(mark,presentation_native_step(s,target));
  if(!strcmp(name,"presentation-step-native"))
    return theory_scratch_return(mark,presentation_step_equation(s,target,"presentation-step-soundness"));
  const char *const reuse[]={"presentation-step-label-reuse","presentation-step-local-rotation",
    "presentation-step-local-mirror","presentation-step-closed-rotation","presentation-step-closed-mirror"};
  for(unsigned i=0;i<sizeof reuse/sizeof *reuse;++i)
    if(!strcmp(name,reuse[i]))return theory_scratch_return(mark,presentation_step_reuse(s,target,i+3));
  if(!strcmp(name,"presentation-checked-rotation-fit"))
    return theory_scratch_return(mark,presentation_checked_rotation_fit(s,target));
  if(!strcmp(name,"presentation-hypotheses-same"))
    return theory_scratch_return(mark,presentation_hypotheses_same(s,target));
  if(!strcmp(name,"presentation-step-plain-split")||!strcmp(name,"presentation-step-typed-split"))
    return theory_scratch_return(mark,presentation_step_split(s,target,!strcmp(name,"presentation-step-typed-split")));
  if(!strcmp(name,"presentation-step-plain-native")||!strcmp(name,"presentation-step-typed-native"))
    return theory_scratch_return(mark,presentation_step_equation(s,target,
      !strcmp(name,"presentation-step-typed-native")?"presentation-step-typed-split":"presentation-step-plain-split"));
  if(!strncmp(name,"presentation-hypotheses-",24))
    return theory_scratch_return(mark,hypotheses(s,name));
  if(!strcmp(name,"presentation-typed-part-fit")||!strcmp(name,"presentation-typed-split-fit"))
    return theory_scratch_return(mark,presentation_typed_fit_theorem(s,target,!strcmp(name,"presentation-typed-part-fit")));
  Symbol forced=four_color_presentation_scope_require(s,PS_FORCED),
    success=four_color_presentation_scope_require(s,PS_SUCCESS),
    obligation=four_color_presentation_scope_require(s,PS_OBLIGATION),
    valid=four_color_presentation_scope_require(s,PS_VALID),
    fit=four_color_presentation_scope_require(s,PS_FIT);
  Symbol cover=require_presentation_cover(s);
  bool typed_cover=!strcmp(name,"presentation-typed-split-cover"),typed_force=!strcmp(name,"presentation-typed-split-force");
  if(typed_cover||typed_force){
    (void)four_color_finitary_fact(s,"presentation-typed-split-fit",X,Y);
    (void)four_color_finitary_fact(s,typed_cover?"discharge-typed-split-opposite":"presentation-forced-reflexive",X,Y);
    (void)four_color_finitary_fact(s,"discharge-typed-split-good-round",X,Y);
    (void)fit_round(s,X,Y);
    FolOperator ops[]={{fit,0,2},{valid,0,2},{cover,0,2},{forced,0,2},{require_list_length(s),0,1},
      {require_to_nat(s),0,1},{require_natural_successor(s),0,1},{require_map_degree_prefix(s),0,2},
      {require_map_degree_sector(s),0,2},{four_color_structure_require(s,SC_AT),0,2},
      {four_color_structure_require(s,SC_LT),0,2},{four_color_discharge_require(s,DR_BOX),0,1},
      {four_color_part_split_require(s,TS_GOOD),0,2},{four_color_part_split_require(s,TS_SPLIT),0,2},
      {require_typed_split_opposite(s),0,1}};
    FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
    ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    Theorem result=typed_cover?presentation_typed_split_cover(s,goal,fit,cover):presentation_typed_split_force(s,goal,forced);
    fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
    return theory_scratch_return(mark,result);
  }
  bool plain_fit=!strcmp(name,"presentation-plain-split-fit"),plain_cover=!strcmp(name,"presentation-plain-split-cover"),
    plain_force=!strcmp(name,"presentation-plain-split-force");
  if(plain_fit||plain_cover||plain_force){
    if(plain_fit){
      (void)four_color_finitary_fact(s,"part-fit-split-check",X,Y);
      (void)four_color_finitary_fact(s,"part-fit-split",X,Y);
    }else{
      (void)four_color_finitary_fact(s,"presentation-plain-split-fit",X,Y);
      (void)fit_round(s,X,Y);
    }
    FolOperator ops[]={{fit,0,2},{valid,0,2},{cover,0,2},{forced,0,2},{require_part_map_fit(s),0,2},
      {require_map_degree_observations(s),0,2},{require_to_nat(s),0,1},{require_list_length(s),0,1},
      {four_color_parts_require(s,PT_FIT),0,2},{four_color_parts_require(s,PT_CHECK),0,1},
      {four_color_structure_require(s,SC_AT),0,2},{four_color_structure_require(s,SC_LT),0,2},
      {four_color_structure_require(s,SC_ADD),0,2}};
    FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
    Theorem result=plain_fit?presentation_plain_fit(s,target):plain_cover?presentation_plain_cover(s,target,cover,fit):
      presentation_plain_force(s,target,forced);
    fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
    return theory_scratch_return(mark,result);
  }
  bool split=!strcmp(name,"presentation-asymmetric-split");
  bool same_fit=!strcmp(name,"presentation-fit-same-box"),same_forced=!strcmp(name,"presentation-forced-same-box"),
    root=!strcmp(name,"presentation-semantic-root");
  if(same_fit)(void)four_color_finitary_fact(s,"part-fit-same-box",X,Y);
  if(same_forced){(void)four_color_finitary_fact(s,"presentation-fit-same-box",X,Y);(void)fit_round(s,X,Y);}
  if(root){
    const char *deps[]={"presentation-forced-same-box","presentation-forced-transitive","presentation-success-pullback","presentation-hypotheses-empty"};
    for(unsigned i=0;i<4;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }
  if(split){
    const char *deps[]={"presentation-success-pullback","presentation-cover-forced-right","presentation-cover-success"};
    for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }
  FolOperator ops[]={{forced,0,2},{success,0,2},{obligation,0,1},{valid,0,2},{fit,0,2},{cover,0,2},{require_list_length(s),0,1}};
  size_t fold_count=(same_fit||same_forced||root)?7:6;
  FolFold folds[7];fol_operators_begin(folds,fold_count,ops);
  if(same_fit||same_forced||root){
    Theorem result=same_fit?fit_same_box(s,fit):same_forced?forced_same_box(s,forced):semantic_root(s,target,forced,success,obligation);
    fol_operators_end(folds,fold_count);return theory_scratch_return(mark,result);
  }
  if(split||!strcmp(name,"presentation-cover-success")||!strcmp(name,"presentation-cover-forced-right")){
    Theorem result=split?asymmetric_split(s,target,forced,success,obligation):
      cover_rule(target,cover,forced,success,!strcmp(name,"presentation-cover-forced-right"));
    fol_operators_end(folds,fold_count);
    return theory_scratch_return(mark,result);
  }
  Symbol body=get_thm(opened(target,X,Y))->f;
  bool reflexive=!strcmp(name,"presentation-forced-reflexive"),
    transitive=!strcmp(name,"presentation-forced-transitive"),
    pullback=!strcmp(name,"presentation-success-pullback"),
    weaken=!strcmp(name,"presentation-obligation-weaken");
  ThmBody implication=reflexive?(ThmBody){0}:view(body,boolean.Impl);
  Symbol g=reflexive?boolean.True:implication.x,goal=reflexive?body:implication.y;
  Theorem assumed=logic_assume(g),result;
  if(weaken){
    Theorem guard=logic_and_left(assumed),before=logic_and_right(assumed);
    before=fol_rewrite(before,opened(obligation,X,X));
    ThmBody call=view(goal,obligation);
    Theorem definition=opened(obligation,call.x,call.x);
    ThmBody conclusion=view(get_thm(definition)->f,boolean.Impl);
    Symbol h=both(g,conclusion.x);
    Theorem old=apply(logic_weaken(h,guard),logic_and_right(logic_assume(h)));
    result=apply(logic_weaken(h,before),old);
    result=fol_rewrite_reverse(logic_curry(result),definition);
  }else{
    ThmBody call=view(goal,pullback?success:forced);
    Theorem definition=opened(call.f,call.x,call.y);
    Symbol all=get_thm(definition)->f,w=fol_witness(all,false);
    ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
    Symbol h=both(g,row.x);
    Theorem live=logic_and_right(logic_assume(h)),value;
    if(reflexive){
      ThmBody id=view(row.y,boolean.Impl);
      value=logic_curry(logic_and_right(logic_assume(both(h,id.x))));
    }else if(transitive){
      Theorem first=at(forced,X,p1(Y),w,logic_weaken(h,logic_and_left(assumed)),live);
      Theorem second=at(forced,pair(p1(X),p0(Y)),p1(Y),w,logic_weaken(h,logic_and_right(assumed)),live);
      ThmBody rule=view(row.y,boolean.Impl);Symbol local=both(h,rule.x);
      value=apply(logic_weaken(local,second),apply(logic_weaken(local,first),logic_and_right(logic_assume(local))));
      value=logic_curry(value);
    }else if(pullback){
      Theorem first=at(forced,X,Y,w,logic_weaken(h,logic_and_left(assumed)),live);
      Theorem denied=at(success,p1(X),Y,w,logic_weaken(h,logic_and_right(assumed)),live);
      Symbol premise=view(get_thm(first)->y,boolean.Impl).x,local=both(h,premise);
      Theorem yields=apply(logic_weaken(local,first),logic_and_right(logic_assume(local)));
      Theorem no=fol_align_conclusion(logic_weaken(local,denied),unary(boolean.Not,get_thm(yields)->y));
      Theorem contradiction=logic_contradiction(yields,no,boolean.False);
      value=logic_curry(contradiction);
      value=fol_rewrite(value,boolean_equation(get_thm(value)->y,unary(boolean.Not,premise),1,&premise));
      value=fol_align_conclusion(value,row.y);
    }else{
      theory_require(!strcmp(name,"presentation-forced-from-success"),"presentation logic theorem");
      Theorem denied=at(success,p0(X),Y,w,logic_weaken(h,assumed),live);
      ThmBody rule=view(row.y,boolean.Impl);Symbol local=both(h,rule.x);
      Theorem no=fol_align_conclusion(logic_weaken(local,denied),unary(boolean.Not,rule.x));
      value=logic_curry(logic_contradiction(logic_and_right(logic_assume(local)),no,rule.y));
    }
    value=fol_align_conclusion(value,row.y);
    result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(value)),definition);
  }
  if(reflexive)result=logic_close(result);
  fol_operators_end(folds,fold_count);
  return theory_scratch_return(mark,result);
}
