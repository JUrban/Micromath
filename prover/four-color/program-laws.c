#include "internal.h"
#include "definitions/four-color/flips.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/sets/algebra.h"
typedef struct {DefinitionState*s;unsigned kind;} ProgramRequest;

static Theorem chain(Theorem a,Theorem b) {
  Symbol middle=get_thm(a)->f,start=get_thm(b)->out;
  if(middle!=start)a=proof_trans(a,fol_equal(middle,start));
  return proof_trans(a,b);
}
static Theorem exact(Theorem t) {
  t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem build_program_empty(void*data){
 DefinitionState*s=data;Symbol run=require_color_program_run(s),graph=require_function_graph(s);
 Theorem t=opened(run,boolean.False,Y);ThmBody g=view(get_thm(t)->f,graph);
 t=chain(t,proof_congruence(graph,list_equation(s,"list-length-empty",X,Y),proof_refl(g.y)));
 t=chain(t,opened(graph,boolean.False,g.y));ThmBody image=view(get_thm(t)->f,sets.Image);
 return chain(t,set_image_empty(image.y));
}
Theorem four_color_program_empty(DefinitionState*s){
 return lemma_require("four-color.color-program-empty.v1",(ThmBody){term(require_color_program_run(s),boolean.False,Y),boolean.False,X,Y},build_program_empty,s);
}
static Theorem build_program_normalized(void*data){
 DefinitionState*s=data;Symbol run=require_color_program_run(s),state=require_color_program_state(s),
  normal=require_to_list(s),length=require_list_length(s),graph=require_function_graph(s),
  rec=require_natural_recursion(s),nat=require_to_nat(s),at=require_graph_apply(s),
  advance=require_color_program_advance(s),emit=require_color_program_emit(s),b=context.Bvar0;
 Theorem size=list_equation(s,"list-length-normalized",X,Y),norm=list_equation(s,"to-list-idempotent",X,Y);
 FolOperator ops[]={{normal,0,1},{length,0,1},{graph,2,2},{rec,2,2},{nat,0,1},{at,0,2},{advance,0,2},{emit,0,2}};
 FolFold folds[8];fol_operators_begin(folds,8,ops);
 /* Factor the definition through (length, normalized word). The state
  * recursion sees only the word in this pair, so no recursion induction is
  * needed to normalize a run. */
 Symbol word=unary(boolean.P1,b),n=unary(boolean.P0,b),
  step=term(advance,unary(boolean.P1,b),term(at,ctx_lift(ctx_lift(word)),unary(boolean.P0,b))),
  st=term(rec,term(boolean.Pair,ctx_lift(ctx_lift(Y)),unary(nat,b)),step),
  body=term(graph,n,term(emit,st,term(at,ctx_lift(word),b)));
 Theorem result=exact(logic_close(fol_object_congruence(under(boolean.True,proof_congruence(boolean.Pair,size,norm)),body)));
 /* Only run/state are opened here; graph and recursion remain folded. */
 FolFold openrun,openstate;fol_unfold_begin(&openrun,run);fol_unfold_begin(&openstate,state);
 result=chain(fol_equal(term(run,unary(normal,X),Y),get_thm(result)->out),result);
 result=chain(result,fol_equal(get_thm(result)->f,term(run,X,Y)));
 fol_fold_end(&openstate);fol_fold_end(&openrun);fol_operators_end(folds,8);return result;
}
Theorem four_color_program_normalized(DefinitionState*s){
 Symbol normal=require_to_list(s),run=require_color_program_run(s);fol_prove_unary(normal);
 return lemma_require("four-color.program-normalized.v1",(ThmBody){term(run,unary(normal,X),Y),term(run,X,Y),X,Y},build_program_normalized,s);
}
static Theorem arith(DefinitionState*s,const char*name,Symbol a,Symbol b) {
  const DefinitionChallenge*c=arithmetic_challenge(name);
  Theorem t=require_arithmetic_theorem(s,c);Symbol statement=definition_require(s,&c->recipe);
  t=chain(proof_equation(t),opened(statement,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem setlaw(DefinitionState*s,const char*name,Symbol a,Symbol b) {
  const DefinitionChallenge*c=set_theory_challenge(name);
  Theorem t=require_set_theory_theorem(s,c);Symbol statement=definition_require(s,&c->recipe);
  t=chain(proof_equation(t),opened(statement,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem apply(Theorem rule,Theorem fact) {
  rule=proof_equation(rule);
  ThmBody r=view(get_thm(rule)->f,boolean.Impl);
  return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,r.x));
}
static Theorem qchain(Theorem a,Theorem b) {
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  if(x.y!=y.x)a=fol_align_conclusion(a,eq_value(x.x,y.x));
  return logic_eq_transitive(a,b);
}
static Theorem close_eq(Theorem t){return exact(logic_close(t));}
static Theorem equation_at(Symbol k,Symbol predicate) {
  Theorem t=fol_value(k,predicate);Symbol value=get_thm(t)->f;
  t=chain(proof_diagonal_congruence(conditional.RoundBool,t),ite_round_definition(value));
  return chain(t,proof_symm(logic_proposition(value)));
}
static Theorem normal(DefinitionState*s,Symbol n,Theorem number){return apply(arith(s,"to-nat-identity",n,Y),number);}
static Symbol program_state(DefinitionState*s,Symbol word,Symbol p,Symbol n) {
  return term(require_color_program_state(s),term(boolean.Pair,word,p),n);
}
/* State exposure normalizes only the index, leaving the recursor folded. */
static Theorem state_expose(DefinitionState*s,Symbol word,Symbol p,Symbol n,Theorem number) {
  Symbol g=get_thm(number)->x,rec=require_natural_recursion(s);
  Theorem d=opened(require_color_program_state(s),term(boolean.Pair,word,p),n);
  ThmBody call=view(get_thm(d)->f,rec);
  Symbol b=context.Bvar0,body=term(rec,term(boolean.Pair,ctx_lift(p),b),ctx_comp(call.y,ctx_keep(context.Tail)));
  return qchain(under(g,d),fol_object_congruence(normal(s,n,number),body));
}
static Theorem state_zero(DefinitionState*s,Symbol word,Symbol p) {
  Theorem d=state_expose(s,word,p,boolean.False,logic_from_truth(boolean.True,setlaw(s,"nat-zero",X,Y)));
  ThmBody call=view(view(get_thm(d)->y,equality_axioms.Eq).y,require_natural_recursion(s));
  return chain(close_eq(d),exact(setlaw(s,"nat-recursion-zero",p,call.y)));
}
/* natural(n) => state(word,p,succ(n)) = advance(state(word,p,n),at(toList(word),n)). */
static Theorem state_step(DefinitionState*s,Symbol word,Symbol p,Symbol n,Theorem number) {
  Symbol g=get_thm(number)->x,succ=require_successor(s),rec=require_natural_recursion(s);
  Theorem nn=apply(setlaw(s,"nat-successor",n,Y),number);
  Theorem d=state_expose(s,word,p,unary(succ,n),nn);
  ThmBody call=view(view(get_thm(d)->y,equality_axioms.Eq).y,rec);
  Theorem step=apply(setlaw(s,"nat-recursion-successor",term(boolean.Pair,p,n),call.y),number);
  Symbol old=term(rec,term(boolean.Pair,p,n),call.y);
  step=qchain(step,under(g,fol_value(term(boolean.Pair,n,old),call.y)));
  Theorem previous=state_expose(s,word,p,n,number);
  Symbol at=term(require_graph_apply(s),unary(require_to_list(s),word),n);
  Theorem replace=fol_object_congruence(logic_eq_symmetry(previous),term(require_color_program_advance(s),context.Bvar0,ctx_lift(at)));
  return qchain(qchain(d,step),replace);
}
static Theorem normalized_list(DefinitionState*s,Symbol word,Theorem valid) {
  return apply(list_truth(s,"to-list-identity",word,Y),valid);
}
static Theorem state_one(DefinitionState*s,Symbol a,Symbol l,Symbol p) {
  Symbol word=term(require_list_cons(s),a,l),at=require_graph_apply(s),adv=require_color_program_advance(s);
  Theorem d=state_step(s,word,p,boolean.False,logic_from_truth(boolean.True,setlaw(s,"nat-zero",X,Y)));
  Theorem norm=close_eq(normalized_list(s,word,logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",a,l))));
  Theorem head=chain(proof_congruence(at,norm,proof_refl(boolean.False)),list_equation(s,"list-cons-head",a,l));
  Theorem rhs=proof_congruence(adv,state_zero(s,word,p),head);
  return chain(close_eq(d),rhs);
}
static Theorem cons_tail(DefinitionState*s,Symbol a,Symbol l,Symbol k,Theorem member) {
  Symbol word=term(require_list_cons(s),a,l),at=require_graph_apply(s),sn=unary(require_successor(s),k),g=get_thm(member)->x;
  Theorem norm=normalized_list(s,word,logic_from_truth(g,list_truth(s,"list-cons-valid",a,l)));
  Theorem index=fol_object_congruence(norm,term(at,context.Bvar0,ctx_lift(sn)));
  return qchain(index,apply(list_truth(s,"list-cons-tail-value",term(boolean.Pair,a,l),k),member));
}

/* X=(head,tail), Y=(program,count). Prove the shift only through a valid
 * prefix; no assertion is made about graphApply outside its domain. */
static Theorem build_state_cons(void*data) {
  DefinitionState*s=data;Symbol a=boolean.P0,l=boolean.P1,p=unary(boolean.P0,Y),n=unary(boolean.P1,Y),
    len=require_list_length(s),nat=require_natural(s),succ=require_successor(s),st=require_color_program_state(s),
    adv=require_color_program_advance(s),cons=require_list_cons(s),at=require_graph_apply(s),norm=require_to_list(s),
    rec=require_natural_recursion(s),size=unary(len,l),word=term(cons,a,l),next=term(adv,p,a),
    g=both(unary(nat,n),set_subset(n,size));
  const char*snames[]={"nat-zero","nat-member","nat-successor","nat-recursion-zero","nat-recursion-successor"};
  for(unsigned i=0;i<5;++i)(void)setlaw(s,snames[i],X,Y);
  (void)arith(s,"to-nat-identity",X,Y);
  const char*lnames[]={"list-cons-valid","to-list-identity","list-cons-head","list-cons-tail-value","bounded-induction"};
  for(unsigned i=0;i<5;++i)(void)list_truth(s,lnames[i],X,Y);
  FolOperator ops[]={{st,0,2},{adv,0,2},{cons,0,2},{at,0,2},{norm,0,1},{len,0,1},{nat,0,1},{succ,0,1},{require_to_nat(s),0,1},{rec,2,2}};
  FolFold folds[10];fol_operators_begin(folds,10,ops);
  Symbol b=context.Bvar0,predicate=eq_value(program_state(s,ctx_lift(word),ctx_lift(p),unary(succ,b)),
    program_state(s,ctx_lift(l),ctx_lift(next),b));
  Theorem rule=list_truth(s,"bounded-induction",n,predicate);
  ThmBody prem=view(view(get_thm(rule)->f,boolean.Impl).x,boolean.And),rest=view(prem.y,boolean.And);
  Theorem base=chain(state_one(s,a,l,p),proof_symm(state_zero(s,l,next)));
  Symbol q=rest.y,k=fol_witness(q,false),member=set_in(k,n),h=both(g,member);
  Theorem step_at=fol_evaluate(k,view(q,quantifiers.AllImpl).y);
  ThmBody edge=view(get_thm(step_at)->f,boolean.Impl);
  Symbol local=both(h,edge.x);
  Theorem nk=apply(setlaw(s,"nat-member",n,k),bool_implications_conjoin(logic_extract(local,unary(nat,n)),logic_extract(local,member)));
  Theorem bound=apply(set_subset_eliminate(k,n,size),logic_extract(local,set_subset(n,size)));
  bound=logic_apply(bound,logic_extract(local,member));
  Theorem hypothesis=logic_extract(local,edge.x);
  /* Evaluation of the bounded-induction body leaves rounded eq propositions. */
  hypothesis=fol_align_conclusion(hypothesis,eq_value(program_state(s,word,p,unary(succ,k)),program_state(s,l,next,k)));
  Theorem sk=apply(setlaw(s,"nat-successor",k,Y),nk);
  Theorem left=state_step(s,word,p,unary(succ,k),sk);
  Symbol previous=program_state(s,word,p,unary(succ,k));
  Theorem tail=cons_tail(s,a,l,k,bound);
  left=qchain(left,fol_object_congruence(tail,term(adv,ctx_lift(previous),context.Bvar0)));
  Symbol letter=term(at,unary(norm,l),k);
  left=qchain(left,fol_object_congruence(hypothesis,term(adv,context.Bvar0,ctx_lift(letter))));
  left=qchain(left,logic_eq_symmetry(state_step(s,l,next,k,nk)));
  left=fol_align_conclusion(left,edge.y);
  Theorem steps=fol_all_intro(q,logic_curry(logic_curry(left)));
  Theorem facts=bool_implications_conjoin(logic_extract(g,unary(nat,n)),
    bool_implications_conjoin(fol_align_conclusion(fol_rewrite_reverse(under(g,base),equation_at(boolean.False,predicate)),rest.x),steps));
  Theorem result=apply(rule,facts);
  result=fol_rewrite(result,equation_at(n,predicate));
  Symbol desired=eq_value(program_state(s,word,p,unary(succ,n)),program_state(s,l,next,n));
  result=fol_align_conclusion(result,desired);
  fol_operators_end(folds,10);return proof_equation(result);
}
Theorem four_color_program_state_cons(DefinitionState*s) {
  Symbol a=boolean.P0,l=boolean.P1,p=unary(boolean.P0,Y),n=unary(boolean.P1,Y),
    word=term(require_list_cons(s),a,l),next=term(require_color_program_advance(s),p,a),
    g=both(unary(require_natural(s),n),set_subset(n,unary(require_list_length(s),l))),
    conclusion=eq_value(program_state(s,word,p,unary(require_successor(s),n)),program_state(s,l,next,n));
  Symbol formula=term(boolean.Impl,g,conclusion);
  return lemma_require("four-color.program-state-cons.v1",(ThmBody){boolean.True,formula,X,Y},build_state_cons,s);
}

static Theorem run_property(DefinitionState*,bool,Symbol,Symbol);
static Theorem build_run_property(void*data) {
  ProgramRequest*r=data;DefinitionState*s=r->s;
  Symbol run=require_color_program_run(s),len=require_list_length(s),nat=require_natural(s),
    graph=require_function_graph(s),norm=require_to_list(s),word=term(run,X,Y);
  Theorem d=opened(run,X,Y);ThmBody call=view(get_thm(d)->f,graph);
  Theorem domain=fun_graph_domain(s,call.x,call.y);
  if(!r->kind){
    Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
    FolFold folded;fol_fold_begin(&folded,nat);
    Theorem changed=fol_object_congruence(logic_eq_symmetry(logic_from_truth(boolean.True,domain)),unary(nat,context.Bvar0));
    number=fol_eq_rewrite_bounded(number,changed,NULL);
    Theorem function=logic_from_truth(boolean.True,fun_graph_function(s,call.x,call.y));
    Theorem valid=list_from_function(s,get_thm(d)->f,function,number);
    Theorem result=logic_close(fol_rewrite_reverse(valid,proof_diagonal_congruence(require_is_list(s),d)));
    fol_fold_end(&folded);return result;
  }
  Theorem valid=logic_from_truth(boolean.True,run_property(s,false,X,Y));
  Theorem normalized=close_eq(normalized_list(s,word,valid));
  Theorem t=opened(len,word,word);
  t=chain(t,proof_diagonal_congruence(require_function_domain(s),chain(normalized,d)));
  t=chain(t,exact(domain));
  t=chain(t,fol_equal(get_thm(t)->f,unary(len,X)));
  (void)norm;return t;
}
static Theorem run_property(DefinitionState*s,bool length,Symbol a,Symbol b) {
  Symbol run=require_color_program_run(s),word=term(run,X,Y),lhs=length?unary(require_list_length(s),word):boolean.True,
    rhs=length?unary(require_list_length(s),X):unary(require_is_list(s),word);
  ProgramRequest r={s,length};
  Theorem t=lemma_require(length?"four-color.program-run-length.v1":"four-color.program-run-valid.v1",
    (ThmBody){lhs,rhs,X,Y},build_run_property,&r);
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem run_value(DefinitionState*s,Symbol word,Symbol p,Symbol k,Theorem member) {
  Symbol g=get_thm(member)->x,at=require_graph_apply(s),run=require_color_program_run(s);
  Theorem d=opened(run,word,p);ThmBody call=view(get_thm(d)->f,require_function_graph(s));
  Theorem value=bool_implication_transitive(fol_align_conclusion(member,set_in(k,call.x)),fun_graph_value(s,call.x,call.y,k));
  value=qchain(value,under(g,fol_value(k,call.y)));
  Theorem start=chain(proof_congruence(at,d,proof_refl(k)),opened(at,get_thm(d)->f,k));
  return qchain(under(g,start),value);
}
static Theorem natural_ordinal(DefinitionState*s,Symbol n,Theorem number) {
  return logic_and_left(fol_rewrite(number,opened(require_natural(s),n,n)));
}
static Theorem natural_member_subset(DefinitionState*s,Symbol n,Symbol size,Theorem number,Theorem member) {
  Symbol g=get_thm(member)->x,w=set_subset_witness(n,size),h=both(g,set_in(w,n));
  Theorem ordinal=natural_ordinal(s,size,number);
  Theorem trans=logic_and_left(fol_rewrite(ordinal,opened(require_ordinal(s),size,size)));
  trans=fol_rewrite(trans,opened(definition_symbol(s,"set.IsTransitiveSet"),size,size));
  Theorem at=set_theory_transitive_member(size,n,w,logic_weaken(h,trans),logic_weaken(h,member),logic_extract(h,set_in(w,n)));
  return set_subset_intro(n,size,logic_curry(at));
}
typedef struct {DefinitionState*s;Symbol a,l,p,word,next,tail,left,right,size;Theorem word_length,tail_length,left_length,tail_valid;} ConsValues;
static Theorem natural_successor(DefinitionState*s,Symbol n,Theorem number) {
  return qchain(under(get_thm(number)->x,opened(require_natural_successor(s),n,n)),
    fol_object_congruence(normal(s,n,number),unary(require_successor(s),context.Bvar0)));
}
static Theorem cons_values(Symbol k,Symbol guard,void*data) {
  ConsValues*c=data;DefinitionState*s=c->s;
  Symbol at=require_graph_apply(s),norm=require_to_list(s),len=require_list_length(s),succ=require_successor(s),emit=require_color_program_emit(s);
  Theorem member=logic_extract(guard,set_in(k,unary(len,c->left)));
  member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(k),run_property(s,true,c->word,c->p)));
  Theorem nk=apply(setlaw(s,"nat-member",unary(len,c->word),k),bool_implications_conjoin(
    logic_from_truth(guard,list_truth(s,"list-length-natural",c->word,Y)),member));
  Theorem cases=apply(setlaw(s,"nat-cases",k,Y),nk);ThmBody choices=view(get_thm(cases)->y,boolean.Or);
  Theorem branches[2];
  for(unsigned side=0;side<2;++side){
    Symbol g=both(guard,side?choices.y:choices.x);Theorem index;
    Symbol j=boolean.False;
    Theorem natural=0;
    if(!side)index=logic_extract(g,choices.x);
    else {
      j=fol_witness(choices.y,true);Theorem parts=fol_exists_eliminate(logic_extract(g,choices.y));
      natural=logic_and_left(parts);index=logic_and_right(parts);
    }
    Symbol i=side?unary(succ,j):boolean.False;
    Theorem bound=fol_eq_rewrite_bounded(logic_weaken(g,member),fol_object_congruence(index,set_in(context.Bvar0,ctx_lift(unary(len,c->word)))),NULL);
    Theorem left=fol_object_congruence(index,term(at,ctx_lift(c->left),context.Bvar0));
    left=qchain(left,run_value(s,c->word,c->p,i,bound));
    Theorem right;
    if(!side){
      Theorem wn=close_eq(normalized_list(s,c->word,logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",c->a,c->l))));
      Theorem head=chain(proof_congruence(at,wn,proof_refl(boolean.False)),list_equation(s,"list-cons-head",c->a,c->l));
      left=qchain(left,under(g,proof_congruence(emit,state_zero(s,c->word,c->p),head)));
      right=under(g,list_equation(s,"list-cons-head",term(emit,c->p,c->a),c->tail));
    }else {
      bound=fol_rewrite(bound,proof_congruence(sets.In,proof_refl(i),c->word_length));
      Theorem size_nat=logic_from_truth(g,list_truth(s,"list-length-natural",c->l,Y));
      Theorem order=apply(setlaw(s,"ordinal-successor-comparison",j,c->size),bool_implications_conjoin(
        natural_ordinal(s,j,natural),natural_ordinal(s,c->size,size_nat)));
      Theorem in_tail=fol_eq_rewrite_bounded(bound,order,NULL);
      Theorem subset=natural_member_subset(s,j,c->size,size_nat,in_tail);
      Theorem shift=proof_equation(proof_template_instantiate(four_color_program_state_cons(s),term(boolean.Pair,c->a,c->l),term(boolean.Pair,c->p,j)));
      shift=apply(shift,bool_implications_conjoin(natural,subset));
      Symbol oldletter=term(at,unary(norm,c->word),i),newstate=program_state(s,c->l,c->next,j);
      left=qchain(left,fol_object_congruence(shift,term(emit,context.Bvar0,ctx_lift(oldletter))));
      left=qchain(left,fol_object_congruence(cons_tail(s,c->a,c->l,j,in_tail),term(emit,ctx_lift(newstate),context.Bvar0)));
      left=qchain(left,logic_eq_symmetry(run_value(s,c->l,c->next,j,in_tail)));
      Theorem bt=fol_rewrite_reverse(in_tail,proof_congruence(sets.In,proof_refl(j),c->tail_length));
      right=apply(list_truth(s,"list-cons-tail-value",term(boolean.Pair,term(emit,c->p,c->a),c->tail),j),bt);
      Theorem nt=normalized_list(s,c->tail,logic_weaken(g,c->tail_valid));
      right=qchain(right,fol_object_congruence(nt,term(at,context.Bvar0,ctx_lift(j))));
    }
    Theorem start=fol_object_congruence(index,term(at,ctx_lift(c->right),context.Bvar0));
    right=qchain(start,right);
    branches[side]=qchain(left,logic_eq_symmetry(right));
  }
  return logic_or_cases(cases,branches[0],branches[1]);
}
static Theorem build_program_cons(void*data) {
  DefinitionState*s=data;Symbol cons=require_list_cons(s),run=require_color_program_run(s),len=require_list_length(s),
    adv=require_color_program_advance(s),emit=require_color_program_emit(s);
  ConsValues c={.s=s,.a=boolean.P0,.l=boolean.P1,.p=Y};
  c.word=term(cons,c.a,c.l);c.next=term(adv,c.p,c.a);c.tail=term(run,c.l,c.next);
  c.left=term(run,c.word,c.p);c.right=term(cons,term(emit,c.p,c.a),c.tail);c.size=unary(len,c.l);
  (void)four_color_program_state_cons(s);
  Theorem va=logic_from_truth(boolean.True,run_property(s,false,c.word,c.p));
  c.tail_valid=logic_from_truth(boolean.True,run_property(s,false,c.l,c.next));
  c.tail_length=run_property(s,true,c.l,c.next);
  Theorem vb=logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",term(emit,c.p,c.a),c.tail));
  const char*deps[]={"nat-cases","ordinal-successor-comparison"};
  for(unsigned i=0;i<2;++i)(void)setlaw(s,deps[i],X,Y);
  (void)fun_graph_value(s,X,Y,X);(void)fun_extensionality(X,Y);
  (void)list_equation(s,"list-cons-length",X,Y);
  /* Prepare validity unpacking before imposing expression boundaries. */
  (void)list_function(s,c.left,va);(void)list_function(s,c.right,vb);
  FolOperator ops[]={{run,0,2},{require_color_program_state(s),0,2},{adv,0,2},{emit,0,2},{cons,0,2},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{len,0,1},{require_natural(s),0,1},
    {require_successor(s),0,1},{require_to_nat(s),0,1},{require_natural_successor(s),0,1},{require_natural_recursion(s),2,2}};
  FolFold folds[13];fol_operators_begin(folds,13,ops);
  va=logic_from_truth(boolean.True,run_property(s,false,c.word,c.p));
  c.tail_valid=logic_from_truth(boolean.True,run_property(s,false,c.l,c.next));
  c.tail_length=run_property(s,true,c.l,c.next);
  vb=logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",term(emit,c.p,c.a),c.tail));
  Theorem succ=close_eq(natural_successor(s,c.size,logic_from_truth(boolean.True,list_truth(s,"list-length-natural",c.l,Y))));
  c.word_length=chain(list_equation(s,"list-cons-length",c.a,c.l),succ);
  c.left_length=chain(run_property(s,true,c.word,c.p),c.word_length);
  Theorem rightlen=chain(list_equation(s,"list-cons-length",term(emit,c.p,c.a),c.tail),
    proof_diagonal_congruence(require_natural_successor(s),c.tail_length));
  rightlen=chain(rightlen,succ);
  Theorem same=under(boolean.True,chain(c.left_length,proof_symm(rightlen)));
  Theorem result=list_extensionality(s,c.left,c.right,va,vb,same,cons_values,&c);
  fol_operators_end(folds,13);return close_eq(result);
}
Theorem four_color_program_cons(DefinitionState*s) {
  Symbol cons=require_list_cons(s),run=require_color_program_run(s),a=boolean.P0,l=boolean.P1,
    word=term(cons,a,l),next=term(require_color_program_advance(s),Y,a),
    lhs=term(run,word,Y),rhs=term(cons,term(require_color_program_emit(s),Y,a),term(run,l,next));
  return lemma_require("four-color.program-run-cons.v1",(ThmBody){lhs,rhs,X,Y},build_program_cons,s);
}
/* Only nonzeroness is needed, not the scan compiler's complete equality table
 * or its list-transition preparation. */
static Theorem successor_nonzero(DefinitionState*s,Symbol a) {
  const DefinitionChallenge*c=set_theory_challenge("successor-nonzero");
  Theorem t=require_set_theory_theorem(s,c);Symbol statement=definition_require(s,&c->recipe);
  t=chain(proof_equation(t),opened(statement,X,Y));
  t=proof_equation(proof_template_instantiate(t,a,Y));
  Symbol proposition=view(get_thm(t)->f,boolean.Not).x;
  t=chain(proof_diagonal_congruence(boolean.Not,t),
    proof_equation_symm(proof_instantiate(boolean.involution,proposition,proposition)));
  return proof_symm(chain(proof_symm(bool_evaluate(unary(boolean.Not,boolean.True))),t));
}

/* Map the four selected rows, then collapse the ite tree. The default row
 * copies arbitrary data, not just the fourth color. */
static Theorem identity_action(DefinitionState*s,bool advance) {
  Symbol p=four_color_identity_program(s),entry=require_color_program_entry(s),
    op=advance?require_color_program_advance(s):require_color_program_emit(s),
    head=unary(boolean.P0,X),flag=unary(boolean.P0,unary(boolean.P1,X)),
    action=advance?flag:ite(eq_value(head,boolean.False),Y,head),rows[4],c[4];
  c[0]=boolean.True;c[1]=unary(require_successor(s),c[0]);
  c[2]=unary(require_successor(s),c[1]);c[3]=boolean.False;
  for(unsigned i=0;i<4;++i){
    rows[i]=term(boolean.Pair,c[i],term(boolean.Pair,boolean.True,boolean.False));}
  Theorem leaves[4];
  for(unsigned i=0;i<4;++i){
    if(advance)leaves[i]=fol_equal(term(action,rows[i],X),boolean.True);
    else {
      Theorem zero=i==3?proof_symm(proof_equation(eq_reflexive(boolean.False))):successor_nonzero(s,i?c[i-1]:boolean.False);
      if(i==0)zero=chain(proof_symm(proof_congruence(equality_axioms.Eq,
        arithmetic_successor_zero(s),proof_refl(boolean.False))),zero);
      leaves[i]=ite_rewrite(zero,proof_refl(X),proof_refl(c[i]));
      leaves[i]=chain(leaves[i],i==3?ite_true(X,c[i]):ite_false(X,c[i]));
      leaves[i]=chain(fol_equal(term(action,rows[i],X),get_thm(leaves[i])->out),leaves[i]);
    }
  }
  Symbol tail=rows[3];Theorem t=leaves[3];
  for(unsigned i=3;i--;){
    Symbol cond=eq_value(X,c[i]);
    Theorem step=fol_ite_argument(action,cond,rows[i],tail,X,false);
    step=chain(step,ite_rewrite(proof_refl(cond),leaves[i],t));
    if(advance)step=chain(step,ite_diagonal(cond,boolean.True));
    else {
      step=chain(step,ite_rewrite(eq_symmetric_values(X,c[i]),proof_refl(c[i]),proof_refl(X)));
      step=chain(step,eq_select(c[i],X));
    }
    tail=ite(cond,rows[i],tail);t=step;
  }
  Theorem e=opened(entry,p,X);
  t=chain(proof_congruence(action,e,proof_refl(X)),t);
  if(advance){
    Theorem d=opened(op,p,X);ThmBody branches=view(view(get_thm(d)->f,conditional.Ite).y,boolean.Pair);
    Theorem select=ite_rewrite(t,proof_refl(p),proof_refl(branches.y));
    t=chain(chain(d,select),ite_true(p,branches.y));
  }else t=chain(opened(op,p,X),t);
  return t;
}

static Theorem state_identity(DefinitionState*s) {
  Symbol p=four_color_identity_program(s),st=require_color_program_state(s),
    adv=require_color_program_advance(s),rec=require_natural_recursion(s);
  Theorem advance=four_color_program_identity(s,1);
  Theorem d=opened(st,term(boolean.Pair,X,p),Y);
  ThmBody call=view(get_thm(d)->f,rec);
  Theorem rule=arith(s,"nat-recursion-fixed-point",term(boolean.Pair,p,Y),call.y);
  ThmBody implication=view(get_thm(rule)->f,boolean.Impl);
  Symbol q=implication.x,k=fol_witness(q,false);
  FolFold folded;fol_fold_begin(&folded,adv);
  Theorem row=fol_value(term(boolean.Pair,k,p),call.y);
  ThmBody action=view(get_thm(row)->f,adv);
  row=chain(row,proof_equation(proof_template_instantiate(advance,action.y,Y)));
  Theorem all=fol_all_intro(q,under(boolean.True,row));
  Theorem result=logic_apply(logic_from_truth(boolean.True,rule),all);
  fol_fold_end(&folded);
  return chain(d,exact(logic_close(result)));
}

static Theorem identity_run(DefinitionState*s) {
  Symbol run=require_color_program_run(s),st=require_color_program_state(s),
    emit=require_color_program_emit(s),graph=require_function_graph(s),
    norm=require_to_list(s),at=require_graph_apply(s),len=require_list_length(s),
    p=four_color_identity_program(s),target=unary(norm,X),n=unary(len,X);
  Theorem state=state_identity(s),em=four_color_program_identity(s,0);
  Theorem valid=list_truth(s,"to-list-valid",X,Y);
  Theorem fb=list_function(s,target,logic_from_truth(boolean.True,valid));
  /* Prepare graph laws before installing the abstraction boundaries. */
  (void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);
  (void)fun_graph_value(s,X,Y,X);(void)fun_extensionality(X,Y);
  FolOperator ops[]={{run,0,2},{st,0,2},{emit,0,2},{graph,2,2},{norm,0,1},{at,0,2},{len,0,1}};
  FolFold folds[7];fol_operators_begin(folds,7,ops);
  Theorem d=opened(run,X,p);ThmBody call=view(get_thm(d)->f,graph),body=view(call.y,emit);
  Theorem value=proof_equation(proof_template_instantiate(state,ctx_lift(X),context.Bvar0));
  value=chain(fol_equal(body.x,get_thm(value)->out),value);
  value=proof_congruence(emit,value,proof_refl(body.y));
  value=chain(value,proof_equation(proof_template_instantiate(em,body.y,Y)));
  d=chain(d,proof_congruence(graph,proof_refl(call.x),value));
  Symbol result=get_thm(d)->f;ThmBody g=view(result,graph);
  Theorem fa=logic_from_truth(boolean.True,fun_graph_function(s,n,g.y));
  Theorem da=fun_graph_domain(s,n,g.y);
  Theorem db=opened(len,X,X);
  db=chain(db,fol_equal(get_thm(db)->f,fun_domain(target)));
  Theorem domains=under(boolean.True,chain(exact(da),db));
  Theorem ext=fun_extensionality(result,target);
  ThmBody guard=view(get_thm(ext)->x,boolean.And),rest=view(guard.y,boolean.And);
  Symbol q=rest.y,k=fol_witness(q,false),h=set_in(k,fun_domain(result));
  Theorem member=fol_rewrite(logic_assume(h),proof_congruence(sets.In,proof_refl(k),exact(da)));
  Theorem v=bool_implication_transitive(member,fun_graph_value(s,n,g.y,k));
  v=logic_eq_transitive(v,under(h,fol_value(k,g.y)));
  FolFold raw;fol_unfold_begin(&raw,at);
  Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(v)));
  fol_fold_end(&raw);
  Theorem premises=bool_implications_conjoin(bool_implications_conjoin(fa,fb),bool_implications_conjoin(domains,all));
  Theorem result_eq=bool_implication_transitive(fol_align_conclusion(premises,get_thm(ext)->x),ext);
  d=chain(d,exact(logic_close(result_eq)));
  fol_operators_end(folds,7);return d;
}

static Theorem build_program_identity(void*data) {
  ProgramRequest*r=data;
  return r->kind<2?identity_action(r->s,r->kind==1):identity_run(r->s);
}
Theorem four_color_program_identity(DefinitionState*s,unsigned kind) {
  theory_require(kind<3,"program identity kind");
  Symbol p=four_color_identity_program(s),op=kind==0?require_color_program_emit(s):
    kind==1?require_color_program_advance(s):require_color_program_run(s);
  Symbol lhs=kind<2?term(op,p,X):term(op,X,p),rhs=kind==0?X:kind==1?p:unary(require_to_list(s),X);
  const char*keys[]={"four-color.program-identity-emit.v1","four-color.program-identity-advance.v1","four-color.program-identity.v1"};
  ProgramRequest r={s,kind};return lemma_require(keys[kind],(ThmBody){lhs,rhs,X,Y},build_program_identity,&r);
}
