#include "internal.h"
#include "interpreter-laws.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/four-color/decoded.h"
#include "definitions/functions.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/sets/boolean-support.h"
#include "prover/core/lemma-store.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include <stdio.h>

static Theorem chain(Theorem a,Theorem b) {
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
/* Shared base-case application; recursion preparation belongs to its named
 * library getter, not to each concrete interpreter. */
Theorem four_color_recursion_at_zero(DefinitionState*s,Symbol value) {
  const SetTheoryChallenge*c=set_theory_challenge("nat-recursion-zero");
  Theorem rule=require_set_theory_theorem(s,c);
  Symbol statement=definition_require(s,&c->recipe),rec=require_natural_recursion(s);
  ThmBody call=view(value,rec),args=view(call.x,boolean.Pair);
  theory_require(args.y==boolean.False,"zero recursion count");
  rule=proof_trans(proof_equation(rule),opened(statement,X,Y));
  rule=proof_equation(proof_template_instantiate(rule,args.x,call.y));
  ThmBody eq=view(get_thm(rule)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(rule,equality_axioms.Eq,eq.x,eq.y));
}
Theorem four_color_recursion_at_empty(DefinitionState*s,Symbol value) {
  Symbol rec=require_natural_recursion(s);
  Theorem length=list_equation(s,"list-length-empty",X,Y);
  ThmBody call=view(value,rec),args=view(call.x,boolean.Pair);
  Theorem pair=proof_congruence(boolean.Pair,proof_refl(args.x),length);
  Theorem rewrite=proof_congruence(rec,pair,proof_refl(call.y));
  return proof_trans(rewrite,four_color_recursion_at_zero(s,get_thm(rewrite)->f));
}
static Symbol empty_test(DefinitionState*s,Symbol word) {
  return eq_value(unary(require_list_length(s),word),boolean.False);
}
static Symbol scan_output(DefinitionState*s,Symbol state) {
  Symbol trace=unary(boolean.P0,state),value=unary(boolean.P0,unary(boolean.P0,unary(boolean.P1,state)));
  return both(empty_test(s,trace),value);
}
static Symbol operation(DefinitionState*s,FourColorInterpreter kind,unsigned parameter) {
  switch(kind){
  case FC_INTERPRETER_PATH:return require_diagram_bit_at(s);
  case FC_INTERPRETER_CHECK:return require_diagram_interior_check(s);
  case FC_INTERPRETER_NEIGHBOR:return require_diagram_neighbor_color(s,parameter);
  case FC_INTERPRETER_COLLISION:return require_diagram_boundary_collision(s);
  case FC_INTERPRETER_SEED:return require_diagram_seed_evaluation(s);
  case FC_INTERPRETER_SCAN:return require_diagram_weighted_scan(s);
  case FC_INTERPRETER_COMPATIBILITY:return require_diagram_seed_compatibility(s,parameter);
  case FC_INTERPRETER_OBSERVATION:return require_diagram_observation(s,parameter>>2,parameter&3);
  }
  theory_require(false,"known diagram interpreter");return 0;
}
static Symbol result(DefinitionState*s,FourColorInterpreter kind,unsigned parameter) {
  if(kind==FC_INTERPRETER_PATH)return Y;
  if(kind==FC_INTERPRETER_CHECK)return boolean.True;
  if(kind==FC_INTERPRETER_SCAN)return scan_output(s,Y);
  if(kind==FC_INTERPRETER_COMPATIBILITY)return parameter?boolean.False:empty_test(s,unary(boolean.P1,Y));
  if(kind==FC_INTERPRETER_OBSERVATION)return (parameter&3)?boolean.False:empty_test(s,unary(boolean.P1,unary(boolean.P1,Y)));
  return boolean.False;
}
typedef struct {DefinitionState*s;FourColorInterpreter kind;unsigned parameter;} EmptyRequest;
/* Every weight builder is a function graph on listLength(input). This proof
 * only uses its empty domain, and never expands its row predicate. */
static Theorem empty_weights(DefinitionState*s,Symbol expression) {
  Symbol graph=require_function_graph(s);ThmBody app=*get_thm(theory_node(expression).definition);
  Theorem d=opened(app.f,app.x,app.y);ThmBody call=view(get_thm(d)->f,graph);
  Theorem length=list_equation(s,"list-length-empty",X,Y);
  length=chain(fol_equal(call.x,get_thm(length)->out),length);
  d=chain(d,proof_congruence(graph,length,proof_refl(call.y)));
  Theorem g=opened(graph,boolean.False,call.y);ThmBody image=view(get_thm(g)->f,sets.Image);
  g=chain(g,set_image_empty(image.y));return chain(d,g);
}
static Theorem build_empty(void*data) {
  EmptyRequest*r=data;DefinitionState*s=r->s;Symbol op=operation(s,r->kind,r->parameter);
  /* Import the recursion base before introducing fold boundaries. */
  (void)require_set_theory_theorem(s,set_theory_challenge("nat-recursion-zero"));
  (void)list_equation(s,"list-length-empty",X,Y);
  Symbol scan=require_diagram_weighted_scan(s),rec=require_natural_recursion(s),len=require_list_length(s);
  FolOperator ops[]={{scan,0,2},{rec,2,2},{len,0,1},{require_function_graph(s),2,2}};
  FolFold folds[4];fol_operators_begin(folds,4,ops);
  Theorem d=opened(op,boolean.False,Y);
  if(r->kind<FC_INTERPRETER_SCAN)d=chain(d,four_color_recursion_at_empty(s,get_thm(d)->f));
  else if(r->kind==FC_INTERPRETER_SCAN){
    Symbol value=get_thm(d)->f;
    ThmBody product=view(value,boolean.And);
    Symbol state=view(view(view(product.y,boolean.P0).x,boolean.P0).x,boolean.P1).x;
    /* A preceding recurrence proof may have registered the shared run node.
     * Unfold precisely that one application, never the whole scan. */
    Symbol run=require_diagram_weighted_run(s);Theorem expose=proof_refl(state);
    Theorem state_def=theory_node(state).definition;
    if(state_def&&get_thm(state_def)->f==run){ThmBody call=*get_thm(state_def);expose=opened(run,call.x,call.y);}
    Theorem zero=chain(expose,four_color_recursion_at_empty(s,get_thm(expose)->f));
    Symbol output=scan_output(s,X);
    d=chain(d,fol_equal(value,term(output,state,Y)));
    d=chain(d,proof_congruence(output,zero,proof_refl(Y)));
    d=chain(d,fol_equal(get_thm(d)->f,result(s,r->kind,r->parameter)));
  }else{
    if(r->kind==FC_INTERPRETER_OBSERVATION){
      ThmBody call=*get_thm(theory_node(get_thm(d)->f).definition);
      d=chain(d,opened(call.f,call.x,call.y));
    }
    ThmBody call=view(get_thm(d)->f,scan);
    d=chain(d,proof_congruence(scan,empty_weights(s,call.x),proof_refl(call.y)));
    Theorem zero=four_color_interpreter_empty(s,FC_INTERPRETER_SCAN,0);
    zero=proof_equation(proof_template_instantiate(zero,X,call.y));
    d=chain(d,zero);
    Symbol target=result(s,r->kind,r->parameter);
    /* The initial vector is a basis vector; projection selects 0 or 1. */
    Symbol value=scan_output(s,call.y);
    d=chain(d,fol_equal(get_thm(d)->f,value));
    ThmBody pair=view(value,boolean.And);
    Theorem head=fol_equal(pair.y,(r->kind==FC_INTERPRETER_COMPATIBILITY?r->parameter:r->parameter&3)?boolean.False:boolean.True);
    d=chain(d,proof_congruence(boolean.And,proof_refl(pair.x),head));
    Symbol target_value=get_thm(head)->f==boolean.True?pair.x:boolean.False;
    d=chain(d,boolean_equation(get_thm(d)->f,target_value,1,&pair.x));
    d=chain(d,fol_equal(get_thm(d)->f,target));
  }
  fol_operators_end(folds,4);return d;
}
Theorem four_color_interpreter_empty(DefinitionState*s,FourColorInterpreter kind,unsigned parameter) {
  Symbol op=operation(s,kind,parameter),value=result(s,kind,parameter);
  char key[96];snprintf(key,sizeof(key),"four-color.interpreter-empty.%u.%u.v1",kind,parameter);
  EmptyRequest r={s,kind,parameter};
  return lemma_require(key,(ThmBody){term(op,boolean.False,Y),value,X,Y},build_empty,&r);
}
static Theorem model_definition(void*data) {
  DefinitionState*s=data;Symbol op=require_diagram_model_good(s);
  return opened(op,term(boolean.Pair,boolean.P0,boolean.P1),Y);
}
Theorem four_color_model_definition(DefinitionState*s) {
  Symbol model=term(boolean.Pair,boolean.P0,boolean.P1),code=boolean.P0,seeds=boolean.P1,
    input=term(boolean.Pair,code,term(boolean.Pair,boolean.False,Y)),
    value=term(boolean.Or,term(require_diagram_seed_evaluation(s),seeds,input),term(require_diagram_code_good(s),code,Y)),
    lhs=term(require_diagram_model_good(s),model,Y);
  return lemma_require("four-color.model-good-definition.v1",(ThmBody){lhs,value,X,Y},model_definition,s);
}
static Theorem conjoin_equation(Theorem t,Theorem equation) {
  return logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,t),
    logic_from_truth(boolean.True,proof_equation(eq_introduce(equation)))));
}
Theorem four_color_interpreter_bases(DefinitionState*s,unsigned group) {
  if(group==1)return eq_introduce(four_color_interpreter_empty(s,FC_INTERPRETER_SCAN,0));
  Theorem t=proof_refl(boolean.True);
  if(group==0){
    for(unsigned c=0;c<4;++c)t=conjoin_equation(t,four_color_interpreter_empty(s,FC_INTERPRETER_NEIGHBOR,c));
    t=conjoin_equation(t,four_color_interpreter_empty(s,FC_INTERPRETER_COLLISION,0));
  }else if(group==2){
    for(unsigned c=0;c<4;++c)t=conjoin_equation(t,four_color_interpreter_empty(s,FC_INTERPRETER_COMPATIBILITY,c));
  }else{
    for(unsigned p=0;p<256;++p){unsigned seen=0;for(unsigned c=0;c<4;++c)seen|=1u<<((p>>(2*c))&3);if(seen!=15)continue;
      for(unsigned c=0;c<4;++c)t=conjoin_equation(t,four_color_interpreter_empty(s,FC_INTERPRETER_OBSERVATION,(p<<2)|c));}
  }
  return t;
}
static Theorem exact(Theorem t) {
  t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem setlaw(DefinitionState*s,const char*name,Symbol a,Symbol b) {
  const DefinitionChallenge*c=set_theory_challenge(name);Theorem t=require_set_theory_theorem(s,c);
  Symbol f=definition_require(s,&c->recipe);t=chain(proof_equation(t),opened(f,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem use(Theorem rule,Theorem fact) {
  rule=proof_equation(rule);ThmBody r=view(get_thm(rule)->f,boolean.Impl);
  return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,r.x));
}
static Symbol row_operation(DefinitionState*s,FourColorInterpreter kind,unsigned parameter) {
  switch(kind){
  case FC_INTERPRETER_CHECK:return require_diagram_edge_check(s);
  case FC_INTERPRETER_NEIGHBOR:return require_diagram_color_test(s,parameter);
  case FC_INTERPRETER_COLLISION:return require_diagram_collision_row(s);
  case FC_INTERPRETER_SEED:return require_diagram_seed_row(s);
  default:theory_require(false,"Boolean fold row");return 0;
  }
}
Theorem four_color_recursion_one(DefinitionState*s,Symbol seed,Symbol body) {
  Symbol rec=require_natural_recursion(s),zero=boolean.False;
  Theorem rule=setlaw(s,"nat-recursion-successor",term(boolean.Pair,seed,zero),body);
  Theorem number=logic_from_truth(boolean.True,setlaw(s,"nat-zero",X,Y));
  Theorem t=exact(logic_close(use(rule,number)));
  Theorem start=proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(seed),arithmetic_successor_zero(s)),proof_refl(body));
  t=chain(proof_symm(start),t);
  Symbol previous=term(rec,term(boolean.Pair,seed,zero),body);
  Theorem z=four_color_recursion_at_zero(s,previous);
  t=chain(t,proof_congruence(context.Let,proof_congruence(boolean.Pair,proof_refl(zero),z),proof_refl(body)));
  return chain(t,fol_value(term(boolean.Pair,zero,seed),body));
}
static Theorem build_singleton(void*data) {
  EmptyRequest*r=data;DefinitionState*s=r->s;Symbol op=operation(s,r->kind,r->parameter),row=row_operation(s,r->kind,r->parameter),
    cons=require_list_cons(s),single=require_list_singleton(s),cat=require_list_concat(s),norm=require_to_list(s),
    len=require_list_length(s),rec=require_natural_recursion(s),at=require_graph_apply(s),word=term(cons,X,boolean.False);
  const char*ls[]={"list-concat-empty-right","list-length-normalized","list-singleton-length","list-cons-valid","to-list-identity","list-cons-head"};
  for(unsigned i=0;i<6;++i)(void)list_truth(s,ls[i],X,Y);
  (void)setlaw(s,"nat-recursion-successor",X,Y);(void)setlaw(s,"nat-zero",X,Y);
  FolOperator ops[]={{op,0,2},{row,0,2},{cons,0,2},{single,0,1},{cat,0,2},{norm,0,1},{len,0,1},{rec,2,2},{at,0,2}};
  FolFold folds[9];fol_operators_begin(folds,9,ops);
  Theorem shape=chain(opened(cons,X,boolean.False),list_equation(s,"list-concat-empty-right",unary(single,X),Y));
  Theorem size=proof_diagonal_congruence(len,shape);
  size=chain(size,list_equation(s,"list-length-normalized",unary(single,X),Y));
  size=chain(size,list_equation(s,"list-singleton-length",X,Y));
  Theorem d=opened(op,word,Y);ThmBody call=view(get_thm(d)->f,rec),args=view(call.x,boolean.Pair);
  d=chain(d,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(args.x),size),proof_refl(call.y)));
  d=chain(d,four_color_recursion_one(s,args.x,call.y));
  Theorem valid=logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",X,boolean.False));
  Theorem normal=exact(logic_close(use(list_truth(s,"to-list-identity",word,Y),valid)));
  Theorem head=chain(proof_congruence(at,normal,proof_refl(boolean.False)),list_equation(s,"list-cons-head",X,boolean.False));
  Symbol connective=r->kind==FC_INTERPRETER_CHECK?boolean.And:boolean.Or;
  Symbol initial=r->kind==FC_INTERPRETER_CHECK?boolean.True:boolean.False;
  Symbol row_value=term(row,get_thm(head)->out,Y);
  d=chain(d,fol_equal(get_thm(d)->f,term(connective,initial,row_value)));
  Theorem value=proof_congruence(row,head,proof_refl(Y));
  d=chain(d,proof_congruence(connective,proof_refl(initial),value));
  Symbol target=term(row,X,Y);
  d=chain(d,boolean_equation(get_thm(d)->f,target,1,&target));
  fol_operators_end(folds,9);return d;
}
Theorem four_color_interpreter_singleton(DefinitionState*s,FourColorInterpreter kind,unsigned parameter) {
  Symbol op=operation(s,kind,parameter),word=term(require_list_cons(s),X,boolean.False),row=row_operation(s,kind,parameter);
  char key[96];snprintf(key,sizeof(key),"four-color.interpreter-singleton.%u.%u.v1",kind,parameter);
  EmptyRequest r={s,kind,parameter};
  return lemma_require(key,(ThmBody){term(op,word,Y),term(row,X,Y),X,Y},build_singleton,&r);
}
Theorem four_color_interpreter_singletons(DefinitionState*s) {
  Theorem t=conjoin_equation(proof_refl(boolean.True),four_color_interpreter_singleton(s,FC_INTERPRETER_CHECK,0));
  for(unsigned c=0;c<4;++c)t=conjoin_equation(t,four_color_interpreter_singleton(s,FC_INTERPRETER_NEIGHBOR,c));
  t=conjoin_equation(t,four_color_interpreter_singleton(s,FC_INTERPRETER_COLLISION,0));
  return conjoin_equation(t,four_color_interpreter_singleton(s,FC_INTERPRETER_SEED,0));
}
/* A Boolean fold's cons law needs only associativity and its neutral element.
 * Induct through the tail's length; do not normalize or traverse concrete data. */
typedef struct {
  DefinitionState*s;Symbol op,row,join,unit,head,tail,word,body,tail_body,head_value,size,tail_unit;
} FoldCons;
static Symbol fold_state(FoldCons*c,bool tail,Symbol n) {
  return term(require_natural_recursion(c->s),term(boolean.Pair,tail?c->tail_unit:c->unit,n),tail?c->tail_body:c->body);
}
static Theorem guarded(Theorem t,Symbol g){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem equal_chain(Theorem a,Theorem b) {
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  if(x.y!=y.x)a=fol_align_conclusion(a,eq_value(x.x,y.x));
  return logic_eq_transitive(a,b);
}
static Theorem fold_step(FoldCons*c,bool tail,Symbol n,Theorem number) {
  Symbol body=tail?c->tail_body:c->body;
  Theorem t=use(setlaw(c->s,"nat-recursion-successor",term(boolean.Pair,tail?c->tail_unit:c->unit,n),body),number);
  Theorem value=guarded(fol_value(term(boolean.Pair,n,fold_state(c,tail,n)),body),get_thm(number)->x);
  ThmBody left=view(get_thm(t)->y,equality_axioms.Eq),right=view(get_thm(value)->y,equality_axioms.Eq);
  if(left.y!=right.x){
    /* Raw substitution can expose membershipRecursion inside the let argument.
     * Compare just this named natural-recursion boundary, not the whole fold. */
    FolFold raw;fol_unfold_begin(&raw,require_natural_recursion(c->s));
    t=fol_align_conclusion(t,eq_value(left.x,right.x));fol_fold_end(&raw);
  }
  return logic_eq_transitive(t,value);
}
static Theorem normalized_cons_head(FoldCons*c) {
  DefinitionState*s=c->s;Symbol at=require_graph_apply(s);
  Theorem valid=logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",c->head,c->tail));
  Theorem norm=exact(logic_close(use(list_truth(s,"to-list-identity",c->word,Y),valid)));
  return chain(proof_congruence(at,norm,proof_refl(boolean.False)),list_equation(s,"list-cons-head",c->head,c->tail));
}
static Theorem fold_cons_build(void*data) {
  EmptyRequest*r=data;DefinitionState*s=r->s;Symbol rec=require_natural_recursion(s),at=require_graph_apply(s),
    len=require_list_length(s),nat=require_natural(s),succ=require_successor(s),cons=require_list_cons(s),norm=require_to_list(s);
  FoldCons c={.s=s,.op=operation(s,r->kind,r->parameter),.row=row_operation(s,r->kind,r->parameter),
    .join=r->kind==FC_INTERPRETER_CHECK?boolean.And:boolean.Or,
    .unit=r->kind==FC_INTERPRETER_CHECK?boolean.True:boolean.False,.head=boolean.P0,.tail=boolean.P1};
  c.tail_unit=c.unit;c.word=term(cons,c.head,c.tail);c.size=unary(len,c.tail);c.head_value=term(c.row,c.head,Y);
  const char*lists[]={"bounded-induction","list-length-natural","list-cons-head","list-cons-tail-value","list-cons-valid","to-list-identity","list-cons-length"};
  for(unsigned i=0;i<7;++i)(void)list_truth(s,lists[i],X,Y);
  const char*sets_names[]={"nat-zero","nat-member","nat-successor","nat-recursion-zero","nat-recursion-successor"};
  for(unsigned i=0;i<5;++i)(void)setlaw(s,sets_names[i],X,Y);
  const DefinitionChallenge*id=arithmetic_challenge("to-nat-identity");
  Theorem identity=require_arithmetic_theorem(s,id);Symbol identity_symbol=definition_require(s,&id->recipe);
  identity=chain(proof_equation(identity),opened(identity_symbol,X,Y));
  FolOperator ops[]={{c.op,0,2},{c.row,0,2},{cons,0,2},{norm,0,1},{len,0,1},{rec,2,2},{at,0,2},{nat,0,1},{succ,0,1}};
  FolFold folds[9];fol_operators_begin(folds,9,ops);
  Theorem left_def=opened(c.op,c.word,Y),right_def=opened(c.op,c.tail,Y);
  c.body=view(get_thm(left_def)->f,rec).y;c.tail_body=view(get_thm(right_def)->f,rec).y;
  Symbol b=context.Bvar0,shift=ctx_keep(context.Tail),
    left=term(rec,term(boolean.Pair,ctx_lift(c.unit),unary(succ,b)),ctx_comp(c.body,shift)),
    right=term(c.join,ctx_lift(c.head_value),term(rec,term(boolean.Pair,ctx_lift(c.unit),b),ctx_comp(c.tail_body,shift))),
    predicate=eq_value(left,right);
  Theorem induction=list_truth(s,"bounded-induction",c.size,predicate);
  ThmBody premise=view(view(get_thm(induction)->f,boolean.Impl).x,boolean.And),rest=view(premise.y,boolean.And);
  Theorem base=four_color_recursion_one(s,c.unit,c.body);
  Theorem rewrite=proof_congruence(c.row,normalized_cons_head(&c),proof_refl(Y));
  base=chain(base,proof_congruence(c.join,proof_refl(c.unit),rewrite));
  base=chain(base,boolean_equation(get_thm(base)->f,c.head_value,1,&c.head_value));
  Theorem rz=four_color_recursion_at_zero(s,fold_state(&c,true,boolean.False));
  Theorem br=proof_congruence(c.join,proof_refl(c.head_value),rz);
  br=chain(br,boolean_equation(get_thm(br)->f,c.head_value,1,&c.head_value));
  base=chain(base,proof_symm(br));
  /* The induction starts at ordSucc(0), whose named value is True. */
  Theorem start=proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(c.unit),arithmetic_successor_zero(s)),proof_refl(c.body));
  base=chain(start,base);
  Symbol q=rest.y,k=fol_witness(q,false),member=set_in(k,c.size);
  Theorem evaluated=fol_evaluate(k,view(q,quantifiers.AllImpl).y);
  ThmBody edge=view(get_thm(evaluated)->f,boolean.Impl);Symbol g=both(member,edge.x);
  Theorem size_nat=logic_from_truth(g,list_truth(s,"list-length-natural",c.tail,Y));
  Theorem nk=use(setlaw(s,"nat-member",c.size,k),bool_implications_conjoin(size_nat,logic_extract(g,member)));
  Theorem sk=use(setlaw(s,"nat-successor",k,Y),nk);
  Theorem step=fold_step(&c,false,unary(succ,k),sk);
  Symbol letter=term(at,unary(norm,c.word),unary(succ,k)),row=term(c.row,letter,Y);
  Theorem hyp=fol_align_conclusion(logic_extract(g,edge.x),eq_value(fold_state(&c,false,unary(succ,k)),term(c.join,c.head_value,fold_state(&c,true,k))));
  step=equal_chain(step,fol_object_congruence(hyp,term(c.join,context.Bvar0,ctx_lift(row))));
  Theorem valid=logic_from_truth(g,list_truth(s,"list-cons-valid",c.head,c.tail));
  Theorem normalized=use(list_truth(s,"to-list-identity",c.word,Y),valid);
  Theorem index=fol_object_congruence(normalized,term(at,context.Bvar0,ctx_lift(unary(succ,k))));
  index=equal_chain(index,use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,c.head,c.tail),k),logic_extract(g,member)));
  Symbol row_body=term(c.row,context.Bvar0,ctx_lift(Y));
  Theorem row_equal=fol_object_congruence(index,row_body);
  Symbol previous=term(c.join,c.head_value,fold_state(&c,true,k));
  step=equal_chain(step,fol_object_congruence(row_equal,term(c.join,ctx_lift(previous),context.Bvar0)));
  Symbol tail_row=term(c.row,term(at,unary(norm,c.tail),k),Y),atoms[]={c.head_value,fold_state(&c,true,k),tail_row};
  Symbol grouped=term(c.join,atoms[0],term(c.join,atoms[1],atoms[2]));
  ThmBody end=view(get_thm(step)->y,equality_axioms.Eq);
  step=equal_chain(step,guarded(boolean_equation(end.y,grouped,3,atoms),g));
  step=equal_chain(step,fol_object_congruence(logic_eq_symmetry(fold_step(&c,true,k,nk)),term(c.join,ctx_lift(c.head_value),context.Bvar0)));
  step=fol_align_conclusion(step,edge.y);
  Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(logic_curry(step))));
  Theorem base_eval=fol_value(boolean.False,predicate);Symbol value=get_thm(base_eval)->f;
  base_eval=chain(proof_diagonal_congruence(conditional.RoundBool,base_eval),ite_round_definition(value));
  base_eval=chain(base_eval,proof_symm(logic_proposition(value)));
  Theorem base_fact=fol_rewrite_reverse(guarded(base,boolean.True),base_eval);
  Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,list_truth(s,"list-length-natural",c.tail,Y)),bool_implications_conjoin(base_fact,all));
  Theorem done=use(induction,facts);
  Theorem ev=fol_value(c.size,predicate);value=get_thm(ev)->f;
  ev=chain(proof_diagonal_congruence(conditional.RoundBool,ev),ite_round_definition(value));
  ev=chain(ev,proof_symm(logic_proposition(value)));
  done=fol_rewrite(done,ev);Theorem equal=exact(logic_close(done));
  Theorem size=list_equation(s,"list-cons-length",c.head,c.tail);
  Theorem id_at=proof_equation(proof_template_instantiate(identity,c.size,Y));
  Theorem normal_size=exact(logic_close(use(id_at,logic_from_truth(boolean.True,list_truth(s,"list-length-natural",c.tail,Y)))));
  Theorem next=chain(opened(require_natural_successor(s),c.size,c.size),proof_diagonal_congruence(succ,normal_size));
  size=chain(size,next);
  Theorem d=chain(left_def,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(c.unit),size),proof_refl(c.body)));
  d=chain(d,equal);d=chain(d,proof_congruence(c.join,proof_refl(c.head_value),proof_symm(right_def)));
  fol_operators_end(folds,9);return d;
}
Theorem four_color_interpreter_cons(DefinitionState*s,FourColorInterpreter kind,unsigned parameter) {
  Symbol op=operation(s,kind,parameter),row=row_operation(s,kind,parameter),word=term(require_list_cons(s),boolean.P0,boolean.P1),
    rhs=term(kind==FC_INTERPRETER_CHECK?boolean.And:boolean.Or,term(row,boolean.P0,Y),term(op,boolean.P1,Y));
  char key[96];snprintf(key,sizeof(key),"four-color.interpreter-cons.%u.%u.v1",kind,parameter);
  EmptyRequest r={s,kind,parameter};return lemma_require(key,(ThmBody){term(op,word,Y),rhs,X,Y},fold_cons_build,&r);
}
Theorem four_color_interpreter_conses(DefinitionState*s) {
  Theorem t=conjoin_equation(proof_refl(boolean.True),four_color_interpreter_cons(s,FC_INTERPRETER_CHECK,0));
  for(unsigned c=0;c<4;++c)t=conjoin_equation(t,four_color_interpreter_cons(s,FC_INTERPRETER_NEIGHBOR,c));
  t=conjoin_equation(t,four_color_interpreter_cons(s,FC_INTERPRETER_COLLISION,0));
  return conjoin_equation(t,four_color_interpreter_cons(s,FC_INTERPRETER_SEED,0));
}

/* Bit paths are state folds: consume the head projection, then the tail.
 * Bounded induction is shared by all concrete paths and tuple sizes. */
static Theorem state_cons_build(DefinitionState*s,Symbol op,Symbol select,bool folded_step) {
  Symbol rec=require_natural_recursion(s),at=require_graph_apply(s),
    len=require_list_length(s),nat=require_natural(s),succ=require_successor(s),cons=require_list_cons(s),norm=require_to_list(s);
  FoldCons c={.s=s,.op=op,.unit=Y,.head=boolean.P0,.tail=boolean.P1};
  c.tail_unit=term(select,c.head,Y);
  c.word=term(cons,c.head,c.tail);c.size=unary(len,c.tail);
  const char*lists[]={"bounded-induction","list-length-natural","list-cons-head","list-cons-tail-value","list-cons-valid","to-list-identity","list-cons-length"};
  for(unsigned i=0;i<7;++i)(void)list_truth(s,lists[i],X,Y);
  const char*sets_names[]={"nat-zero","nat-member","nat-successor","nat-recursion-zero","nat-recursion-successor"};
  for(unsigned i=0;i<5;++i)(void)setlaw(s,sets_names[i],X,Y);
  const DefinitionChallenge*id=arithmetic_challenge("to-nat-identity");
  Theorem identity=require_arithmetic_theorem(s,id);Symbol identity_symbol=definition_require(s,&id->recipe);
  identity=chain(proof_equation(identity),opened(identity_symbol,X,Y));
  FolOperator ops[]={{c.op,0,2},{cons,0,2},{norm,0,1},{len,0,1},{rec,2,2},{at,0,2},{nat,0,1},{succ,0,1},{select,0,2}};
  FolFold folds[9];fol_operators_begin(folds,folded_step?9:8,ops);
  Theorem left_def=opened(c.op,c.word,Y),right_def=opened(c.op,c.tail,c.tail_unit);
  c.body=view(get_thm(left_def)->f,rec).y;c.tail_body=view(get_thm(right_def)->f,rec).y;
  Symbol b=context.Bvar0,shift=ctx_keep(context.Tail),
    left=term(rec,term(boolean.Pair,ctx_lift(c.unit),unary(succ,b)),ctx_comp(c.body,shift)),
    right=term(rec,term(boolean.Pair,ctx_lift(c.tail_unit),b),ctx_comp(c.tail_body,shift)),
    predicate=eq_value(left,right);
  Theorem induction=list_truth(s,"bounded-induction",c.size,predicate);
  ThmBody premise=view(view(get_thm(induction)->f,boolean.Impl).x,boolean.And),rest=view(premise.y,boolean.And);
  Theorem base=four_color_recursion_one(s,c.unit,c.body);
  Theorem head=normalized_cons_head(&c);
  base=chain(base,fol_equal(get_thm(base)->f,term(select,get_thm(head)->out,Y)));
  base=chain(base,proof_congruence(select,head,proof_refl(Y)));
  base=chain(base,fol_equal(get_thm(base)->f,c.tail_unit));
  base=chain(base,proof_symm(four_color_recursion_at_zero(s,fold_state(&c,true,boolean.False))));
  /* The induction starts at ordSucc(0), whose named value is True. */
  Theorem start=proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(c.unit),arithmetic_successor_zero(s)),proof_refl(c.body));
  base=chain(start,base);
  Symbol q=rest.y,k=fol_witness(q,false),member=set_in(k,c.size);
  Theorem evaluated=fol_evaluate(k,view(q,quantifiers.AllImpl).y);
  ThmBody edge=view(get_thm(evaluated)->f,boolean.Impl);Symbol g=both(member,edge.x);
  Theorem size_nat=logic_from_truth(g,list_truth(s,"list-length-natural",c.tail,Y));
  Theorem nk=use(setlaw(s,"nat-member",c.size,k),bool_implications_conjoin(size_nat,logic_extract(g,member)));
  Theorem sk=use(setlaw(s,"nat-successor",k,Y),nk);
  Theorem step=fold_step(&c,false,unary(succ,k),sk);
  Symbol letter=term(at,unary(norm,c.word),unary(succ,k));
  Theorem hyp=fol_align_conclusion(logic_extract(g,edge.x),eq_value(fold_state(&c,false,unary(succ,k)),fold_state(&c,true,k)));
  Symbol select_state=term(select,ctx_lift(letter),context.Bvar0);
  step=equal_chain(step,fol_object_congruence(hyp,select_state));
  Theorem valid=logic_from_truth(g,list_truth(s,"list-cons-valid",c.head,c.tail));
  Theorem normalized=use(list_truth(s,"to-list-identity",c.word,Y),valid);
  Theorem index=fol_object_congruence(normalized,term(at,context.Bvar0,ctx_lift(unary(succ,k))));
  index=equal_chain(index,use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,c.head,c.tail),k),logic_extract(g,member)));
  Symbol previous=fold_state(&c,true,k),select_letter=term(select,context.Bvar0,ctx_lift(previous));
  step=equal_chain(step,fol_object_congruence(index,select_letter));
  step=equal_chain(step,logic_eq_symmetry(fold_step(&c,true,k,nk)));
  step=fol_align_conclusion(step,edge.y);
  Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(logic_curry(step))));
  Theorem base_eval=fol_value(boolean.False,predicate);Symbol value=get_thm(base_eval)->f;
  base_eval=chain(proof_diagonal_congruence(conditional.RoundBool,base_eval),ite_round_definition(value));
  base_eval=chain(base_eval,proof_symm(logic_proposition(value)));
  Theorem base_fact=fol_rewrite_reverse(guarded(base,boolean.True),base_eval);
  Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,list_truth(s,"list-length-natural",c.tail,Y)),bool_implications_conjoin(base_fact,all));
  Theorem done=use(induction,facts);
  Theorem ev=fol_value(c.size,predicate);value=get_thm(ev)->f;
  ev=chain(proof_diagonal_congruence(conditional.RoundBool,ev),ite_round_definition(value));
  ev=chain(ev,proof_symm(logic_proposition(value)));
  done=fol_rewrite(done,ev);Theorem equal=exact(logic_close(done));
  Theorem size=list_equation(s,"list-cons-length",c.head,c.tail);
  Theorem id_at=proof_equation(proof_template_instantiate(identity,c.size,Y));
  Theorem normal_size=exact(logic_close(use(id_at,logic_from_truth(boolean.True,list_truth(s,"list-length-natural",c.tail,Y)))));
  Theorem next=chain(opened(require_natural_successor(s),c.size,c.size),proof_diagonal_congruence(succ,normal_size));
  size=chain(size,next);
  Theorem d=chain(left_def,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(c.unit),size),proof_refl(c.body)));
  d=chain(d,equal);d=chain(d,proof_symm(right_def));
  fol_operators_end(folds,folded_step?9:8);return d;
}

static Theorem path_cons_build(void*data) {
 DefinitionState*s=data;Symbol select=term(conditional.Ite,eq_value(X,boolean.True),
   term(boolean.Pair,unary(boolean.P1,Y),unary(boolean.P0,Y)));
 Theorem t=state_cons_build(s,require_diagram_bit_at(s),select,false);
 Symbol next=term(conditional.Ite,eq_value(boolean.P0,boolean.True),term(boolean.Pair,unary(boolean.P1,Y),unary(boolean.P0,Y)));
 return chain(t,fol_equal(get_thm(t)->f,term(require_diagram_bit_at(s),boolean.P1,next)));
}
static Theorem weighted_cons_build(void*data) {
 DefinitionState*s=data;return state_cons_build(s,require_diagram_weighted_run(s),require_diagram_weighted_step(s),true);
}
Theorem four_color_weighted_cons(DefinitionState*s) {
 Symbol run=require_diagram_weighted_run(s),step=require_diagram_weighted_step(s),word=term(require_list_cons(s),boolean.P0,boolean.P1);
 return lemma_require("four-color.weighted-state-cons.v1",(ThmBody){term(run,word,Y),term(run,boolean.P1,term(step,boolean.P0,Y)),X,Y},weighted_cons_build,s);
}
Theorem four_color_path_cons(DefinitionState*s) {
  Symbol op=require_diagram_bit_at(s),word=term(require_list_cons(s),boolean.P0,boolean.P1),
    next=term(conditional.Ite,eq_value(boolean.P0,boolean.True),term(boolean.Pair,unary(boolean.P1,Y),unary(boolean.P0,Y)));
  return lemma_require("four-color.path-cons.v1",(ThmBody){term(op,word,Y),term(op,boolean.P1,next),X,Y},path_cons_build,s);
}
/* The compiler consumes native applications, not object-language equality.
 * Keep the conversion and the two closed Boolean cases in shared lemmas. */
static Theorem native_path_build(void*data) {
  EmptyRequest*r=data;DefinitionState*s=r->s;Symbol op=require_diagram_bit_at(s);
  if(!r->parameter){
    Theorem t=four_color_interpreter_empty(s,FC_INTERPRETER_PATH,0);
    t=proof_equation(proof_template_instantiate(t,X,X));
    return proof_as_application(proof_symm(t),op,boolean.False,X);
  }
  bool bit=r->parameter==2;Symbol head=bit?boolean.True:boolean.False,word=term(require_list_cons(s),head,X),
    a=unary(boolean.P1,Y),b=unary(boolean.P0,Y),next=term(conditional.Ite,eq_value(head,boolean.True),term(boolean.Pair,a,b));
  Theorem t=proof_equation(proof_template_instantiate(four_color_path_cons(s),term(boolean.Pair,head,X),Y));
  t=chain(fol_equal(term(op,word,Y),get_thm(t)->out),t);
  Theorem condition=bit?proof_equation_symm(eq_reflexive(boolean.True)):
    proof_trans(eq_symmetric_values(boolean.False,boolean.True),proof_trans(eq_proposition(boolean.True,boolean.False),eq_select(boolean.True,boolean.False)));
  Theorem branch=proof_congruence(conditional.Ite,condition,proof_refl(term(boolean.Pair,a,b)));
  branch=chain(branch,bit?ite_true(a,b):ite_false(a,b));
  t=chain(t,fol_equal(get_thm(t)->f,term(op,X,next)));
  t=chain(t,proof_congruence(op,proof_refl(X),branch));
  return proof_as_application(proof_symm(t),op,word,Y);
}
Theorem four_color_path_native(DefinitionState*s,unsigned kind) {
  theory_require(kind<3,"path interface 0..2");
  Symbol op=require_diagram_bit_at(s),word=kind?term(require_list_cons(s),kind==2?boolean.True:boolean.False,X):boolean.False,
    value=kind?term(op,X,unary(kind==2?boolean.P1:boolean.P0,Y)):X;
  EmptyRequest r={s,FC_INTERPRETER_PATH,kind};char key[80];snprintf(key,sizeof(key),"four-color.path-native.%u.v1",kind);
  return lemma_require(key,(ThmBody){value,op,word,kind?Y:X},native_path_build,&r);
}

static Theorem arithlaw(DefinitionState*s,const char*name,Symbol a,Symbol b) {
  const DefinitionChallenge*c=arithmetic_challenge(name);Theorem t=require_arithmetic_theorem(s,c);
  Symbol f=definition_require(s,&c->recipe);t=chain(proof_equation(t),opened(f,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem natural_normal(DefinitionState*s,Symbol n,Theorem number) {
  return use(arithlaw(s,"to-nat-identity",n,Y),number);
}
static Theorem predicate_value(Symbol n,Symbol p) {
  Theorem t=fol_value(n,p);Symbol v=get_thm(t)->f;
  t=chain(proof_diagonal_congruence(conditional.RoundBool,t),ite_round_definition(v));
  return chain(t,proof_symm(logic_proposition(v)));
}
/* Concat is proved by one prefix-congruence and a bounded suffix induction.
 * Neither half enumerates a concrete list or interprets the row's definition. */
static Theorem fold_concat_build(void*data) {
  EmptyRequest*r=data;DefinitionState*s=r->s;
  Symbol op=operation(s,r->kind,r->parameter),row=row_operation(s,r->kind,r->parameter),
    join=r->kind==FC_INTERPRETER_CHECK?boolean.And:boolean.Or,
    unit=r->kind==FC_INTERPRETER_CHECK?boolean.True:boolean.False,
    cat=require_list_concat(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    rec=require_natural_recursion(s),nat=require_natural(s),succ=require_successor(s),add=require_integer_add(s),
    a=boolean.P0,b=boolean.P1,word=term(cat,a,b),m=unary(len,a),size=unary(len,b),left=term(op,a,Y);
  const char*ls[]={"bounded-induction","list-length-natural","list-concat-valid","to-list-identity","list-concat-length","list-concat-left-value","list-concat-right-value"};
  for(unsigned i=0;i<7;++i)(void)list_truth(s,ls[i],X,Y);
  const char*ar[]={"nat-recursion-congruence","to-nat-identity","natural-add-interval","int-natural","to-int-identity","int-add-zero-right","int-succ-natural","int-add-succ-right"};
  for(unsigned i=0;i<8;++i)(void)arithlaw(s,ar[i],X,Y);
  (void)setlaw(s,"nat-recursion-successor",X,Y);(void)setlaw(s,"nat-member",X,Y);
  FolOperator ops[]={{op,0,2},{row,0,2},{cat,0,2},{len,0,1},{norm,0,1},{at,0,2},{rec,2,2},{nat,0,1},{succ,0,1},{add,0,2},{require_to_nat(s),0,1},{require_to_int(s),0,1},{require_integer_successor(s),0,1}};
  FolFold folds[13];fol_operators_begin(folds,13,ops);
  Theorem da=opened(op,a,Y),db=opened(op,b,Y),dc=opened(op,word,Y);
  Symbol ba=view(get_thm(da)->f,rec).y,bb=view(get_thm(db)->f,rec).y,bc=view(get_thm(dc)->f,rec).y;
  Theorem ma=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",a,Y));
  Theorem fixed=natural_normal(s,m,ma);
  Theorem valid=logic_from_truth(boolean.True,list_truth(s,"list-concat-valid",a,b));
  Theorem normalized=exact(logic_close(use(list_truth(s,"to-list-identity",word,Y),valid)));
  Theorem rule=arithlaw(s,"nat-recursion-congruence",term(boolean.Pair,unit,m),term(boolean.Pair,bc,ba));
  Symbol all=view(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false),k=unary(boolean.P0,w),v=unary(boolean.P1,w);
  ThmBody edge=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);Symbol g=edge.x;
  Theorem bound=logic_eq_rewrite(logic_assume(g),fol_object_congruence(logic_from_truth(g,logic_close(fixed)),set_in(ctx_lift(k),context.Bvar0)));
  Theorem index=guarded(proof_congruence(at,normalized,proof_refl(k)),g);
  index=equal_chain(index,use(list_truth(s,"list-concat-left-value",X,k),bound));
  Theorem rows=fol_object_congruence(index,term(join,ctx_lift(v),term(row,context.Bvar0,ctx_lift(Y))));
  Theorem va=fol_value(term(boolean.Pair,k,v),bc),vb=fol_value(term(boolean.Pair,k,v),ba);
  rows=fol_align_conclusion(rows,eq_value(get_thm(va)->f,get_thm(vb)->f));
  rows=fol_rewrite(rows,proof_congruence(equality_axioms.Eq,proof_symm(va),proof_symm(vb)));
  rows=fol_all_intro(all,logic_from_truth(boolean.True,proof_equation(fol_align_conclusion(rows,edge.y))));
  Theorem prefix=use(rule,rows);
  Symbol lifted=ctx_keep(context.Tail),
    lc=term(rec,term(boolean.Pair,ctx_lift(unit),context.Bvar0),ctx_comp(bc,lifted)),
    la=term(rec,term(boolean.Pair,ctx_lift(unit),context.Bvar0),ctx_comp(ba,lifted));
  prefix=equal_chain(logic_eq_symmetry(fol_object_congruence(fixed,lc)),prefix);
  prefix=equal_chain(prefix,fol_object_congruence(fixed,la));
  Theorem prefix_eq=chain(exact(logic_close(prefix)),proof_symm(da));
  FoldCons c={.s=s,.unit=unit,.tail_unit=unit,.body=bc,.tail_body=bb};
  Symbol qn=context.Bvar0,
    pred=eq_value(term(rec,term(boolean.Pair,ctx_lift(unit),term(add,ctx_lift(m),qn)),ctx_comp(bc,lifted)),
      term(join,ctx_lift(left),term(rec,term(boolean.Pair,ctx_lift(unit),qn),ctx_comp(bb,lifted))));
  Theorem induction=list_truth(s,"bounded-induction",size,pred);
  ThmBody premise=view(view(get_thm(induction)->f,boolean.Impl).x,boolean.And),rest=view(premise.y,boolean.And);
  Theorem integer=use(arithlaw(s,"int-natural",m,Y),ma),ni=use(arithlaw(s,"to-int-identity",m,Y),integer);
  Theorem sumzero=equal_chain(logic_from_truth(boolean.True,arithlaw(s,"int-add-zero-right",m,Y)),ni);
  Theorem base=chain(proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(unit),exact(logic_close(sumzero))),proof_refl(bc)),prefix_eq);
  Theorem zr=four_color_recursion_at_zero(s,fold_state(&c,true,boolean.False));
  Theorem rz=proof_congruence(join,proof_refl(left),zr);
  rz=chain(rz,boolean_equation(get_thm(rz)->f,left,1,&left));base=chain(base,proof_symm(rz));
  Symbol q=rest.y,n=fol_witness(q,false),member=set_in(n,size);
  ThmBody step_edge=view(get_thm(fol_evaluate(n,view(q,quantifiers.AllImpl).y))->f,boolean.Impl);
  g=both(member,step_edge.x);
  Theorem nb=logic_from_truth(g,list_truth(s,"list-length-natural",b,Y));
  Theorem nn=use(setlaw(s,"nat-member",size,n),bool_implications_conjoin(nb,logic_extract(g,member))),nm=logic_from_truth(g,logic_close(ma));
  Theorem ns=logic_and_left(use(arithlaw(s,"natural-add-interval",m,n),bool_implications_conjoin(nm,nn)));
  Symbol sum=term(add,m,n),rprev=fold_state(&c,true,n),cprev=fold_state(&c,false,sum),
    letter=term(at,unary(norm,word),sum);
  Theorem next=use(arithlaw(s,"int-succ-natural",n,Y),nn);
  next=fol_object_congruence(logic_eq_symmetry(next),term(add,ctx_lift(m),context.Bvar0));
  next=equal_chain(next,logic_from_truth(g,arithlaw(s,"int-add-succ-right",m,n)));
  next=equal_chain(next,use(arithlaw(s,"int-succ-natural",sum,Y),ns));
  Theorem step=fol_object_congruence(next,lc);
  step=equal_chain(step,fold_step(&c,false,sum,ns));
  Theorem ih=fol_align_conclusion(logic_extract(g,step_edge.x),eq_value(cprev,term(join,left,rprev)));
  step=equal_chain(step,fol_object_congruence(ih,term(join,context.Bvar0,ctx_lift(term(row,letter,Y)))));
  index=guarded(proof_congruence(at,normalized,proof_refl(sum)),g);
  index=equal_chain(index,use(list_truth(s,"list-concat-right-value",X,n),logic_extract(g,member)));
  step=equal_chain(step,fol_object_congruence(index,term(join,ctx_lift(term(join,left,rprev)),term(row,context.Bvar0,ctx_lift(Y)))));
  Symbol leaf=term(row,term(at,unary(norm,b),n),Y),atoms[]={left,rprev,leaf};
  ThmBody end=view(get_thm(step)->y,equality_axioms.Eq);
  step=equal_chain(step,guarded(boolean_equation(end.y,term(join,left,term(join,rprev,leaf)),3,atoms),g));
  step=equal_chain(step,fol_object_congruence(logic_eq_symmetry(fold_step(&c,true,n,nn)),term(join,ctx_lift(left),context.Bvar0)));
  step=fol_align_conclusion(step,step_edge.y);
  Theorem steps=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(logic_curry(step))));
  Theorem base_fact=fol_rewrite_reverse(guarded(base,boolean.True),predicate_value(boolean.False,pred));
  Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,list_truth(s,"list-length-natural",b,Y)),bool_implications_conjoin(base_fact,steps));
  Theorem out=use(induction,facts);out=fol_rewrite(out,predicate_value(size,pred));
  Theorem length=list_equation(s,"list-concat-length",a,b);
  Theorem result=chain(dc,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(unit),length),proof_refl(bc)));
  result=chain(result,exact(logic_close(out)));result=chain(result,proof_congruence(join,proof_refl(left),proof_symm(db)));
  fol_operators_end(folds,13);return result;
}
Theorem four_color_interpreter_concat(DefinitionState*s,FourColorInterpreter kind,unsigned parameter) {
  Symbol op=operation(s,kind,parameter),cat=require_list_concat(s),join=kind==FC_INTERPRETER_CHECK?boolean.And:boolean.Or,
    lhs=term(op,term(cat,boolean.P0,boolean.P1),Y),rhs=term(join,term(op,boolean.P0,Y),term(op,boolean.P1,Y));
  EmptyRequest r={s,kind,parameter};char key[96];snprintf(key,sizeof(key),"four-color.interpreter-concat.%u.%u.v1",kind,parameter);
  return lemma_require(key,(ThmBody){lhs,rhs,X,Y},fold_concat_build,&r);
}
Theorem four_color_interpreter_concats(DefinitionState*s) {
  Theorem t=conjoin_equation(proof_refl(boolean.True),four_color_interpreter_concat(s,FC_INTERPRETER_CHECK,0));
  for(unsigned c=0;c<4;++c)t=conjoin_equation(t,four_color_interpreter_concat(s,FC_INTERPRETER_NEIGHBOR,c));
  return conjoin_equation(t,four_color_interpreter_concat(s,FC_INTERPRETER_SEED,0));
}

static Theorem weighted_head_build(void*data) {
 DefinitionState*s=data;Symbol step=require_diagram_weighted_step(s),tail=require_list_tail(s);
 Theorem t=proof_diagonal_congruence(boolean.P0,opened(step,X,Y));
 return chain(t,fol_equal(get_thm(t)->f,unary(tail,unary(boolean.P0,Y))));
}
static Theorem weighted_head(DefinitionState*s,Symbol row,Symbol state) {
 Symbol step=require_diagram_weighted_step(s),tail=require_list_tail(s);
 proof_recipes_add_constructor(step);
 Theorem t=lemma_require("four-color.weighted-step-head.v1",(ThmBody){unary(boolean.P0,term(step,X,Y)),unary(tail,unary(boolean.P0,Y)),X,Y},weighted_head_build,s);
 Symbol call=term(step,X,Y);
 t=proof_as_application(proof_symm(t),boolean.P0,call,call);
 return proof_equation_symm(proof_application_instantiate_facts(t,row,state,0,NULL));
}
/* The remaining trace depends only on the input trace and number of rows,
 * never on the Boolean initial vector. This is needed when distributing
 * weighted scans over different initial vectors. */
static Theorem weighted_trace_build(void*data) {
 DefinitionState*s=data;Symbol run=require_diagram_weighted_run(s),step_op=require_diagram_weighted_step(s),
   rec=require_natural_recursion(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
   nat=require_natural(s),succ=require_successor(s),tail=require_list_tail(s),trace=unary(boolean.P0,Y),
   vectors=unary(boolean.P1,Y),va=unary(boolean.P0,vectors),vb=unary(boolean.P1,vectors),size=unary(len,X);
 FoldCons c={.s=s,.unit=term(boolean.Pair,trace,va),.tail_unit=term(boolean.Pair,trace,vb)};
 (void)list_truth(s,"bounded-induction",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
 (void)setlaw(s,"nat-recursion-successor",X,Y);(void)setlaw(s,"nat-member",X,Y);
 (void)weighted_head(s,X,Y);
 FolOperator ops[]={{run,0,2},{step_op,0,2},{rec,2,2},{len,0,1},{norm,0,1},{at,0,2},{nat,0,1},{succ,0,1},{tail,0,1}};
 FolFold folds[9];fol_operators_begin(folds,9,ops);
 Theorem da=opened(run,X,c.unit),db=opened(run,X,c.tail_unit);
 c.body=view(get_thm(da)->f,rec).y;c.tail_body=view(get_thm(db)->f,rec).y;
 Symbol b=context.Bvar0,shift=ctx_keep(context.Tail),
   pred=eq_value(unary(boolean.P0,term(rec,term(boolean.Pair,ctx_lift(c.unit),b),ctx_comp(c.body,shift))),
                 unary(boolean.P0,term(rec,term(boolean.Pair,ctx_lift(c.tail_unit),b),ctx_comp(c.tail_body,shift))));
 Theorem induction=list_truth(s,"bounded-induction",size,pred);
 ThmBody premise=view(view(get_thm(induction)->f,boolean.Impl).x,boolean.And),rest=view(premise.y,boolean.And);
 Theorem za=proof_diagonal_congruence(boolean.P0,four_color_recursion_at_zero(s,fold_state(&c,false,boolean.False))),
   zb=proof_diagonal_congruence(boolean.P0,four_color_recursion_at_zero(s,fold_state(&c,true,boolean.False)));
 Theorem base=chain(za,fol_equal(get_thm(za)->f,get_thm(zb)->f));base=chain(base,proof_symm(zb));
 Symbol q=rest.y,n=fol_witness(q,false),member=set_in(n,size);
 ThmBody e=view(get_thm(fol_evaluate(n,view(q,quantifiers.AllImpl).y))->f,boolean.Impl);Symbol g=both(member,e.x);
 Theorem nn=use(setlaw(s,"nat-member",size,n),bool_implications_conjoin(logic_from_truth(g,list_truth(s,"list-length-natural",X,Y)),logic_extract(g,member)));
 Symbol a=fold_state(&c,false,n),d=fold_state(&c,true,n),row=term(at,unary(norm,X),n);
 Theorem left=fol_object_congruence(fold_step(&c,false,n,nn),unary(boolean.P0,context.Bvar0)),
   right=fol_object_congruence(fold_step(&c,true,n,nn),unary(boolean.P0,context.Bvar0));
 Theorem ha=weighted_head(s,row,a);
 left=equal_chain(left,guarded(ha,g));
 right=equal_chain(right,guarded(weighted_head(s,row,d),g));
 Theorem ih=fol_align_conclusion(logic_extract(g,e.x),eq_value(unary(boolean.P0,a),unary(boolean.P0,d)));
 left=equal_chain(left,fol_object_congruence(ih,unary(tail,context.Bvar0)));
 left=equal_chain(left,logic_eq_symmetry(right));left=fol_align_conclusion(left,e.y);
 Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(logic_curry(left))));
 Theorem bf=fol_rewrite_reverse(guarded(base,boolean.True),predicate_value(boolean.False,pred));
 Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)),bool_implications_conjoin(bf,all));
 Theorem result=use(induction,facts);result=fol_rewrite(result,predicate_value(size,pred));
 Theorem out=chain(proof_diagonal_congruence(boolean.P0,da),exact(logic_close(result)));
 out=chain(out,proof_symm(proof_diagonal_congruence(boolean.P0,db)));fol_operators_end(folds,9);return out;
}
Theorem four_color_weighted_trace(DefinitionState*s) {
 Symbol run=require_diagram_weighted_run(s),trace=unary(boolean.P0,Y),v=unary(boolean.P1,Y),
   a=term(boolean.Pair,trace,unary(boolean.P0,v)),b=term(boolean.Pair,trace,unary(boolean.P1,v));
 return lemma_require("four-color.weighted-trace-independent.v1",(ThmBody){unary(boolean.P0,term(run,X,a)),unary(boolean.P0,term(run,X,b)),X,Y},weighted_trace_build,s);
}
/* Fusion through the bounded row fold. The one-step simulation is global;
 * no induction over four separate coordinates or concrete graph rows. */
static Theorem deterministic_run_build(void*data){
 DefinitionState*s=data;Symbol run=require_diagram_weighted_run(s),drun=require_diagram_deterministic_run(s),
  step=require_diagram_weighted_step(s),dstep=require_diagram_deterministic_step(s),embed=require_diagram_deterministic_embed(s),
  rec=require_natural_recursion(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
  nat=require_natural(s),succ=require_successor(s),size=unary(len,X);
 FoldCons c={.s=s,.unit=unary(embed,Y),.tail_unit=Y};
 (void)list_truth(s,"bounded-induction",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
 (void)setlaw(s,"nat-recursion-successor",X,Y);(void)setlaw(s,"nat-member",X,Y);
 Theorem step_law=four_color_deterministic_step(s);
 FolOperator ops[]={{run,0,2},{drun,0,2},{step,0,2},{dstep,0,2},{embed,0,1},{rec,2,2},{len,0,1},{norm,0,1},{at,0,2},{nat,0,1},{succ,0,1}};
 FolFold folds[11];fol_operators_begin(folds,11,ops);
 Theorem da=opened(run,X,c.unit),db=opened(drun,X,c.tail_unit);
 c.body=view(get_thm(da)->f,rec).y;c.tail_body=view(get_thm(db)->f,rec).y;
 Symbol b=context.Bvar0,shift=ctx_keep(context.Tail),
  pred=eq_value(term(rec,term(boolean.Pair,ctx_lift(c.unit),b),ctx_comp(c.body,shift)),
    unary(embed,term(rec,term(boolean.Pair,ctx_lift(c.tail_unit),b),ctx_comp(c.tail_body,shift))));
 Theorem induction=list_truth(s,"bounded-induction",size,pred);
 ThmBody premise=view(view(get_thm(induction)->f,boolean.Impl).x,boolean.And),rest=view(premise.y,boolean.And);
 Theorem za=four_color_recursion_at_zero(s,fold_state(&c,false,boolean.False)),
  zb=proof_diagonal_congruence(embed,four_color_recursion_at_zero(s,fold_state(&c,true,boolean.False)));
 Theorem base=chain(za,proof_symm(zb));
 Symbol q=rest.y,n=fol_witness(q,false),member=set_in(n,size);
 ThmBody e=view(get_thm(fol_evaluate(n,view(q,quantifiers.AllImpl).y))->f,boolean.Impl);Symbol g=both(member,e.x);
 Theorem nn=use(setlaw(s,"nat-member",size,n),bool_implications_conjoin(logic_from_truth(g,list_truth(s,"list-length-natural",X,Y)),logic_extract(g,member)));
 Symbol a=fold_state(&c,false,n),d=fold_state(&c,true,n),row=term(at,unary(norm,X),n);
 Theorem left=fold_step(&c,false,n,nn),right=fold_step(&c,true,n,nn);
 Theorem ih=fol_align_conclusion(logic_extract(g,e.x),eq_value(a,unary(embed,d)));
 left=equal_chain(left,fol_object_congruence(ih,term(step,ctx_lift(row),context.Bvar0)));
 left=equal_chain(left,guarded(proof_equation(proof_template_instantiate(step_law,row,d)),g));
 right=fol_object_congruence(right,unary(embed,context.Bvar0));
 left=equal_chain(left,logic_eq_symmetry(right));left=fol_align_conclusion(left,e.y);
 Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(logic_curry(left))));
 Theorem bf=fol_rewrite_reverse(guarded(base,boolean.True),predicate_value(boolean.False,pred));
 Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)),bool_implications_conjoin(bf,all));
 Theorem result=use(induction,facts);result=fol_rewrite(result,predicate_value(size,pred));
 /* A generic run(X,Y) can be the named run symbol itself. Expose that
  * boundary only here, after the induction, together with its unary length. */
 FolFold rawrun,rawlen;fol_unfold_begin(&rawrun,drun);fol_unfold_begin(&rawlen,len);
 Theorem out=chain(da,exact(logic_close(result)));out=chain(out,proof_symm(proof_diagonal_congruence(embed,db)));
 fol_fold_end(&rawlen);fol_fold_end(&rawrun);
 fol_operators_end(folds,11);return out;
}
Theorem four_color_deterministic_run(DefinitionState*s){
 Symbol run=require_diagram_weighted_run(s),drun=require_diagram_deterministic_run(s),embed=require_diagram_deterministic_embed(s);
 return lemma_require("four-color.deterministic-run.v1",(ThmBody){term(run,X,unary(embed,Y)),unary(embed,term(drun,X,Y)),X,Y},deterministic_run_build,s);
}
static Theorem scan_output_congruence(DefinitionState*s,Theorem t){
 Theorem trace=proof_diagonal_congruence(boolean.P0,t),value=proof_diagonal_congruence(boolean.P1,t);
 trace=proof_diagonal_congruence(require_list_length(s),trace);
 trace=proof_congruence(equality_axioms.Eq,trace,proof_refl(boolean.False));
 value=proof_diagonal_congruence(boolean.P0,proof_diagonal_congruence(boolean.P0,value));
 return proof_congruence(boolean.And,trace,value);
}
static Theorem deterministic_scan_build(void*data){
 DefinitionState*s=data;Symbol scan=require_diagram_weighted_scan(s),run=require_diagram_weighted_run(s),
  drun=require_diagram_deterministic_run(s),embed=require_diagram_deterministic_embed(s),accept=require_diagram_deterministic_accept(s);
 Theorem law=four_color_deterministic_run(s);
 FolOperator ops[]={{run,0,2},{drun,0,2},{embed,0,1},{accept,0,1},{require_natural_recursion(s),2,2},{require_list_length(s),0,1}};
 FolFold folds[6];fol_operators_begin(folds,6,ops);
 Symbol initial=unary(embed,Y),output=term(drun,X,Y);Theorem t=opened(scan,X,initial);
 FolFold raw;fol_unfold_begin(&raw,run);
 t=chain(t,fol_equal(get_thm(t)->f,scan_output(s,term(run,X,initial))));fol_fold_end(&raw);
 t=chain(t,scan_output_congruence(s,law));
 t=chain(t,scan_output_congruence(s,opened(embed,output,output)));
 Theorem end=opened(accept,output,output);t=chain(t,proof_symm(end));
 fol_operators_end(folds,6);return t;
}
Theorem four_color_deterministic_scan(DefinitionState*s){
 Symbol scan=require_diagram_weighted_scan(s),run=require_diagram_deterministic_run(s),embed=require_diagram_deterministic_embed(s),accept=require_diagram_deterministic_accept(s);
 return lemma_require("four-color.deterministic-scan.v1",(ThmBody){term(scan,X,unary(embed,Y)),unary(accept,term(run,X,Y)),X,Y},deterministic_scan_build,s);
}

static Symbol state_component(Symbol state,unsigned c) {
 Symbol vec=unary(boolean.P1,state),half=unary(c<2?boolean.P0:boolean.P1,vec);
 return unary(c&1?boolean.P1:boolean.P0,half);
}
/* One fixed semiring law. Leave list operations and trace selectors atomic;
 * Boolean reasoning sees the coefficients, not their set-theoretic meanings. */
static Theorem step_scale_build(void*data) {
 DefinitionState*s=data;Symbol step=require_diagram_weighted_step(s),scale=require_diagram_state_scale(s),
   c=unary(boolean.P0,Y),st=unary(boolean.P1,Y),scaled=term(scale,c,st),after=term(step,X,st),
   tail=require_list_tail(s),len=require_list_length(s),at=require_graph_apply(s),norm=require_to_list(s),succ=require_successor(s);
 FolOperator ops[]={{tail,0,1},{len,0,1},{at,0,2},{norm,0,1},{succ,0,1}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem left=opened(step,X,scaled),right=opened(scale,c,after);
 Symbol a=get_thm(left)->f,b=get_thm(right)->f;
 Theorem trace=fol_equal(unary(boolean.P0,a),unary(boolean.P0,b)),parts[4];
 Symbol trace_value=unary(boolean.P0,st),letter=term(at,unary(norm,trace_value),boolean.False),
   nonempty=unary(boolean.Not,eq_value(unary(len,trace_value),boolean.False)),letters[]={boolean.True,unary(succ,boolean.True),unary(succ,unary(succ,boolean.True))};
 for(unsigned d=0;d<4;++d){
   Symbol atoms[10]={c},sum_l=boolean.False,sum_r=boolean.False;
   for(unsigned e=3;e>0;--e){
     Symbol cond=both(nonempty,eq_value(letter,letters[e-1])),w=state_component(term(boolean.Pair,boolean.False,X),d^e),v=state_component(st,d^e);
     unsigned k=1+3*(e-1);atoms[k]=cond;atoms[k+1]=w;atoms[k+2]=v;
     Symbol l=both(cond,both(w,both(c,v))),r=both(cond,both(w,v));
     sum_l=e==3?l:term(boolean.Or,l,sum_l);sum_r=e==3?r:term(boolean.Or,r,sum_r);
   }
   Symbol target=both(c,sum_r);
   Theorem pa=fol_equal(state_component(a,d),sum_l),pb=fol_equal(state_component(b,d),target);
   parts[d]=chain(chain(pa,boolean_equation(sum_l,target,10,atoms)),proof_symm(pb));
 }
 Theorem vector=proof_congruence(boolean.Pair,proof_congruence(boolean.Pair,parts[0],parts[1]),proof_congruence(boolean.Pair,parts[2],parts[3]));
 Theorem tuple=proof_congruence(boolean.Pair,trace,vector);
 left=chain(left,fol_equal(a,get_thm(tuple)->out));left=chain(left,tuple);
 left=chain(left,fol_equal(get_thm(left)->f,b));left=chain(left,proof_symm(right));
 fol_operators_end(folds,5);return left;
}
Theorem four_color_weighted_step_scale(DefinitionState*s) {
 Symbol step=require_diagram_weighted_step(s),scale=require_diagram_state_scale(s),c=unary(boolean.P0,Y),v=unary(boolean.P1,Y);
 return lemma_require("four-color.weighted-step-scale.v1",(ThmBody){term(step,X,term(scale,c,v)),term(scale,c,term(step,X,v)),X,Y},step_scale_build,s);
}

static Theorem state_view_build(void*data) {
 EmptyRequest*r=data;DefinitionState*s=r->s;Symbol view_op=require_diagram_state_view(s),step=require_diagram_weighted_step(s),scale=require_diagram_state_scale(s);
 Symbol a=r->parameter==0?term(step,X,unary(view_op,Y)):unary(view_op,term(r->parameter==1?step:scale,X,Y)),
        b=term(r->parameter==2?scale:step,X,Y);
 FolOperator ops[]={{require_list_tail(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2},{require_successor(s),0,1}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);Theorem t=fol_equal(a,b);fol_operators_end(folds,5);return t;
}
static Theorem state_view_law(DefinitionState*s,unsigned kind,Symbol a,Symbol b) {
 Symbol view_op=require_diagram_state_view(s),step=require_diagram_weighted_step(s),scale=require_diagram_state_scale(s),op=kind==2?scale:step,
   lhs=kind==0?term(step,X,unary(view_op,Y)):unary(view_op,term(op,X,Y)),rhs=term(op,X,Y);
 char key[80];snprintf(key,sizeof(key),"four-color.weighted-view.%u.v1",kind);EmptyRequest r={s,FC_INTERPRETER_SCAN,kind};
 Theorem t=lemma_require(key,(ThmBody){lhs,rhs,X,Y},state_view_build,&r);
 if(kind==0)t=proof_as_application(proof_symm(t),step,X,unary(view_op,Y));
 else {Symbol call=term(op,X,Y);t=proof_as_application(proof_symm(t),view_op,call,call);}
 return proof_equation_symm(proof_application_instantiate_facts(t,a,b,0,NULL));
}
static Theorem weighted_scale_build(void*data) {
 DefinitionState*s=data;Symbol run=require_diagram_weighted_run(s),step_op=require_diagram_weighted_step(s),
   scale=require_diagram_state_scale(s),vo=require_diagram_state_view(s),rec=require_natural_recursion(s),
   len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),nat=require_natural(s),succ=require_successor(s),
   scalar=unary(boolean.P0,Y),state=unary(boolean.P1,Y),size=unary(len,X);
 FoldCons c={.s=s,.unit=term(scale,scalar,state),.tail_unit=state};
 (void)list_truth(s,"bounded-induction",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
 (void)setlaw(s,"nat-recursion-successor",X,Y);(void)setlaw(s,"nat-member",X,Y);
 Theorem linear=four_color_weighted_step_scale(s);
 for(unsigned i=0;i<3;++i)(void)state_view_law(s,i,X,Y);
 for(unsigned i=0;i<4;++i)proof_recipes_add_constructor((Symbol[]){run,step_op,scale,vo}[i]);
 FolOperator ops[]={{run,0,2},{step_op,0,2},{scale,0,2},{vo,0,1},{rec,2,2},{len,0,1},{norm,0,1},{at,0,2},{nat,0,1},{succ,0,1}};
 FolFold folds[10];fol_operators_begin(folds,10,ops);
 Theorem da=opened(run,X,c.unit),db=opened(run,X,c.tail_unit);
 c.body=view(get_thm(da)->f,rec).y;c.tail_body=view(get_thm(db)->f,rec).y;
 Symbol b=context.Bvar0,shift=ctx_keep(context.Tail),
   pred=eq_value(unary(vo,term(rec,term(boolean.Pair,ctx_lift(c.unit),b),ctx_comp(c.body,shift))),
                 term(scale,ctx_lift(scalar),term(rec,term(boolean.Pair,ctx_lift(c.tail_unit),b),ctx_comp(c.tail_body,shift))));
 Theorem induction=list_truth(s,"bounded-induction",size,pred);
 ThmBody premise=view(view(get_thm(induction)->f,boolean.Impl).x,boolean.And),rest=view(premise.y,boolean.And);
 Theorem base=proof_diagonal_congruence(vo,four_color_recursion_at_zero(s,fold_state(&c,false,boolean.False)));
 base=chain(base,state_view_law(s,2,scalar,state));
 Theorem zb=proof_congruence(scale,proof_refl(scalar),four_color_recursion_at_zero(s,fold_state(&c,true,boolean.False)));
 base=chain(base,proof_symm(zb));
 Symbol q=rest.y,n=fol_witness(q,false),member=set_in(n,size);
 ThmBody e=view(get_thm(fol_evaluate(n,view(q,quantifiers.AllImpl).y))->f,boolean.Impl);Symbol g=both(member,e.x);
 Theorem nn=use(setlaw(s,"nat-member",size,n),bool_implications_conjoin(logic_from_truth(g,list_truth(s,"list-length-natural",X,Y)),logic_extract(g,member)));
 Symbol a=fold_state(&c,false,n),d=fold_state(&c,true,n),row=term(at,unary(norm,X),n);
 Theorem left=fol_object_congruence(fold_step(&c,false,n,nn),unary(vo,context.Bvar0));
 left=equal_chain(left,guarded(state_view_law(s,1,row,a),g));
 left=equal_chain(left,guarded(proof_symm(state_view_law(s,0,row,a)),g));
 Theorem ih=fol_align_conclusion(logic_extract(g,e.x),eq_value(unary(vo,a),term(scale,scalar,d)));
 left=equal_chain(left,fol_object_congruence(ih,term(step_op,ctx_lift(row),context.Bvar0)));
 Symbol generic=term(scale,unary(boolean.P0,Y),unary(boolean.P1,Y));
 Theorem lin=proof_as_application(proof_symm(linear),step_op,X,generic);
 lin=proof_equation_symm(proof_application_instantiate_facts(lin,row,term(boolean.Pair,scalar,d),0,NULL));
 left=equal_chain(left,guarded(lin,g));
 left=equal_chain(left,fol_object_congruence(logic_eq_symmetry(fold_step(&c,true,n,nn)),term(scale,ctx_lift(scalar),context.Bvar0)));
 left=fol_align_conclusion(left,e.y);
 Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(logic_curry(left))));
 Theorem bf=fol_rewrite_reverse(guarded(base,boolean.True),predicate_value(boolean.False,pred));
 Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)),bool_implications_conjoin(bf,all));
 Theorem result=use(induction,facts);result=fol_rewrite(result,predicate_value(size,pred));
 Theorem out=chain(proof_diagonal_congruence(vo,da),exact(logic_close(result)));
 out=chain(out,proof_congruence(scale,proof_refl(scalar),proof_symm(db)));fol_operators_end(folds,10);return out;
}
Theorem four_color_weighted_scale(DefinitionState*s) {
 Symbol run=require_diagram_weighted_run(s),scale=require_diagram_state_scale(s),vo=require_diagram_state_view(s),c=unary(boolean.P0,Y),v=unary(boolean.P1,Y);
 return lemma_require("four-color.weighted-state-scale.v1",(ThmBody){unary(vo,term(run,X,term(scale,c,v))),term(scale,c,term(run,X,v)),X,Y},weighted_scale_build,s);
}

static Theorem scan_run(DefinitionState*s,Symbol word,Symbol state) {
 Symbol run=require_diagram_weighted_run(s),scan=require_diagram_weighted_scan(s),out=scan_output(s,X);
 Theorem d=opened(scan,word,state),expose=opened(out,term(run,word,state),Y);
 return chain(d,proof_symm(expose));
}
static Theorem scan_scale_build(void*data) {
 DefinitionState*s=data;Symbol scan=require_diagram_weighted_scan(s),run=require_diagram_weighted_run(s),scale=require_diagram_state_scale(s),vo=require_diagram_state_view(s),
   c=unary(boolean.P0,Y),v=unary(boolean.P1,Y),state=term(run,X,v),scaled=term(scale,c,v),out=scan_output(s,X);
 Theorem law=four_color_weighted_scale(s);
 FolOperator ops[]={{run,0,2},{require_list_length(s),0,1}};FolFold folds[2];fol_operators_begin(folds,2,ops);
 Theorem t=scan_run(s,X,scaled);
 Symbol seen=unary(vo,term(run,X,scaled));
 Theorem source=opened(out,term(run,X,scaled),Y),target=opened(out,seen,Y);
 t=chain(t,source);t=chain(t,fol_equal(get_thm(t)->f,get_thm(target)->f));t=chain(t,proof_symm(target));
 t=chain(t,proof_congruence(out,law,proof_refl(Y)));
 Symbol atoms[]={c,eq_value(unary(require_list_length(s),unary(boolean.P0,state)),boolean.False),state_component(state,0)};
 Symbol expanded=both(atoms[1],both(c,atoms[2]));
 t=chain(t,opened(out,term(scale,c,state),Y));
 t=chain(t,fol_equal(get_thm(t)->f,expanded));
 t=chain(t,boolean_equation(expanded,both(c,both(atoms[1],atoms[2])),3,atoms));
 Theorem expose=proof_congruence(boolean.And,proof_refl(c),opened(out,state,Y));
 t=chain(t,fol_equal(get_thm(t)->f,get_thm(expose)->f));t=chain(t,proof_symm(expose));
 t=chain(t,proof_congruence(boolean.And,proof_refl(c),proof_symm(scan_run(s,X,v))));
 fol_operators_end(folds,2);(void)scan;return t;
}
Theorem four_color_weighted_scan_scale(DefinitionState*s) {
 Symbol scan=require_diagram_weighted_scan(s),scale=require_diagram_state_scale(s),c=unary(boolean.P0,Y),v=unary(boolean.P1,Y);
 return lemma_require("four-color.weighted-scan-scale.v1",(ThmBody){term(scan,X,term(scale,c,v)),both(c,term(scan,X,v)),X,Y},scan_scale_build,s);
}
static Theorem scan_cons_build(void*data) {
 DefinitionState*s=data;Symbol run=require_diagram_weighted_run(s),step=require_diagram_weighted_step(s),out=scan_output(s,X),
   word=term(require_list_cons(s),boolean.P0,boolean.P1),next=term(step,boolean.P0,Y);
 Theorem law=four_color_weighted_cons(s);
 FolFold fold;fol_fold_begin(&fold,run);
 Theorem t=chain(scan_run(s,word,Y),proof_congruence(out,law,proof_refl(Y)));
 t=chain(t,proof_symm(scan_run(s,boolean.P1,next)));fol_fold_end(&fold);return t;
}
Theorem four_color_weighted_scan_cons(DefinitionState*s) {
 Symbol scan=require_diagram_weighted_scan(s),step=require_diagram_weighted_step(s),word=term(require_list_cons(s),boolean.P0,boolean.P1);
 return lemma_require("four-color.weighted-scan-cons.v1",(ThmBody){term(scan,word,Y),term(scan,boolean.P1,term(step,boolean.P0,Y)),X,Y},scan_cons_build,s);
}

/* A meet fold is interpreted at a support by one bounded induction. This
 * supplies a quantified edge contract without traversing graph data in C. */
static Symbol mask_test(Symbol mask,Symbol value,bool zero){return eq_value(both(mask,value),zero?boolean.False:mask);}
static Symbol all_below(Symbol count,Symbol row_predicate){return term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(count)),row_predicate);}
static Symbol fold_support_body(DefinitionState*s,Symbol row,Symbol word,Symbol mask,Symbol bits,bool zero){
 Symbol at=require_graph_apply(s),norm=require_to_list(s);
 return mask_test(ctx_lift(mask),term(row,term(at,ctx_lift(unary(norm,word)),context.Bvar0),ctx_lift(bits)),zero);
}
static Theorem fold_support_build(void*data){
 EmptyRequest*r=data;DefinitionState*s=r->s;bool zero=r->kind!=FC_INTERPRETER_CHECK;Symbol op=operation(s,r->kind,r->parameter),row=row_operation(s,r->kind,r->parameter),rec=require_natural_recursion(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),succ=require_successor(s),nat=require_natural(s),mask=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),size=unary(len,X);
 (void)boolean_support_and();(void)boolean_support_or_zero();(void)list_truth(s,"bounded-induction",X,Y);(void)list_truth(s,"list-length-natural",X,Y);(void)setlaw(s,"nat-recursion-successor",X,Y);(void)setlaw(s,"nat-member",X,Y);(void)setlaw(s,"nat-recursion-zero",X,Y);
 FolOperator ops[]={{op,0,2},{row,0,2},{rec,2,2},{len,0,1},{norm,0,1},{at,0,2},{succ,0,1},{nat,0,1}};FolFold folds[8];fol_operators_begin(folds,8,ops);
 Theorem d=opened(op,X,bits);FoldCons c={.s=s,.op=op,.row=row,.join=zero?boolean.Or:boolean.And,.unit=zero?boolean.False:boolean.True};c.body=view(get_thm(d)->f,rec).y;
 Symbol b=context.Bvar0,rp=fold_support_body(s,row,X,mask,bits,zero),run=term(rec,term(boolean.Pair,c.unit,b),ctx_comp(c.body,ctx_keep(context.Tail))),
  pred=eq_value(mask_test(ctx_lift(mask),run,zero),all_below(b,ctx_comp(rp,ctx_keep(context.Tail))));
 Theorem induction=list_truth(s,"bounded-induction",size,pred);ThmBody premise=view(view(get_thm(induction)->f,boolean.Impl).x,boolean.And),rest=view(premise.y,boolean.And);
 Theorem atzero=four_color_recursion_at_zero(s,fold_state(&c,false,boolean.False));
 Theorem base=proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(mask),atzero),proof_refl(zero?boolean.False:mask));
 base=chain(base,proof_congruence(equality_axioms.Eq,boolean_equation(both(mask,c.unit),zero?boolean.False:mask,1,&mask),proof_refl(zero?boolean.False:mask)));
 base=chain(base,proof_symm(proof_equation(eq_reflexive(zero?boolean.False:mask))));base=chain(base,proof_equation_symm(set_all_empty(rp)));
 Symbol q=rest.y,k=fol_witness(q,false),member=set_in(k,size);Theorem evaluated=fol_evaluate(k,view(q,quantifiers.AllImpl).y);ThmBody edge=view(get_thm(evaluated)->f,boolean.Impl);Symbol g=both(member,edge.x);
 Theorem nk=use(setlaw(s,"nat-member",size,k),bool_implications_conjoin(logic_from_truth(g,list_truth(s,"list-length-natural",X,Y)),logic_extract(g,member)));
 Theorem step=fol_object_congruence(fold_step(&c,false,k,nk),mask_test(ctx_lift(mask),context.Bvar0,zero));
 Symbol previous=fold_state(&c,false,k),value=term(row,term(at,unary(norm,X),k),bits);
 Theorem distribute=exact(zero?boolean_support_or_zero():boolean_support_and());distribute=proof_equation(proof_template_instantiate(distribute,term(boolean.Pair,mask,previous),value));
 step=equal_chain(step,guarded(distribute,g));
 Theorem ih=fol_align_conclusion(logic_extract(g,edge.x),eq_value(mask_test(mask,previous,zero),all_below(k,rp)));
 step=equal_chain(step,fol_object_congruence(ih,both(context.Bvar0,ctx_lift(mask_test(mask,value,zero)))));
 Theorem succdef=opened(succ,k,k);
 Theorem grow=proof_congruence(quantifiers.AllImpl,proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,succdef)),proof_refl(rp));
 grow=chain(grow,set_all_insert(k,k,rp));
 Theorem evaluation=predicate_value(k,rp);evaluation=chain(evaluation,fol_equal(get_thm(evaluation)->f,mask_test(mask,value,zero)));
 grow=chain(grow,proof_congruence(boolean.And,proof_refl(all_below(k,rp)),evaluation));
 step=equal_chain(step,guarded(proof_symm(grow),g));step=fol_align_conclusion(step,edge.y);
 Theorem all=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(logic_curry(step))));
 Theorem start=fol_rewrite_reverse(guarded(base,boolean.True),predicate_value(boolean.False,pred));
 Theorem done=use(induction,bool_implications_conjoin(logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)),bool_implications_conjoin(start,all)));
 done=fol_rewrite(done,predicate_value(size,pred));Theorem result=exact(logic_close(done));
 Theorem begin=proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(mask),d),proof_refl(zero?boolean.False:mask));result=chain(begin,result);result=chain(result,fol_equal(get_thm(result)->f,all_below(size,rp)));fol_operators_end(folds,8);return proof_equation(eq_introduce(result));
}
Theorem four_color_fold_support(DefinitionState*s,FourColorInterpreter kind,unsigned parameter){
 theory_require(kind==FC_INTERPRETER_CHECK||kind==FC_INTERPRETER_NEIGHBOR||kind==FC_INTERPRETER_COLLISION||kind==FC_INTERPRETER_SEED,"support fold kind");
 fol_prove_unary(require_list_length(s));fol_prove_unary(require_to_list(s));bool zero=kind!=FC_INTERPRETER_CHECK;
 Symbol mask=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),left=mask_test(mask,term(operation(s,kind,parameter),X,bits),zero),right=all_below(unary(require_list_length(s),X),fold_support_body(s,row_operation(s,kind,parameter),X,mask,bits,zero));
 EmptyRequest r={s,kind,parameter};char key[96];snprintf(key,sizeof(key),"four-color.fold-support.%u.%u.v1",(unsigned)kind,parameter);
 return lemma_require(key,(ThmBody){boolean.True,eq_value(left,right),X,Y},fold_support_build,&r);
}
Theorem four_color_interior_support(DefinitionState*s){return four_color_fold_support(s,FC_INTERPRETER_CHECK,0);}
Theorem four_color_vanishing_folds(DefinitionState*s){
 Theorem t=four_color_fold_support(s,FC_INTERPRETER_COLLISION,0);
 for(unsigned c=0;c<4;++c)t=conjoin_equation(t,exact(four_color_fold_support(s,FC_INTERPRETER_NEIGHBOR,c)));
 return t;
}
