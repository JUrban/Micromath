#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/snip.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol head,tail,word[2],body[2],first,n,at,edge,rec,cons,cat,len,norm,succ;
  Theorem expanded[2],normalized,length;
} Endpoints;

static Symbol p0(Symbol x) {return unary(boolean.P0,x);}
static Symbol p1(Symbol x) {return unary(boolean.P1,x);}
static Symbol pair(Symbol a,Symbol b) {return term(boolean.Pair,a,b);}
static Theorem truth(Symbol g,Theorem proof) {return logic_from_truth(g,proof_equation(proof));}
static Theorem exact(Symbol g,Theorem proof) {return truth(g,eq_introduce(proof));}
static Theorem apply(Theorem implication,Theorem premise) {
  return logic_apply(implication,fol_align_conclusion(premise,view(get_thm(implication)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b) {
  Symbol middle=view(get_thm(a)->y,equality_axioms.Eq).y,end=view(get_thm(b)->y,equality_axioms.Eq).y;
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(middle,end)));
}
static Theorem list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g) {
  return truth(g,list_truth(s,name,x,y));
}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g) {
  return truth(g,four_color_finitary_fact(s,name,x,y));
}
static Theorem set_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g) {
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem proof=proof_equation(require_set_theory_theorem(s,c));
  Theorem def=opened(require_set_theory_challenge(s,c),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(proof,def),x,y));
}
static Theorem rounded_at(Symbol witness,Symbol body) {
  Theorem evaluated=fol_evaluate(witness,body);
  Theorem round=ite_round_definition(ctx_let(witness,body));
  return proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(evaluated)->out)),evaluated);
}
static Theorem hide_at(Theorem claim,Symbol witness,Symbol body) {
  Theorem evaluated=rounded_at(witness,body);
  return fol_rewrite_reverse(fol_align_conclusion(claim,get_thm(evaluated)->f),evaluated);
}
static Symbol endpoint_block(const Endpoints *v,Symbol dart) {
  return term(v->cons,dart,term(v->cons,term(v->at,v->edge,dart),boolean.False));
}
static Symbol run_at(const Endpoints *v,unsigned side,Symbol k) {
  return term(v->rec,pair(boolean.False,k),v->body[side]);
}
static Symbol endpoint_at(const Endpoints *v,unsigned side,Symbol k) {
  return term(v->at,unary(v->norm,v->word[side]),k);
}
static Theorem move_block(const Endpoints *v,Theorem equality) {
  Symbol b=context.Bvar0,mate=term(v->at,ctx_lift(v->edge),b);
  return fol_object_congruence(equality,term(v->cons,b,term(v->cons,mate,boolean.False)));
}
static Theorem fold_changed(const Endpoints *v,unsigned side,Symbol i,Theorem number) {
  Symbol g=get_thm(number)->x,old=run_at(v,side,i);
  Theorem formula=set_law(v->s,"nat-recursion-successor",pair(boolean.False,i),v->body[side],g);
  Theorem step=apply(formula,number);
  Theorem value=exact(g,fol_value(pair(i,old),v->body[side]));
  Theorem combined=chain(step,value);
  Symbol next=run_at(v,side,unary(v->succ,i)),append=term(v->cat,old,endpoint_block(v,endpoint_at(v,side,i)));
  return fol_align_conclusion(combined,eq_value(next,append));
}
static Theorem cons_access(const Endpoints *v,Symbol index,Theorem known,bool head) {
  Symbol g=get_thm(known)->x,b=context.Bvar0;
  Theorem readable=fol_object_congruence(logic_weaken(g,v->normalized),term(v->at,b,ctx_lift(index)));
  Theorem ends=head?list(v->s,"list-cons-head",v->head,v->tail,g):
    apply(list(v->s,"list-cons-tail-value",pair(v->head,v->tail),index,g),known);
  if(!head)readable=fol_object_congruence(logic_weaken(g,v->normalized),term(v->at,b,ctx_lift(unary(v->succ,index))));
  return chain(readable,ends);
}
static Theorem norm_cons(const Endpoints *v,Symbol head,Symbol tail,Symbol g) {
  Theorem typed=list(v->s,"list-cons-valid",head,tail,g);
  return apply(list(v->s,"to-list-identity",term(v->cons,head,tail),Y,g),typed);
}
static Theorem fold_base(const Endpoints *v,Symbol g) {
  Symbol zero=boolean.False,b=context.Bvar0,tail=term(v->cons,term(v->at,v->edge,v->head),zero);
  Theorem natural=set_law(v->s,"nat-zero",X,Y,g);
  Theorem firstZero=set_law(v->s,"nat-recursion-zero",zero,v->body[0],g);
  Theorem secondZero=set_law(v->s,"nat-recursion-zero",zero,v->body[1],g);
  Theorem one=fold_changed(v,0,zero,natural);
  Theorem moved=cons_access(v,zero,natural,true),block=move_block(v,moved);
  Theorem concat=logic_eq_congruence(boolean.Pair,firstZero,block);
  Theorem evaluated=fol_object_congruence(concat,term(v->cat,p0(b),p1(b)));
  Theorem left=chain(chain(one,evaluated),list(v->s,"list-concat-empty-left",v->first,Y,g));
  Theorem right=fol_object_congruence(secondZero,term(v->cat,ctx_lift(v->first),b));
  right=chain(right,list(v->s,"list-concat-empty-right",v->first,Y,g));
  right=chain(right,norm_cons(v,v->head,tail,g));
  left=chain(left,norm_cons(v,v->head,tail,g));
  return chain(left,logic_eq_symmetry(right));
}
static Theorem fold_successor(const Endpoints *v,Symbol i,Theorem idx,Theorem previous) {
  Symbol g=get_thm(idx)->x,b=context.Bvar0,k=unary(v->succ,i);
  Theorem n=apply(set_law(v->s,"nat-member",v->n,i,g),bool_implications_conjoin(logic_weaken(g,v->length),idx));
  Theorem next=apply(set_law(v->s,"nat-successor",i,Y,g),n);
  Theorem left=fold_changed(v,0,k,next),right=fold_changed(v,1,i,n);
  Symbol tail=run_at(v,1,i),prefix=term(v->cat,v->first,tail),block=endpoint_block(v,endpoint_at(v,1,i));
  previous=fol_align_conclusion(previous,eq_value(run_at(v,0,k),prefix));
  Theorem shifted=move_block(v,cons_access(v,i,idx,false));
  Theorem replaced=logic_eq_congruence(boolean.Pair,previous,shifted);
  Theorem equality=fol_object_congruence(replaced,term(v->cat,p0(b),p1(b)));
  Theorem combined=chain(chain(left,equality),list(v->s,"list-concat-assoc",pair(v->first,tail),block,g));
  Theorem evaluated=fol_object_congruence(right,term(v->cat,ctx_lift(v->first),b));
  return chain(combined,logic_eq_symmetry(evaluated));
}

static Theorem contract_endpoints_cons(DefinitionState *s) {
  Symbol g=boolean.True,ends=require_map_contract_darts(s),m=X,h=p0(Y),r=p1(Y),b=context.Bvar0;
  Endpoints v={.s=s,.head=h,.tail=r,.at=require_graph_apply(s),.edge=unary(require_map_edge(s),m),
    .rec=require_natural_recursion(s),.cons=require_list_cons(s),.cat=require_list_concat(s),
    .len=require_list_length(s),.norm=require_to_list(s),.succ=require_successor(s)};
  v.word[0]=term(v.cons,h,r);
  v.word[1]=r;
  v.first=endpoint_block(&v,h);
  v.n=unary(v.len,r);
  v.length=list(s,"list-length-natural",r,Y,g);
  v.normalized=norm_cons(&v,h,r,g);
  for(unsigned i=0;i<2;++i){
    v.expanded[i]=opened(ends,m,v.word[i]);
    v.body[i]=view(get_thm(v.expanded[i])->f,v.rec).y;
  }
  Symbol env=ctx_keep(context.Tail);
  Symbol lhs=term(v.rec,pair(boolean.False,unary(v.succ,b)),ctx_comp(v.body[0],env));
  Symbol rhs=term(v.cat,ctx_lift(v.first),term(v.rec,pair(boolean.False,b),ctx_comp(v.body[1],env)));
  Symbol predicate=eq_value(lhs,rhs);
  Theorem induction=list(s,"bounded-induction",v.n,predicate,g);
  ThmBody law=view(get_thm(induction)->y,boolean.Impl),data=view(law.x,boolean.And),rest=view(data.y,boolean.And);
  Symbol q=rest.y,i=fol_witness(q,false);
  ThmBody at=view(get_thm(fol_evaluate(i,fol_body(q,false)))->f,boolean.Impl);
  ThmBody implication=view(at.y,boolean.Impl);
  Symbol under=both(both(g,at.x),implication.x);
  Theorem step=fold_successor(&v,i,fol_align_conclusion(logic_extract(under,at.x),set_in(i,v.n)),
    logic_and_right(logic_assume(under)));
  Theorem rows=fol_all_intro(q,logic_curry(logic_curry(fol_align_conclusion(step,implication.y))));
  Theorem base=fol_align_conclusion(hide_at(fold_base(&v,g),boolean.False,predicate),rest.x);
  Theorem result=apply(induction,bool_implications_conjoin(v.length,bool_implications_conjoin(base,rows)));
  Theorem evaluated=rounded_at(v.n,predicate);
  result=fol_rewrite(fol_align_conclusion(result,get_thm(evaluated)->out),evaluated);

  Symbol naturalNext=require_natural_successor(s),norm=require_to_nat(s);
  const DefinitionChallenge *identity=arithmetic_challenge("to-nat-identity");
  Theorem ar=proof_equation(require_arithmetic_theorem(s,identity));
  Theorem stmt=opened(definition_require(s,&identity->recipe),X,Y);
  Theorem lawNorm=truth(g,proof_template_instantiate(proof_trans(ar,stmt),v.n,Y));
  Theorem normal=apply(lawNorm,v.length);
  normal=fol_align_conclusion(normal,eq_value(unary(norm,v.n),v.n));
  Theorem native=chain(exact(g,opened(naturalNext,v.n,v.n)),fol_object_congruence(normal,unary(v.succ,b)));
  Theorem len=chain(list(s,"list-cons-length",h,r,g),native);
  Theorem move=fol_object_congruence(len,term(v.rec,pair(boolean.False,b),ctx_comp(v.body[0],env)));
  Symbol direct=run_at(&v,0,unary(v.succ,v.n));
  move=fol_align_conclusion(move,eq_value(get_thm(v.expanded[0])->f,direct));
  result=chain(chain(exact(g,v.expanded[0]),move),result);
  Theorem fold=proof_congruence(v.cat,proof_refl(v.first),proof_symm(v.expanded[1]));
  result=chain(result,exact(g,fold));
  return logic_close(result);
}

static Theorem contract_endpoints_list(DefinitionState *s) {
  Symbol g=boolean.True,b=context.Bvar0,ends=require_map_contract_darts(s),type=require_is_list(s);
  Endpoints v={.s=s,.at=require_graph_apply(s),.edge=unary(require_map_edge(s),X),
    .rec=require_natural_recursion(s),.cons=require_list_cons(s),.cat=require_list_concat(s),
    .len=require_list_length(s),.norm=require_to_list(s),.succ=require_successor(s)};
  Theorem expansion=opened(ends,X,Y);
  v.body[0]=view(get_thm(expansion)->f,v.rec).y;
  v.n=unary(v.len,Y);
  v.word[0]=Y;
  Symbol expression=term(v.rec,pair(boolean.False,b),ctx_comp(v.body[0],ctx_keep(context.Tail)));
  Theorem length=list(s,"list-length-natural",Y,Y,g);
  Symbol reduced=get_thm(expansion)->f;
  Symbol zero=eq_value(v.n,boolean.False),yes=both(g,zero),no=both(g,unary(boolean.Not,zero));
  Theorem count=logic_and_right(logic_assume(yes));
  Theorem initial=chain(fol_object_congruence(count,expression),set_law(s,"nat-recursion-zero",boolean.False,v.body[0],yes));
  initial=fol_align_conclusion(initial,eq_value(reduced,boolean.False));
  Theorem base=fol_object_congruence(initial,unary(type,b));
  base=logic_eq_rewrite(fol_align_conclusion(list(s,"list-empty",X,Y,yes),view(get_thm(base)->y,equality_axioms.Eq).y),logic_eq_symmetry(base));

  Theorem data=bool_implications_conjoin(logic_weaken(no,length),logic_and_right(logic_assume(no)));
  Theorem pred=apply(set_law(s,"nat-predecessor",v.n,Y,no),data);
  Theorem previous=logic_eq_symmetry(logic_and_right(pred));
  Symbol i=unary(sets.Bigunion,v.n),block=endpoint_block(&v,endpoint_at(&v,0,i)),appended=term(v.cat,run_at(&v,0,i),block);
  Theorem step=chain(fol_object_congruence(previous,expression),fold_changed(&v,0,i,logic_and_left(pred)));
  step=fol_align_conclusion(step,eq_value(reduced,appended));
  Theorem typed=fol_object_congruence(step,unary(type,b));
  Theorem valid=list(s,"list-concat-valid",run_at(&v,0,i),block,no);
  Theorem positive=logic_eq_rewrite(fol_align_conclusion(valid,view(get_thm(typed)->y,equality_axioms.Eq).y),logic_eq_symmetry(typed));
  Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(zero))),base,positive);
  return logic_close(fol_rewrite_reverse(result,proof_diagonal_congruence(type,expansion)));
}

static Theorem contract_endpoints_range(DefinitionState *s) {
  Symbol g=boolean.True,b=context.Bvar0,ends=require_map_contract_darts(s),at=require_graph_apply(s);
  Symbol h=p0(Y),t=p1(Y),m=term(at,unary(require_map_edge(s),X),h);
  Symbol cons=require_list_cons(s),range=require_function_image(s),one=require_list_singleton(s);
  Symbol mate=term(cons,m,boolean.False),two=term(cons,h,mate),tail=term(ends,X,t);
  Theorem consLaw=fact(s,"contract-endpoints-cons",X,Y,g);
  Theorem moved=fol_object_congruence(consLaw,unary(range,b));
  Theorem append=list(s,"list-concat-image",two,tail,g);

  Theorem normal=list(s,"to-list-identity",mate,Y,g);
  normal=apply(normal,list(s,"list-cons-valid",m,boolean.False,g));
  Theorem twoValues=exact(g,list_cons_image(s,h,mate));
  Theorem rangeNorm=fol_object_congruence(normal,unary(range,b));
  Theorem mateDef=exact(g,opened(cons,m,boolean.False));
  mateDef=chain(mateDef,list(s,"list-concat-empty-right",unary(one,m),Y,g));
  Theorem single=apply(list(s,"to-list-identity",unary(one,m),Y,g),list(s,"list-singleton-valid",m,Y,g));
  Theorem mateImage=fol_object_congruence(chain(mateDef,single),unary(range,b));
  mateImage=chain(chain(rangeNorm,mateImage),list(s,"list-singleton-image",m,Y,g));
  Theorem pairValues=chain(twoValues,fol_object_congruence(mateImage,set_union2(ctx_lift(set_singleton(h)),b)));
  pairValues=chain(pairValues,exact(g,set_union_singletons(h,m)));

  Theorem prefix=apply(list(s,"to-list-identity",two,Y,g),list(s,"list-cons-valid",h,mate,g));
  Theorem residue=apply(list(s,"to-list-identity",tail,Y,g),fact(s,"contract-endpoints-list",X,t,g));
  Theorem old=chain(fol_object_congruence(prefix,unary(range,b)),pairValues);
  Theorem rest=fol_object_congruence(residue,unary(range,b));
  Theorem fields=logic_eq_congruence(boolean.Pair,old,rest);
  Theorem finish=fol_object_congruence(fields,set_union2(p0(b),p1(b)));
  return logic_close(chain(chain(moved,append),finish));
}

#include "contract-sparse.inc"
#include "contract-sparse-map.inc"
#include "contract-endpoint-support.inc"
#include "contract-endpoint-invariance.inc"
#include "contract-endpoint-transport.inc"
#include "contract-residual-word.inc"
#include "contract-residual-endpoints.inc"

Theorem four_color_contract_endpoints(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"map-contract-residual-word"))return theory_scratch_return(mark,build_residual_word(s,target));
  if(!strcmp(name,"map-contract-residual-endpoints"))return theory_scratch_return(mark,build_residual_endpoints(s,target));
  bool cons=!strcmp(name,"contract-endpoints-cons"),listShape=!strcmp(name,"contract-endpoints-list");
  bool normalized=!strcmp(name,"contract-endpoints-normalized"),support=!strcmp(name,"contract-endpoints-support");
  bool edge=!strcmp(name,"contract-endpoints-edge");
  bool mapped=!strcmp(name,"contract-endpoints-map");
  const char *const laws[]={"bounded-induction","list-length-natural","list-cons-length","list-cons-head",
    "list-cons-tail-value","list-cons-valid","list-concat-valid","list-empty","to-list-identity",
    "list-concat-empty-left","list-concat-empty-right","list-concat-assoc","list-concat-image",
    "list-singleton-valid","list-singleton-image","to-list-idempotent","list-length-normalized"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
  const char *const rules[]={"nat-zero","nat-member","nat-successor","nat-predecessor","nat-recursion-zero","nat-recursion-successor"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(s,rules[i],X,Y,boolean.True);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  if(!cons&&!listShape&&!normalized&&!support&&!edge&&!mapped){
    (void)four_color_finitary_fact(s,"contract-endpoints-cons",X,Y);
    (void)four_color_finitary_fact(s,"contract-endpoints-list",X,Y);
    (void)list_cons_image(s,X,Y);
  }
  if(support){
    const char *const facts[]={"contract-endpoints-empty","contract-endpoints-range","contract-endpoints-normalized"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    (void)list_truth(s,"list-structural-induction",X,Y);
    (void)list_truth(s,"list-cons-normalized",X,Y);
    (void)list_cons_image(s,X,Y);
  }
  if(edge){
    (void)four_color_finitary_fact(s,"contract-endpoints-support",X,Y);
    (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
  }
  if(mapped){
    const char *const facts[]={"contract-endpoints-empty","contract-endpoints-cons"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    const char *const listRules[]={"list-structural-induction","list-cons-normalized","list-map-cons","list-map-empty","list-map-concat"};
    for(unsigned i=0;i<sizeof(listRules)/sizeof(*listRules);++i)(void)list_truth(s,listRules[i],X,Y);
    (void)list_cons_image(s,X,Y);
  }
  FolOperator ops[]={{require_map_contract_darts(s),0,2},{require_natural_recursion(s),2,2},
    {require_graph_apply(s),0,2},{require_map_edge(s),0,1},{require_to_list(s),0,1},
    {require_list_length(s),0,1},{require_is_list(s),0,1},{require_list_cons(s),0,2},
    {require_list_concat(s),0,2},{require_list_singleton(s),0,1},{require_function_image(s),0,1},
    {require_natural(s),0,1},{require_successor(s),0,1},{require_natural_successor(s),0,1},{sets.Image,2,2},
    {require_map_plain(s),0,1},{require_map_darts(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},
    {require_list_map(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolFold functionData,imageData,mapData;
  if(listShape)fol_fold_function_data_begin(&functionData,require_natural_recursion(s));
  if(support)fol_fold_function_data_begin(&imageData,sets.Image);
  if(mapped)fol_fold_function_data_begin(&mapData,require_list_map(s));
  Theorem result;
  if(cons)result=contract_endpoints_cons(s);
  else if(listShape)result=contract_endpoints_list(s);
  else if(normalized)result=contract_endpoints_normalized(s);
  else if(support)result=contract_endpoint_support(s);
  else if(edge){
    ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(endpoint_edge_invariance(s,logic_assume(law.x)),law.y);
  }
  else if(mapped){
    ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    Theorem input=logic_assume(law.x);
    Theorem induction=contract_endpoint_map(s,logic_and_left(input));
    result=fol_align_conclusion(apply(induction,logic_and_right(input)),law.y);
  }
  else result=contract_endpoints_range(s);
  ThmBody thm=*get_thm(proof_equation(result));
  Theorem targetDef=opened(target,X,Y);
  Theorem checked=proof_trans(proof_equation(result),fol_equal(thm.f,get_thm(targetDef)->f));
  if(mapped)fol_fold_end(&mapData);
  if(support)fol_fold_end(&imageData);
  if(listShape)fol_fold_end(&functionData);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,checked);
}

Theorem four_color_contract_sparse(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  bool indices=!strcmp(name,"map-sparse-index"),mapped=!strcmp(name,"map-sparse-map");
  (void)list_truth(s,"list-length-normalized",X,Y);
  if(mapped){
    const char *const laws[]={"list-map-valid","list-map-image","list-map-length","list-map-value","to-list-valid","to-list-identity","list-length-valid"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
    (void)four_color_finitary_fact(s,"map-sparse-index",X,Y);
    (void)fun_graph_injective(s,X,Y);
  }
  if(!indices&&!mapped){
    const char *const deps[]={"map-sparse-index","map-permutations","orbit-equal","orbit-self"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }
  FolOperator ops[]={{require_map_sparse(s),0,2},{require_map_darts(s),0,1},{require_map_node(s),0,1},
    {require_map_node_orbit(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_function_graph(s),2,2},{require_graph_apply(s),0,2},{require_function_image(s),0,1},
    {require_function(s),0,1},{require_inverse(s),0,1},{require_injective_function(s),0,1},
    {require_finite_orbit(s),0,2},{require_permutation_on(s),0,2},{require_list_map(s),2,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolFold mapData;
  if(mapped)fol_fold_function_data_begin(&mapData,require_list_map(s));
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  Theorem result=mapped?sparse_map(s,input):indices?sparse_indices(s,input):sparse_range_separated(s,input);
  result=fol_align_conclusion(result,law.y);
  if(mapped)fol_fold_end(&mapData);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
