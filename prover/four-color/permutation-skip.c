#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol d,p,z,live,graph,inverse,skipInverse,at,operation,carrier,closed;
  Symbol input,body,definitionGraph,test;
  Theorem def,permutation,zIn,injective,domain,image;
} Skip;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol p){return unary(boolean.P0,p);}
static Symbol p1(Symbol p){return unary(boolean.P1,p);}
static Symbol neg(Symbol p){return unary(boolean.Not,p);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem input,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem chain(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}

static Theorem rewrite(Theorem premise,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem at_argument(const Skip *v,Symbol graph,Symbol a,Symbol b,Theorem equal){
  Theorem result=fol_object_congruence(equal,term(v->at,ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(result,eq_value(term(v->at,graph,a),term(v->at,graph,b)));
}

static Theorem in_set(Theorem in,Theorem equal,Symbol x){
  return rewrite(in,logic_eq_argument(sets.In,logic_weaken(get_thm(in)->x,equal),x,true));
}

static Theorem in_point(Theorem in,Theorem equal,Symbol d){
  return rewrite(in,logic_eq_argument(sets.In,logic_weaken(get_thm(in)->x,equal),d,false));
}

static Theorem not_point(Theorem absent,Theorem equal,Symbol z){
  Theorem test=logic_eq_argument(equality_axioms.Eq,equal,z,false);
  return rewrite(absent,logic_eq_congruence(boolean.Not,test,test));
}

static Theorem align_application(const Skip *v,Theorem law,Symbol result){
  FolFold raw;
  fol_unfold_begin(&raw,v->at);
  Theorem aligned=fol_align_conclusion(law,result);
  fol_fold_end(&raw);
  return aligned;
}

static Skip skip_data(DefinitionState *s,Symbol data){
  Symbol d=p0(data),tail=p1(data),p=p0(tail),z=p1(tail),at=require_graph_apply(s);
  Symbol op=require_permutation_skip(s),carrier=require_delete_dart_carrier(s),dp=pair(d,p);
  Symbol live=term(carrier,d,z),graph=term(op,dp,z),inverse=fun_inverse(p);
  Symbol binder=context.Bvar0,value=term(at,ctx_lift(p),binder),removed=ctx_lift(z);
  Symbol body=ite(eq_value(value,removed),ctx_lift(term(at,p,z)),value);
  Symbol constructed=fun_graph(s,live,body);
  Theorem def=opened(op,dp,z);
  def=proof_trans(def,fol_equal(get_thm(def)->f,constructed));
  return (Skip){.s=s,.d=d,.p=p,.z=z,.live=live,.graph=graph,.inverse=inverse,
    .skipInverse=term(op,pair(d,inverse),z),.at=at,.operation=op,.carrier=carrier,
    .closed=require_closed_under(s),.input=data,.body=body,.definitionGraph=constructed,
    .test=neg(eq_value(context.Bvar0,ctx_lift(z))),.def=def};
}

static void skip_permutation_data(Skip *v,Theorem guard){
  DefinitionState *s=v->s;
  v->permutation=logic_and_left(guard);
  v->zIn=logic_and_right(guard);
  Theorem rule=opened(require_permutation_on(s),v->d,v->p);
  Theorem parts=fol_rewrite(v->permutation,rule);
  v->injective=fol_align_conclusion(logic_and_left(parts),fun_injective(v->p));
  v->domain=fol_align_conclusion(logic_and_left(logic_and_right(parts)),eq_value(fun_domain(v->p),v->d));
  v->image=fol_align_conclusion(logic_and_right(logic_and_right(parts)),eq_value(fun_image(v->p),v->d));
}

static Theorem delete_member(const Skip *v,Symbol d,Symbol x){
  Theorem definition=opened(v->carrier,d,v->z);
  Theorem selected=proof_congruence(sets.In,proof_refl(x),definition);
  Theorem body=fol_evaluate(x,v->test);
  Theorem access=set_select_membership(x,d,v->test);
  return proof_trans(proof_trans(selected,access),proof_congruence(boolean.And,proof_refl(set_in(x,d)),body));
}

static Theorem live_member(const Skip *v,Symbol x){return delete_member(v,v->d,x);}

static Theorem live_subset(const Skip *v,Symbol g){
  Theorem definition=opened(v->carrier,v->d,v->z);
  return fol_rewrite_reverse(truth(g,set_select_subset(v->d,v->test)),
    proof_congruence(sets.Subset,definition,proof_refl(v->d)));
}

static Theorem read_skip(const Skip *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,a=term(v->at,v->p,x),b=term(v->at,v->p,v->z);
  Symbol choice=ite(eq_value(a,v->z),b,a);
  Theorem read=compose(in,fun_graph_value(v->s,v->live,v->body,x));
  read=align_application(v,read,eq_value(term(v->at,v->definitionGraph,x),choice));
  Theorem definition=proof_congruence(v->at,v->def,proof_refl(x));
  return chain(truth(g,eq_introduce(definition)),read);
}

static Theorem skip_at(const Skip *v,Symbol p,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,data=pair(v->d,pair(p,v->z));
  Theorem law=four_color_finitary_fact(v->s,"permutation-skip-value",data,x);
  return apply(truth(g,law),in);
}

Theorem four_color_walkup_choose(Symbol test,Symbol yes,Symbol no,bool first,Theorem condition){
  Symbol gate=first?test:neg(test),value=first?yes:no;
  Theorem selection;
  if(first){
    selection=proof_trans(ite_same_then(gate,yes,no,yes),ite_diagonal(gate,yes));
  }else{
    selection=ite_rewrite(proof_refl(gate),proof_symm(ite_swap(test,no,yes)),proof_refl(no));
    selection=proof_trans(selection,ite_same_then(gate,no,yes,no));
    selection=proof_trans(selection,ite_diagonal(gate,no));
  }
  Theorem rule=conditional_predicate_with_round(conditional_selection(gate,ite(test,yes,no),value,selection),
    logic_proposition(gate));
  return compose(condition,rule);
}

static Theorem branch_value(const Skip *v,Symbol p,Symbol x,Theorem in,Theorem condition,bool bypass){
  Symbol here=term(v->at,p,x),jump=term(v->at,p,v->z);
  return chain(skip_at(v,p,x,in),four_color_walkup_choose(eq_value(here,v->z),jump,here,bypass,condition));
}

static Theorem p_value_in(const Skip *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,p=v->p;
  Theorem domain=in_set(in,logic_eq_symmetry(v->domain),x);
  Theorem function=logic_and_left(logic_weaken(g,v->injective));
  Theorem read=compose(bool_implications_conjoin(function,domain),fun_apply_range(p,x));
  read=align_application(v,read,set_in(term(v->at,p,x),fun_image(p)));
  return in_set(read,v->image,term(v->at,p,x));
}

static Theorem p_injective(const Skip *v,Symbol x,Symbol y,Theorem inX,Theorem inY,Theorem value){
  Symbol g=get_thm(value)->x;
  Theorem xDomain=in_set(inX,logic_eq_symmetry(v->domain),x);
  Theorem yDomain=in_set(inY,logic_eq_symmetry(v->domain),y);
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->injective),bool_implications_conjoin(
    bool_implications_conjoin(xDomain,yDomain),value));
  FolFold raw;
  fol_unfold_begin(&raw,v->at);
  Theorem equal=compose(input,fun_injective_values(v->p,x,y));
  fol_fold_end(&raw);
  return fol_align_conclusion(equal,eq_value(x,y));
}

static Theorem avoid_last(Theorem positive,Theorem negative,Symbol test){
  Theorem failure=logic_curry(logic_contradiction(positive,negative,boolean.False));
  return fol_rewrite(failure,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem closed_at(const Skip *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,z=v->z,p=v->p,at=v->at,px=term(at,p,x),pz=term(at,p,z);
  Symbol out=term(at,v->graph,x),hit=eq_value(px,z),yes=both(g,hit),no=both(g,neg(hit));
  Theorem parts=fol_rewrite(in,live_member(v,x)),old=logic_and_left(parts),different=logic_and_right(parts);
  Symbol bad=eq_value(pz,z),bothHit=both(yes,bad);
  Theorem first=logic_extract(bothHit,hit),second=logic_extract(bothHit,bad);
  Theorem equal=p_injective(v,x,z,logic_weaken(bothHit,old),logic_weaken(bothHit,v->zIn),
    chain(first,logic_eq_symmetry(second)));
  Theorem notFixed=avoid_last(equal,logic_weaken(bothHit,different),bad);
  Theorem pzIn=p_value_in(v,z,logic_weaken(yes,v->zIn));
  Theorem a=fol_rewrite_reverse(bool_implications_conjoin(pzIn,notFixed),live_member(v,pz));
  Theorem pxIn=p_value_in(v,x,logic_weaken(no,old));
  Theorem b=fol_rewrite_reverse(bool_implications_conjoin(pxIn,logic_and_right(logic_assume(no))),live_member(v,px));
  Theorem one=branch_value(v,p,x,logic_weaken(yes,in),logic_and_right(logic_assume(yes)),true);
  Theorem two=branch_value(v,p,x,logic_weaken(no,in),logic_and_right(logic_assume(no)),false);
  a=in_point(a,logic_eq_symmetry(one),v->live);
  b=in_point(b,logic_eq_symmetry(two),v->live);
  return fol_align_conclusion(logic_or_cases(truth(g,proof_symm(bool_or_complement(hit))),a,b),set_in(out,v->live));
}

static Theorem p_round_trip(const Skip *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,px=term(v->at,v->p,x),actual=term(v->at,v->inverse,px);
  Theorem domain=in_set(in,logic_eq_symmetry(v->domain),x);
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->injective),domain);
  FolFold raw;fol_unfold_begin(&raw,v->at);
  Theorem result=compose(input,fun_inverse_value(v->p,x));
  result=fol_align_conclusion(result,eq_value(actual,x));
  fol_fold_end(&raw);
  return result;
}

static Theorem skip_closed_law(const Skip *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->permutation),logic_weaken(g,v->zIn));
  Theorem law=four_color_finitary_fact(v->s,"permutation-skip-closed",v->input,x);
  return apply(truth(g,law),bool_implications_conjoin(data,in));
}

static Theorem left_inverse_case(const Skip *v,Symbol x,Theorem in,Theorem survives,Symbol test,bool hit){
  Symbol outer=get_thm(in)->x,p=v->p,q=v->inverse,z=v->z,at=v->at;
  Symbol g=both(outer,hit?test:neg(test)),px=term(at,p,x),out=term(at,v->graph,x);
  Symbol target=hit?term(at,p,z):px;
  Theorem condition=logic_and_right(logic_assume(g));
  Theorem old=fol_rewrite(logic_weaken(g,in),live_member(v,x)),xIn=logic_and_left(old);
  Theorem value=branch_value(v,p,x,logic_weaken(g,in),condition,hit);
  Theorem targetIn=in_point(logic_weaken(g,survives),value,v->live);
  Theorem undo=p_round_trip(v,x,xIn),read;
  if(hit){
    Theorem edge=p_round_trip(v,z,logic_weaken(g,v->zIn));
    Theorem substitute=at_argument(v,q,px,z,condition);
    read=branch_value(v,q,target,targetIn,edge,true);
    read=chain(read,chain(logic_eq_symmetry(substitute),undo));
  }else{
    Theorem different=not_point(logic_and_right(old),logic_eq_symmetry(undo),z);
    read=branch_value(v,q,target,targetIn,different,false);
    read=chain(read,undo);
  }
  return chain(at_argument(v,v->skipInverse,out,target,value),read);
}

static Theorem left_inverse(const Skip *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,test=eq_value(term(v->at,v->p,x),v->z);
  Theorem survives=skip_closed_law(v,x,in);
  Theorem yes=left_inverse_case(v,x,in,survives,test,true);
  Theorem no=left_inverse_case(v,x,in,survives,test,false);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
}

static Theorem skip_left_law(const Skip *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->permutation),logic_weaken(g,v->zIn));
  Theorem law=four_color_finitary_fact(v->s,"permutation-skip-left-inverse",v->input,x);
  return apply(truth(g,law),bool_implications_conjoin(data,in));
}

typedef struct { Theorem function,domain; } SkipGraph;

static SkipGraph skip_graph_shape(const Skip *v,Symbol g){
  DefinitionState *s=v->s;
  Theorem openedGraph=truth(g,eq_introduce(v->def));
  Theorem change=fol_object_congruence(logic_eq_symmetry(openedGraph),fun_function(context.Bvar0));
  Theorem function=rewrite(truth(g,fun_graph_function(s,v->live,v->body)),change);
  Theorem left=fol_object_congruence(openedGraph,fun_domain(context.Bvar0));
  Theorem domain=chain(left,truth(g,fun_graph_domain(s,v->live,v->body)));
  return (SkipGraph){
    .function=fol_align_conclusion(function,fun_function(v->graph)),
    .domain=fol_align_conclusion(domain,eq_value(fun_domain(v->graph),v->live))
  };
}

static Theorem skip_graph_injective(const Skip *v,const SkipGraph *graph){
  Symbol g=get_thm(graph->domain)->x,p=v->graph,d=fun_domain(p);
  Symbol every=fun_value_injectivity(p),pairOfPoints=fol_witness(every,false);
  Symbol x=p0(pairOfPoints),y=p1(pairOfPoints);
  Symbol parents=both(g,both(set_in(x,d),set_in(y,d)));
  Symbol px=term(v->at,p,x),py=term(v->at,p,y);
  Symbol local=both(parents,eq_value(fun_apply(p,x),fun_apply(p,y)));
  Theorem xIn=in_set(logic_extract(local,set_in(x,d)),graph->domain,x);
  Theorem yIn=in_set(logic_extract(local,set_in(y,d)),graph->domain,y);
  Theorem same=align_application(v,logic_and_right(logic_assume(local)),eq_value(px,py));
  Theorem viaInverse=at_argument(v,v->skipInverse,px,py,same);
  Theorem left=skip_left_law(v,x,xIn),right=skip_left_law(v,y,yIn);
  Theorem equal=chain(chain(logic_eq_symmetry(left),viaInverse),right);
  Theorem values=fol_all_intro(every,logic_curry(logic_curry(equal)));
  return apply(truth(g,fun_injective_from_values(p)),bool_implications_conjoin(graph->function,values));
}

static Theorem skip_graph_image_bound(const Skip *v,const SkipGraph *graph){
  Symbol g=get_thm(graph->domain)->x,p=v->graph,d=fun_domain(p),b=context.Bvar0;
  Symbol all=quant_all_implies(set_in(b,ctx_lift(d)),set_in(fun_apply(ctx_lift(p),b),ctx_lift(v->live)));
  Symbol x=fol_witness(all,false),local=both(g,set_in(x,d));
  Theorem in=in_set(logic_and_right(logic_assume(local)),graph->domain,x);
  Theorem closed=skip_closed_law(v,x,in);
  closed=align_application(v,closed,set_in(fun_apply(p,x),v->live));
  Theorem values=fol_all_intro(all,logic_curry(closed));
  Theorem input=bool_implications_conjoin(graph->function,values);
  return apply(truth(g,fun_range_subset(p,v->live)),input);
}

static Theorem skip_valid(const Skip *v,Theorem finite){
  DefinitionState *s=v->s;
  Symbol g=get_thm(finite)->x,op=require_finite(s);
  const SkipGraph graph=skip_graph_shape(v,g);
  Theorem injective=skip_graph_injective(v,&graph);
  Theorem bound=skip_graph_image_bound(v,&graph);
  Theorem smaller=apply(truth(g,cardinal_truth(s,"finite-subset",v->live,v->d)),
    bool_implications_conjoin(finite,live_subset(v,g)));
  smaller=fol_align_conclusion(smaller,unary(op,v->live));
  Theorem finDomain=fol_object_congruence(logic_eq_symmetry(graph.domain),unary(op,context.Bvar0));
  finite=rewrite(smaller,finDomain);
  Theorem other=fol_object_congruence(logic_eq_symmetry(graph.domain),set_subset(ctx_lift(fun_image(v->graph)),context.Bvar0));
  bound=rewrite(bound,other);
  Theorem onto=apply(truth(g,cardinal_truth(s,"finite-injective-endomorphism",v->graph,Y)),
    bool_implications_conjoin(finite,bool_implications_conjoin(injective,bound)));
  Theorem image=chain(onto,graph.domain);
  Theorem parts=bool_implications_conjoin(injective,bool_implications_conjoin(graph.domain,image));
  return fol_rewrite_reverse(parts,opened(require_permutation_on(s),v->live,v->graph));
}

static Theorem skip_valid_law(const Skip *v,Theorem finite){
  Symbol g=get_thm(finite)->x;
  Theorem given=bool_implications_conjoin(finite,bool_implications_conjoin(
    logic_weaken(g,v->permutation),logic_weaken(g,v->zIn)));
  return apply(truth(g,four_color_finitary_fact(v->s,"permutation-skip-valid",v->input,Y)),given);
}

static Theorem skip_inverse_graph(const Skip *v,Theorem finite){
  DefinitionState *s=v->s;
  Symbol g=get_thm(finite)->x,p=v->graph,q=fun_inverse(p),r=v->skipInverse;
  Theorem valid=skip_valid_law(v,finite);
  Theorem parts=fol_rewrite(valid,opened(require_permutation_on(s),v->live,p));
  Theorem injective=fol_align_conclusion(logic_and_left(parts),fun_injective(p));
  Theorem d=fol_align_conclusion(logic_and_left(logic_and_right(parts)),eq_value(fun_domain(p),v->live));
  Theorem image=fol_align_conclusion(logic_and_right(logic_and_right(parts)),eq_value(fun_image(p),v->live));
  Theorem inverse=compose(injective,fun_inverse_injective(p)),function=logic_and_left(inverse);
  Theorem projections=truth(g,fun_inverse_projections(p));
  Theorem domain=chain(logic_and_left(projections),image);
  Skip backwards=skip_data(s,pair(v->d,pair(v->inverse,v->z)));
  SkipGraph graph=skip_graph_shape(&backwards,g);
  Theorem sameDomain=chain(domain,logic_eq_symmetry(graph.domain));
  Theorem ext=fun_extensionality(q,r);
  ThmBody outer=view(get_thm(ext)->x,boolean.And),other=view(outer.y,boolean.And);
  Symbol all=other.y,y=fol_witness(all,false),local=both(g,set_in(y,fun_domain(q)));
  Theorem yIn=in_set(logic_and_right(logic_assume(local)),logic_and_left(projections),y);
  Symbol x=term(v->at,q,y),px=term(v->at,p,x);
  Theorem evidence=bool_implications_conjoin(logic_weaken(local,injective),yIn);
  FolFold raw;
  fol_unfold_begin(&raw,v->at);
  Theorem read=compose(evidence,fun_inverse_readback(p,y));
  read=fol_align_conclusion(read,both(set_in(x,fun_domain(p)),eq_value(px,y)));
  fol_fold_end(&raw);
  Theorem inside=in_set(logic_and_left(read),d,x);
  Theorem undo=skip_left_law(v,x,inside);
  Theorem equal=chain(logic_eq_symmetry(undo),at_argument(v,r,px,y,logic_and_right(read)));
  equal=align_application(v,equal,eq_value(fun_apply(q,y),fun_apply(r,y)));
  Theorem every=fol_all_intro(all,logic_curry(equal));
  Theorem input=bool_implications_conjoin(bool_implications_conjoin(function,graph.function),
    bool_implications_conjoin(sameDomain,every));
  return apply(truth(g,ext),input);
}

typedef struct {
  const Skip *skip;
  Symbol guard,space[2],orbit[2],oldWithoutZ,extension,extensionBody,pz;
  Theorem closed[2],subset[2],start[2];
} SkipOrbits;

static Theorem orbit_law(const SkipOrbits *o,unsigned side,const char *name,Symbol x,Symbol g){
  return truth(g,four_color_finitary_fact(o->skip->s,name,o->space[side],x));
}

static Theorem through_subset(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset));
  return apply(rule,member);
}

static Theorem orbit_closed_value(const SkipOrbits *o,unsigned side,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem all=logic_weaken(g,o->closed[side]);
  return apply(fol_all_eliminate(all,x),in);
}

static Theorem old_without_subset(const SkipOrbits *o){
  const Skip *v=o->skip;
  Symbol a=o->oldWithoutZ,b=v->live,x=set_subset_witness(a,b),local=both(o->guard,set_in(x,a));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(local)),delete_member(v,o->orbit[0],x));
  Theorem original=through_subset(o->orbit[0],v->d,x,o->subset[0],logic_and_left(parts));
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(original,logic_and_right(parts)),live_member(v,x));
  return set_subset_intro(a,b,logic_curry(in));
}

static Theorem old_orbit_is_skip_closed(const SkipOrbits *o){
  const Skip *v=o->skip;
  Symbol a=o->oldWithoutZ,q=v->graph,at=v->at,p=v->p,z=v->z;
  Theorem closure=opened(v->closed,a,q);
  Symbol all=get_thm(closure)->f,y=fol_witness(all,false),local=both(o->guard,set_in(y,a));
  Symbol py=term(at,p,y),qy=term(at,q,y),hit=eq_value(py,z),yes=both(local,hit),no=both(local,neg(hit));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(local)),delete_member(v,o->orbit[0],y));
  Theorem old=logic_and_left(parts);
  Theorem d=through_subset(o->orbit[0],v->d,y,o->subset[0],old);
  Theorem live=fol_rewrite_reverse(bool_implications_conjoin(d,logic_and_right(parts)),live_member(v,y));
  Theorem step=orbit_closed_value(o,0,y,old);
  Theorem removed=in_point(logic_weaken(yes,step),logic_and_right(logic_assume(yes)),o->orbit[0]);
  Theorem crossed=orbit_closed_value(o,0,z,removed);
  Theorem one=branch_value(v,p,y,logic_weaken(yes,live),logic_and_right(logic_assume(yes)),true);
  Theorem two=branch_value(v,p,y,logic_weaken(no,live),logic_and_right(logic_assume(no)),false);
  Theorem first=in_point(crossed,logic_eq_symmetry(one),o->orbit[0]);
  Theorem second=in_point(logic_weaken(no,step),logic_eq_symmetry(two),o->orbit[0]);
  Theorem in=logic_or_cases(truth(local,proof_symm(bool_or_complement(hit))),first,second);
  Theorem survives=skip_closed_law(v,y,live);
  Theorem different=logic_and_right(fol_rewrite(survives,live_member(v,qy)));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(in,different),delete_member(v,o->orbit[0],qy));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),closure);
}

static Theorem extension_member(const SkipOrbits *o,Symbol x){
  const Skip *v=o->skip;
  Theorem test=fol_evaluate(x,o->extensionBody);
  Theorem access=set_select_membership(x,v->d,o->extensionBody);
  return proof_trans(access,proof_congruence(boolean.And,proof_refl(set_in(x,v->d)),test));
}

static Theorem extend_at(const SkipOrbits *o,Symbol x,Theorem in,Theorem predicate){
  return fol_rewrite_reverse(bool_implications_conjoin(in,predicate),extension_member(o,x));
}

static Theorem extension_case(const SkipOrbits *o,Symbol x,Theorem pxIn,Theorem newMember){
  const Skip *v=o->skip;
  Symbol g=get_thm(newMember)->x,p=v->p,z=v->z,at=v->at,px=term(at,p,x);
  Symbol qOrbit=o->orbit[1],test=eq_value(px,z),yes=both(g,test),no=both(g,neg(test));
  Theorem live=through_subset(qOrbit,v->live,x,o->subset[1],newMember);
  Theorem step=orbit_closed_value(o,1,x,newMember);
  Theorem hit=logic_and_right(logic_assume(yes)),miss=logic_and_right(logic_assume(no));
  Theorem past=branch_value(v,p,x,logic_weaken(yes,live),hit,true);
  Theorem straight=branch_value(v,p,x,logic_weaken(no,live),miss,false);
  Theorem pzIn=in_point(logic_weaken(yes,step),past,qOrbit);
  Theorem line=logic_or_intro(bool_implications_conjoin(hit,pzIn),set_in(px,qOrbit),true);
  Theorem first=extend_at(o,px,logic_weaken(yes,pxIn),line);
  Theorem on=in_point(logic_weaken(no,step),straight,qOrbit);
  Symbol added=both(test,set_in(o->pz,qOrbit));
  Theorem second=extend_at(o,px,logic_weaken(no,pxIn),logic_or_intro(on,added,false));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,second);
}

static Theorem extension_is_old_closed(const SkipOrbits *o){
  const Skip *v=o->skip;
  Symbol a=o->extension,at=v->at,p=v->p,qOrbit=o->orbit[1];
  Theorem closure=opened(v->closed,a,p);
  Symbol all=get_thm(closure)->f,x=fol_witness(all,false),local=both(o->guard,set_in(x,a));
  Symbol px=term(at,p,x),already=set_in(x,qOrbit),added=both(eq_value(x,v->z),set_in(o->pz,qOrbit));
  Theorem decoded=fol_rewrite(logic_and_right(logic_assume(local)),extension_member(o,x));
  Theorem pxIn=p_value_in(v,x,logic_and_left(decoded));
  Theorem test=fol_align_conclusion(logic_and_right(decoded),term(boolean.Or,already,added));
  Symbol first=both(local,already),second=both(local,added);
  Theorem old=extension_case(o,x,logic_weaken(first,pxIn),logic_and_right(logic_assume(first)));
  Theorem data=logic_and_right(logic_assume(second));
  Theorem atP=at_argument(v,p,x,v->z,logic_and_left(data));
  Theorem step=in_point(logic_and_right(data),logic_eq_symmetry(atP),qOrbit);
  Symbol extra=both(eq_value(px,v->z),set_in(o->pz,qOrbit));
  Theorem add=extend_at(o,px,logic_weaken(second,pxIn),logic_or_intro(step,extra,false));
  Theorem result=logic_or_cases(test,old,add);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),closure);
}

static Theorem new_superset(const SkipOrbits *o,Theorem oldSubset){
  const Skip *v=o->skip;
  Symbol a=o->oldWithoutZ,b=o->orbit[1],x=set_subset_witness(a,b),g=both(o->guard,set_in(x,a));
  Theorem member=fol_rewrite(logic_and_right(logic_assume(g)),delete_member(v,o->orbit[0],x));
  Theorem in=through_subset(o->orbit[0],o->extension,x,oldSubset,logic_and_left(member));
  Theorem cases=logic_and_right(fol_rewrite(in,extension_member(o,x)));
  Symbol first=both(g,set_in(x,b)),test=eq_value(x,v->z),bothAdded=both(test,set_in(o->pz,b));
  Symbol second=both(g,bothAdded);
  Theorem fail=logic_contradiction(logic_and_left(logic_and_right(logic_assume(second))),
    logic_weaken(second,logic_and_right(member)),set_in(x,b));
  Theorem result=logic_or_cases(cases,logic_and_right(logic_assume(first)),fail);
  return set_subset_intro(a,b,logic_curry(result));
}

static Theorem skip_orbit(const Skip *v,Theorem finite,Theorem root){
  DefinitionState *s=v->s;
  Symbol g=get_thm(root)->x,orbit=require_finite_orbit(s),p=v->p,q=v->graph,z=v->z,at=v->at;
  SkipOrbits o={.skip=v,.guard=g,.space={pair(v->d,p),pair(v->live,q)},.pz=term(at,p,z)};
  Symbol carrier[2]={v->d,v->live},permutation[2]={p,q};
  Theorem typed[2]={v->permutation,skip_valid_law(v,finite)};
  Theorem unpacked=fol_rewrite(root,live_member(v,Y));
  Theorem roots[2]={logic_and_left(unpacked),root};
  for(unsigned i=0;i<2;++i){
    o.orbit[i]=term(orbit,o.space[i],Y);
    o.subset[i]=orbit_law(&o,i,"orbit-subset",Y,g);
    o.start[i]=apply(orbit_law(&o,i,"orbit-self",Y,g),roots[i]);
    Theorem law=truth(g,four_color_finitary_fact(s,"permutation-closed-carrier",carrier[i],permutation[i]));
    Theorem all=apply(orbit_law(&o,i,"orbit-closed",Y,g),apply(law,typed[i]));
    o.closed[i]=fol_rewrite(all,opened(v->closed,o.orbit[i],permutation[i]));
  }
  o.oldWithoutZ=term(v->carrier,o.orbit[0],z);
  Symbol b=context.Bvar0;
  o.extensionBody=term(boolean.Or,set_in(b,ctx_lift(o.orbit[1])),
    both(eq_value(b,ctx_lift(z)),ctx_lift(set_in(o.pz,o.orbit[1]))));
  o.extension=set_select(v->d,o.extensionBody);
  Theorem survives=fol_rewrite_reverse(bool_implications_conjoin(o.start[0],logic_and_right(unpacked)),
    delete_member(v,o.orbit[0],Y));
  Theorem oldData=bool_implications_conjoin(old_without_subset(&o),
    bool_implications_conjoin(survives,old_orbit_is_skip_closed(&o)));
  Theorem down=apply(orbit_law(&o,1,"orbit-least",pair(Y,o.oldWithoutZ),g),oldData);

  Symbol extra=both(eq_value(Y,z),set_in(o.pz,o.orbit[1]));
  Theorem toExtension=extend_at(&o,Y,roots[0],logic_or_intro(o.start[1],extra,false));
  Theorem extendData=bool_implications_conjoin(truth(g,set_select_subset(v->d,o.extensionBody)),
    bool_implications_conjoin(toExtension,extension_is_old_closed(&o)));
  Theorem subset=apply(orbit_law(&o,0,"orbit-least",pair(Y,o.extension),g),extendData);
  Theorem up=new_superset(&o,subset);
  return fol_rewrite(bool_implications_conjoin(down,up),set_extensionality(o.orbit[1],o.oldWithoutZ));
}

static Theorem singleton_skip(const Skip *v){
  DefinitionState *s=v->s;
  Symbol g=boolean.True,empty=boolean.False,q=v->graph,y=set_subset_witness(q,empty);
  Symbol local=both(g,set_in(y,q)),point;
  Theorem in=logic_and_right(logic_assume(local));
  in=fol_rewrite(in,proof_congruence(sets.In,proof_refl(y),v->def));
  Theorem edge=fun_graph_witness(s,v->live,v->body,y,in,&point);
  Theorem fields=fol_rewrite(logic_and_left(edge),live_member(v,point));
  Theorem equal=fol_rewrite(logic_and_left(fields),set_singleton_membership(point,v->z));
  Theorem impossible=logic_contradiction(equal,logic_and_right(fields),set_in(y,empty));
  Theorem none=set_subset_intro(q,empty,logic_curry(impossible));
  Theorem back=truth(g,set_empty_subset(q));
  return logic_close(fol_rewrite(bool_implications_conjoin(none,back),set_extensionality(q,empty)));
}

static Theorem fixed_skip(const Skip *v,Theorem member,Theorem fixed){
  Symbol g=get_thm(member)->x,x=Y,z=v->z,at=v->at,p=v->p,px=term(at,p,x),pz=term(at,p,z);
  Symbol test=eq_value(px,z),local=both(g,test);
  Theorem parts=fol_rewrite(logic_weaken(local,member),live_member(v,x));
  Theorem old=logic_and_left(parts);
  Theorem actual=fol_align_conclusion(logic_weaken(local,fixed),eq_value(pz,z));
  Theorem values=chain(logic_and_right(logic_assume(local)),logic_eq_symmetry(actual));
  Theorem equal=p_injective(v,x,z,old,logic_weaken(local,v->zIn),values);
  Theorem miss=avoid_last(equal,logic_and_right(parts),test);
  return branch_value(v,p,x,member,miss,false);
}

static Theorem restore_carrier(const Skip *v,Theorem subset,Theorem zIn){
  Symbol g=get_thm(zIn)->x,d=v->d,z=v->z,live=v->live,single=set_singleton(z);
  Symbol complete=set_union2(live,single),x=set_subset_witness(d,complete);
  Theorem forward=fol_rewrite_reverse(bool_implications_conjoin(subset,zIn),set_insert_subset(live,z,d));
  Symbol local=both(g,set_in(x,d)),test=eq_value(x,z),yes=both(local,test),no=both(local,neg(test));
  Theorem one=fol_rewrite_reverse(logic_and_right(logic_assume(yes)),set_singleton_membership(x,z));
  one=fol_rewrite_reverse(logic_or_intro(one,set_in(x,live),true),set_union2_membership(x,live,single));
  Theorem two=fol_rewrite_reverse(bool_implications_conjoin(logic_extract(no,set_in(x,d)),
    logic_and_right(logic_assume(no))),live_member(v,x));
  two=fol_rewrite_reverse(logic_or_intro(two,set_in(x,single),false),set_union2_membership(x,live,single));
  Theorem membership=logic_or_cases(truth(local,proof_symm(bool_or_complement(test))),one,two);
  Theorem backward=set_subset_intro(d,complete,logic_curry(membership));
  return fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(complete,d));
}

static Theorem delete_dart_size(const Skip *v,Theorem assumptions){
  DefinitionState *s=v->s;
  Symbol g=get_thm(assumptions)->x,live=v->live,d=v->d,z=v->z,fin=require_finite(s);
  Symbol test=set_in(z,live),local=both(g,test),card=require_cardinality(s),nc=require_nat_cardinality(s);
  Theorem member=fol_rewrite(logic_and_right(logic_assume(local)),live_member(v,z));
  Theorem no=avoid_last(truth(local,eq_reflexive(z)),logic_and_right(member),test);
  Theorem finite=logic_and_left(assumptions),zIn=logic_and_right(assumptions);
  Theorem subset=live_subset(v,g);
  Theorem small=apply(truth(g,cardinal_truth(s,"finite-subset",live,d)),bool_implications_conjoin(finite,subset));
  small=fol_align_conclusion(small,unary(fin,live));
  Theorem restored=restore_carrier(v,subset,zIn);
  Theorem insert=apply(truth(g,cardinal_truth(s,"finite-insert",live,z)),bool_implications_conjoin(small,no));
  Theorem abstractSize=fol_object_congruence(logic_eq_symmetry(restored),unary(card,context.Bvar0));
  Theorem size=chain(abstractSize,logic_and_right(insert));
  Theorem dCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",d,Y)),finite);
  Theorem liveCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",live,Y)),small);
  Symbol succ=require_successor(s);
  Theorem result=chain(chain(dCard,size),fol_object_congruence(logic_eq_symmetry(liveCard),unary(succ,context.Bvar0)));
  result=fol_align_conclusion(logic_eq_symmetry(result),eq_value(unary(succ,unary(nc,live)),unary(nc,d)));
  return bool_implications_conjoin(subset,bool_implications_conjoin(small,result));
}

Theorem four_color_permutation_skip(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool value=!strcmp(name,"permutation-skip-value"),carrier=!strcmp(name,"delete-dart-carrier-member");
  bool closed=!strcmp(name,"permutation-skip-closed");
  bool left=!strcmp(name,"permutation-skip-left-inverse"),valid=!strcmp(name,"permutation-skip-valid");
  bool inverse=!strcmp(name,"permutation-skip-inverse"),orbit=!strcmp(name,"permutation-skip-orbit");
  bool single=!strcmp(name,"permutation-skip-singleton"),fixed=!strcmp(name,"permutation-skip-fixed");
  bool bypass=!strcmp(name,"permutation-skip-bypass");
  bool size=!strcmp(name,"delete-dart-carrier-size"),unchanged=!strcmp(name,"permutation-skip-unchanged");
  if(value)(void)fun_graph_value(s,X,Y,X);
  if(!value&&!carrier&&!single&&!size)(void)four_color_finitary_fact(s,"permutation-skip-value",X,Y);
  if(left||valid||inverse||orbit||bypass)(void)four_color_finitary_fact(s,"permutation-skip-closed",X,Y);
  if(closed){
    (void)fun_apply_range(X,Y);
    (void)fun_injective_values(X,X,Y);
  }
  if(left)(void)fun_inverse_value(X,Y);
  if(fixed)(void)fun_injective_values(X,X,Y);
  if(single)(void)fun_graph_membership(s,X,Y,X);
  if(valid||inverse)(void)four_color_finitary_fact(s,"permutation-skip-left-inverse",X,Y);
  if(valid||inverse){
    (void)fun_graph_function(s,X,Y);
    (void)fun_graph_domain(s,X,Y);
  }
  if(valid){
    (void)cardinal_truth(s,"finite-subset",X,Y);
    (void)cardinal_truth(s,"finite-injective-endomorphism",X,Y);
    (void)fun_injective_from_values(X);
    (void)fun_range_subset(X,Y);
  }
  if(inverse){
    (void)four_color_finitary_fact(s,"permutation-skip-valid",X,Y);
    (void)fun_inverse_injective(X);
    (void)fun_inverse_projections(X);
    (void)fun_inverse_readback(X,Y);
    (void)fun_extensionality(X,Y);
  }
  if(orbit){
    const char *laws[]={"permutation-skip-valid","orbit-subset","orbit-self","orbit-closed","orbit-least",
      "permutation-closed-carrier"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  if(size){
    (void)cardinal_truth(s,"finite-subset",X,Y);
    (void)cardinal_truth(s,"finite-insert",X,Y);
    (void)cardinal_truth(s,"finite-cardinality",X,Y);
  }
  Symbol at=require_graph_apply(s),op=require_delete_dart_carrier(s),fg=require_function_graph(s);
  FolOperator ops[]={{at,0,2},{op,0,2},{fg,2,2},{require_permutation_skip(s),0,2},{require_select(s),2,2},
    {require_permutation_on(s),0,2},{require_finite(s),0,1},{require_finite_orbit(s),0,2},
    {require_closed_under(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol input=single?pair(set_singleton(p1(X)),X):X;
  Skip v=size?(Skip){.s=s,.d=X,.z=Y,.carrier=op,.live=term(op,X,Y),
    .test=neg(eq_value(context.Bvar0,ctx_lift(Y)))}:skip_data(s,input);
  Symbol formula=get_thm(opened(target,X,Y))->f;
  Theorem result;
  if(carrier){
    result=proof_equation(eq_introduce(live_member(&v,Y)));
  }else if(single){
    result=singleton_skip(&v);
  }else{
    ThmBody imp=view(formula,boolean.Impl);
    Theorem guard=logic_assume(imp.x);
    if(value)result=read_skip(&v,Y,guard);
    else if(size)result=delete_dart_size(&v,guard);
    else if(unchanged)result=branch_value(&v,v.p,Y,logic_and_left(guard),logic_and_right(guard),false);
    else if(fixed||bypass){
      Theorem conditions=logic_and_left(guard),test=logic_and_right(guard);
      skip_permutation_data(&v,logic_and_left(conditions));
      Theorem in=logic_and_right(conditions);
      if(fixed)result=fixed_skip(&v,in,test);
      else{
        Symbol pz=term(v.at,v.p,v.z);
        Theorem value=branch_value(&v,v.p,Y,in,test,true);
        Theorem on=in_point(skip_closed_law(&v,Y,in),value,v.live);
        result=bool_implications_conjoin(value,fol_align_conclusion(on,set_in(pz,v.live)));
      }
    }
    else if(orbit){
      Theorem conditions=logic_and_left(guard);
      skip_permutation_data(&v,logic_and_right(conditions));
      result=skip_orbit(&v,logic_and_left(conditions),logic_and_right(guard));
    }
    else if(valid||inverse){
      skip_permutation_data(&v,logic_and_right(guard));
      Theorem finite=logic_and_left(guard);
      result=valid?skip_valid(&v,finite):skip_inverse_graph(&v,finite);
    }else{
      skip_permutation_data(&v,logic_and_left(guard));
      Theorem in=logic_and_right(guard);
      if(closed)result=closed_at(&v,Y,in);
      else{
        theory_require(left,"unknown permutation skip proof");
        result=left_inverse(&v,Y,in);
      }
    }
    result=fol_align_conclusion(result,imp.y);
  }
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
