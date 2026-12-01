#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include <string.h>

enum { EDGE, NODE, FACE };

typedef struct {
  Symbol graph,d;
  Theorem permutation,injective,domain,image;
} WalkupPermutation;

typedef struct {
  DefinitionState *s;
  Symbol map,z,d,live,at,carrier,skip,edgeGraph,out;
  Symbol old[3],next[3],record;
  Theorem valid,zIn,finite,product;
  WalkupPermutation p[3];
} Walkup;

typedef struct {
  Symbol ex,ez,fex,enz,first,second,third,afterFirst,afterSecond,answer;
} EdgeFormula;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem eq){return truth(g,eq_introduce(eq));}

static Theorem chain(Theorem a,Theorem b){
  ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(left.y,right.y)));
}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem rewrite(Theorem premise,Theorem equality){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}

static Theorem change_set(Theorem member,Symbol x,Theorem same){
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(get_thm(member)->x,same),x,true));
}

static Theorem change_point(Theorem member,Symbol set,Theorem same){
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(get_thm(member)->x,same),set,false));
}

static Symbol at(const Walkup *w,Symbol graph,Symbol x){return term(w->at,graph,x);}

static Theorem move_argument(const Walkup *w,Symbol graph,Symbol from,Symbol to,Theorem same){
  return fol_align_conclusion(fol_object_congruence(same,at(w,ctx_lift(graph),context.Bvar0)),
    eq_value(at(w,graph,from),at(w,graph,to)));
}

static Theorem move_graph(const Walkup *w,Symbol first,Symbol second,Symbol x,Theorem same){
  return fol_align_conclusion(fol_object_congruence(same,at(w,context.Bvar0,ctx_lift(x))),
    eq_value(at(w,first,x),at(w,second,x)));
}

static Symbol skip_graph(const Walkup *w,Symbol graph){return term(w->skip,pair(w->d,graph),w->z);}
static Symbol skip_input(const Walkup *w,Symbol graph){return pair(w->d,pair(graph,w->z));}

static Symbol raw_map_record(Symbol d,Symbol e,Symbol n,Symbol f){
  return pair(d,pair(e,pair(n,f)));
}

static Walkup walkup(DefinitionState *s,Symbol map,Symbol z){
  Symbol tail=p1(map),last=p1(tail),d=p0(map);
  Walkup w={.s=s,.map=map,.z=z,.d=d,.at=require_graph_apply(s),
    .carrier=require_delete_dart_carrier(s),.skip=require_permutation_skip(s),
    .edgeGraph=require_walkup_edge_graph(s),.old={p0(tail),p0(last),p1(last)}};
  w.live=term(w.carrier,d,z);
  w.next[EDGE]=term(w.edgeGraph,map,z);
  w.next[NODE]=skip_graph(&w,w.old[NODE]);
  w.next[FACE]=skip_graph(&w,w.old[FACE]);
  w.out=term(require_map_walkup_edge(s),map,z);
  w.record=raw_map_record(w.live,w.next[EDGE],w.next[NODE],w.next[FACE]);
  return w;
}

static WalkupPermutation permutation_data(DefinitionState *s,Symbol d,Symbol graph,Theorem permutation){
  Theorem unfolded=fol_rewrite(permutation,opened(require_permutation_on(s),d,graph));
  Theorem parts=logic_and_right(unfolded);
  return (WalkupPermutation){.d=d,.graph=graph,.permutation=permutation,
    .injective=fol_align_conclusion(logic_and_left(unfolded),fun_injective(graph)),
    .domain=fol_align_conclusion(logic_and_left(parts),eq_value(fun_domain(graph),d)),
    .image=fol_align_conclusion(logic_and_right(parts),eq_value(fun_image(graph),d))};
}

static void raw_map_validity(Walkup *w,Theorem valid){
  w->valid=valid;
  Theorem data=fol_rewrite(w->valid,opened(require_is_finite_map(w->s),w->map,w->map));
  w->finite=logic_and_left(data);
  data=logic_and_right(data);
  for(unsigned i=0;i<3;++i){
    w->p[i]=permutation_data(w->s,w->d,w->old[i],logic_and_left(data));
    data=logic_and_right(data);
  }
  w->product=data;
}

static void walkup_hypotheses(Walkup *w,Theorem guard){
  Theorem valid=logic_and_left(guard);
  w->zIn=logic_and_right(guard);
  raw_map_validity(w,valid);
}
static EdgeFormula edge_formula(const Walkup *w,Symbol e,Symbol n,Symbol f,Symbol z,Symbol x){
  EdgeFormula p={.ex=at(w,e,x),.ez=at(w,e,z)};
  p.fex=at(w,f,p.ex);
  p.enz=at(w,e,at(w,n,z));
  p.first=eq_value(p.ez,z);p.second=eq_value(p.fex,z);p.third=eq_value(p.ex,z);
  p.afterSecond=ite(p.third,p.enz,p.ex);
  p.afterFirst=ite(p.second,p.ez,p.afterSecond);
  p.answer=ite(p.first,p.ex,p.afterFirst);
  return p;
}

static EdgeFormula edge_at(const Walkup *w,Symbol x){
  return edge_formula(w,w->old[EDGE],w->old[NODE],w->old[FACE],w->z,x);
}

static Theorem edge_definition(const Walkup *w,Symbol *body,Symbol *graph){
  EdgeFormula formula=edge_formula(w,ctx_lift(w->old[EDGE]),ctx_lift(w->old[NODE]),
    ctx_lift(w->old[FACE]),ctx_lift(w->z),context.Bvar0);
  *body=formula.answer;
  *graph=fun_graph(w->s,w->live,*body);
  FolFold raw;fol_unfold_begin(&raw,w->edgeGraph);
  Theorem def=opened(w->edgeGraph,w->map,w->z);
  def=proof_trans(def,fol_equal(get_thm(def)->f,*graph));
  fol_fold_end(&raw);
  return def;
}

static Theorem read_edge(const Walkup *w,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,body,graph;
  Theorem def=edge_definition(w,&body,&graph);
  EdgeFormula wanted=edge_at(w,x);
  Theorem value=compose(member,fun_graph_value(w->s,w->live,body,x));
  FolFold raw;
  fol_unfold_begin(&raw,w->at);
  value=fol_align_conclusion(value,eq_value(at(w,graph,x),wanted.answer));
  fol_fold_end(&raw);
  return chain(exact(g,proof_congruence(w->at,def,proof_refl(x))),value);
}

static Theorem delete_membership(const Walkup *w,Symbol d,Symbol x,Symbol g){
  Symbol raw=pair(d,pair(w->old[EDGE],w->z));
  Theorem law=four_color_finitary_fact(w->s,"delete-dart-carrier-member",raw,x);
  return truth(g,law);
}

static Theorem old_member(const Walkup *w,Symbol x,Theorem member){
  return rewrite(member,delete_membership(w,w->d,x,get_thm(member)->x));
}

static Theorem old_value_member(const Walkup *w,unsigned field,Symbol x,Theorem typed){
  const WalkupPermutation *p=&w->p[field];
  Symbol g=get_thm(typed)->x,y=at(w,p->graph,x);
  Theorem inputs=bool_implications_conjoin(logic_and_left(logic_weaken(g,p->injective)),
    change_set(typed,x,logic_eq_symmetry(p->domain)));
  FolFold raw;fol_unfold_begin(&raw,w->at);
  Theorem out=compose(inputs,fun_apply_range(p->graph,x));
  out=fol_align_conclusion(out,set_in(y,fun_image(p->graph)));
  fol_fold_end(&raw);
  return change_set(out,y,p->image);
}

static Theorem skip_types(const Walkup *w,unsigned field,Symbol g){
  const WalkupPermutation *p=&w->p[field];
  return bool_implications_conjoin(logic_weaken(g,w->finite),bool_implications_conjoin(
    logic_weaken(g,p->permutation),logic_weaken(g,w->zIn)));
}

static WalkupPermutation new_permutation(const Walkup *w,unsigned field,Symbol g){
  Symbol input=skip_input(w,w->old[field]);
  Theorem law=four_color_finitary_fact(w->s,"permutation-skip-valid",input,Y);
  Theorem proof=apply(truth(g,law),skip_types(w,field,g));
  return permutation_data(w->s,w->live,w->next[field],proof);
}

static Theorem skipped_inverse(const Walkup *w,unsigned field,Symbol g){
  Symbol input=skip_input(w,w->old[field]);
  Theorem law=four_color_finitary_fact(w->s,"permutation-skip-inverse",input,Y);
  return apply(truth(g,law),skip_types(w,field,g));
}

static Theorem inverse_read(const Walkup *w,const WalkupPermutation *p,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,y=at(w,fun_inverse(p->graph),x);
  Theorem image=change_set(in,x,logic_eq_symmetry(p->image));
  Theorem premise=bool_implications_conjoin(logic_weaken(g,p->injective),image);
  FolFold raw;fol_unfold_begin(&raw,w->at);
  Theorem found=compose(premise,fun_inverse_readback(p->graph,x));
  found=fol_align_conclusion(found,both(set_in(y,fun_domain(p->graph)),eq_value(at(w,p->graph,y),x)));
  fol_fold_end(&raw);
  return bool_implications_conjoin(change_set(logic_and_left(found),y,p->domain),logic_and_right(found));
}

static Theorem old_inverse_values(const Walkup *w,Symbol x,Theorem typed){
  Symbol g=get_thm(typed)->x;
  Theorem law=four_color_finitary_fact(w->s,"map-inverse-values",w->map,x);
  return apply(truth(g,law),bool_implications_conjoin(logic_weaken(g,w->valid),typed));
}

static Theorem point_inverse(const Walkup *w,unsigned field,Symbol x,Theorem in){
  const WalkupPermutation *p=&w->p[field];
  Symbol g=get_thm(in)->x,px=at(w,p->graph,x);
  Theorem domain=change_set(in,x,logic_eq_symmetry(p->domain));
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->injective),domain);
  FolFold raw;fol_unfold_begin(&raw,w->at);
  Theorem read=compose(data,fun_inverse_value(p->graph,x));
  read=fol_align_conclusion(read,eq_value(at(w,fun_inverse(p->graph),px),x));
  fol_fold_end(&raw);
  return read;
}

static Theorem skip_inverse_value(const Walkup *w,unsigned field,Symbol x,Theorem member,
                                  Theorem matchingTest,Theorem condition,bool hit){
  Symbol g=get_thm(member)->x,p=fun_inverse(w->old[field]),pAt=at(w,p,x);
  Symbol replacement=at(w,p,w->z),test=eq_value(pAt,w->z);
  Theorem match=logic_eq_argument(equality_axioms.Eq,matchingTest,w->z,false);
  Theorem tested=hit?chain(matchingTest,condition):
    rewrite(condition,logic_eq_congruence(boolean.Not,logic_eq_symmetry(match),logic_eq_symmetry(match)));
  Theorem law=four_color_finitary_fact(w->s,"permutation-skip-value",skip_input(w,p),x);
  Theorem choice=four_color_walkup_choose(test,replacement,pAt,hit,tested);
  Theorem value=chain(apply(truth(g,law),member),choice);
  Symbol invNew=fun_inverse(w->next[field]),skipped=skip_graph(w,p);
  Theorem same=move_graph(w,invNew,skipped,x,skipped_inverse(w,field,g));
  return chain(same,value);
}

static Theorem edge_selected(const Walkup *w,Symbol x,Theorem result,
                             Theorem conditions[3],unsigned chosen){
  EdgeFormula e=edge_at(w,x);
  bool fixed=chosen==0,bypassFirst=chosen==1,bypassSecond=chosen==2;
  Theorem first=four_color_walkup_choose(e.first,e.ex,e.afterFirst,fixed,conditions[0]);
  result=chain(result,first);
  if(fixed)return result;
  Theorem second=four_color_walkup_choose(e.second,e.ez,e.afterSecond,bypassFirst,conditions[1]);
  result=chain(result,second);
  if(bypassFirst)return result;
  return chain(result,four_color_walkup_choose(e.third,e.enz,e.ex,bypassSecond,conditions[2]));
}

static Theorem edge_fixed_excludes_entry(const Walkup *w,Symbol x,Theorem xData,Theorem hit){
  const WalkupPermutation *e=&w->p[EDGE];
  Symbol g=get_thm(hit)->x,z=w->z,ez=at(w,e->graph,z),fixed=eq_value(ez,z),local=both(g,fixed);
  Theorem xIn=change_set(logic_weaken(local,logic_and_left(xData)),x,logic_eq_symmetry(e->domain));
  Theorem zIn=change_set(logic_weaken(local,w->zIn),z,logic_eq_symmetry(e->domain));
  Theorem equals=chain(logic_weaken(local,hit),logic_eq_symmetry(logic_and_right(logic_assume(local))));
  Theorem data=bool_implications_conjoin(logic_weaken(local,e->injective),bool_implications_conjoin(
    bool_implications_conjoin(xIn,zIn),equals));
  FolFold raw;fol_unfold_begin(&raw,w->at);
  Theorem same=compose(data,fun_injective_values(e->graph,x,z));
  fol_fold_end(&raw);
  same=fol_align_conclusion(same,eq_value(x,z));
  Theorem no=logic_weaken(local,logic_and_right(xData));
  Theorem contradiction=logic_curry(logic_contradiction(same,no,boolean.False));
  return fol_rewrite(contradiction,boolean_equation(term(boolean.Impl,fixed,boolean.False),neg(fixed),1,&fixed));
}

typedef struct {
  const Walkup *w;
  Symbol x,r;
  EdgeFormula formula;
  Theorem member,xData,rIn,readEdge;
} CoupledStep;

static Theorem choose_original_edge(const CoupledStep *c,Theorem middle,Theorem edgeTest,bool hitMiddle,bool hitEdge){
  const Walkup *w=c->w;const EdgeFormula *e=&c->formula;
  Symbol g=get_thm(edgeTest)->x,x=c->x;
  Theorem read=logic_weaken(g,c->readEdge);
  if(hitMiddle){
    Theorem conditions[3]={edgeTest,middle,0};
    return edge_selected(w,x,read,conditions,hitEdge?0:1);
  }
  if(hitEdge){
    Theorem notFixed=edge_fixed_excludes_entry(w,x,logic_weaken(g,c->xData),edgeTest);
    Theorem conditions[3]={notFixed,middle,edgeTest};
    return edge_selected(w,x,read,conditions,2);
  }
  Symbol yes=both(g,e->first),no=both(g,neg(e->first));
  Theorem firstConditions[3]={logic_and_right(logic_assume(yes)),0,0};
  Theorem otherConditions[3]={logic_and_right(logic_assume(no)),logic_weaken(no,middle),logic_weaken(no,edgeTest)};
  Theorem first=edge_selected(w,x,logic_weaken(yes,read),firstConditions,0);
  Theorem second=edge_selected(w,x,logic_weaken(no,read),otherConditions,3);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(e->first))),first,second);
}

static Theorem face_skip_case(const CoupledStep *c,Theorem middle,Theorem faceArgument,
    Theorem faceInverse,Symbol test,bool hitMiddle,bool hitEdge){
  const Walkup *w=c->w;
  Symbol base=get_thm(faceArgument)->x,g=both(base,hitEdge?test:neg(test)),x=c->x,z=w->z;
  Theorem branch=logic_and_right(logic_assume(g)),mid=logic_weaken(g,middle);
  Theorem inverse=skip_inverse_value(w,FACE,c->r,logic_weaken(g,c->rIn),logic_weaken(g,faceInverse),branch,hitEdge);
  Symbol point=hitMiddle?c->formula.ez:c->formula.ex;
  if(hitEdge){
    Theorem zValues=old_inverse_values(w,z,logic_weaken(g,w->zIn));
    inverse=chain(inverse,logic_and_right(zValues));
    if(hitMiddle){
      Symbol n=w->old[NODE];
      Theorem product=apply(fol_all_eliminate(logic_weaken(g,w->product),x),logic_weaken(g,logic_and_left(c->xData)));
      Theorem nz=chain(logic_eq_symmetry(move_argument(w,n,c->formula.fex,z,mid)),product);
      inverse=chain(inverse,move_argument(w,w->old[EDGE],at(w,n,z),x,nz));
    }
  }else{
    inverse=chain(inverse,fol_align_conclusion(logic_weaken(g,faceInverse),
      eq_value(at(w,fun_inverse(w->old[FACE]),c->r),point)));
  }
  Theorem direct=choose_original_edge(c,mid,branch,hitMiddle,hitEdge);
  return chain(direct,logic_eq_symmetry(inverse));
}

static Theorem node_skip_case(const CoupledStep *c,bool hitMiddle){
  const Walkup *w=c->w;
  const EdgeFormula *e=&c->formula;
  Symbol parent=get_thm(c->member)->x,g=both(parent,hitMiddle?e->second:neg(e->second));
  Symbol x=c->x,z=w->z,oldPoint=hitMiddle?z:x,px=hitMiddle?e->ez:e->ex;
  Symbol f=w->old[FACE],inverseFace=fun_inverse(f),after=at(w,f,px);
  Theorem mid=logic_and_right(logic_assume(g));
  Theorem xIn=logic_weaken(g,logic_and_left(c->xData)),chosen=hitMiddle?logic_weaken(g,w->zIn):xIn;
  Theorem xInverse=logic_and_left(old_inverse_values(w,x,xIn));
  Theorem node=skip_inverse_value(w,NODE,x,logic_weaken(g,c->member),xInverse,mid,hitMiddle);
  Theorem known=hitMiddle?logic_and_left(old_inverse_values(w,z,chosen)):xInverse;
  node=chain(node,known);
  Theorem fInverse=move_argument(w,inverseFace,c->r,after,node);
  fInverse=chain(fInverse,point_inverse(w,FACE,px,old_value_member(w,EDGE,oldPoint,chosen)));
  Symbol test=hitMiddle?e->first:e->third;
  Theorem yes=face_skip_case(c,mid,node,fInverse,test,hitMiddle,true);
  Theorem no=face_skip_case(c,mid,node,fInverse,test,hitMiddle,false);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
}

static Theorem coupled_step(const Walkup *w,Symbol x,Theorem member){
  DefinitionState *s=w->s;
  Symbol g=get_thm(member)->x,n=w->next[NODE],f=w->next[FACE],e=w->next[EDGE];
  Symbol r=at(w,fun_inverse(n),x),value=at(w,fun_inverse(f),r),edge=at(w,e,x);
  WalkupPermutation nodes=new_permutation(w,NODE,g),faces=new_permutation(w,FACE,g);
  Theorem nr=inverse_read(w,&nodes,x,member);
  Theorem fr=inverse_read(w,&faces,r,logic_and_left(nr));
  Theorem law=four_color_finitary_fact(s,"map-walkup-e-edge-value",pair(w->map,w->z),x);
  CoupledStep c={.w=w,.x=x,.r=r,.formula=edge_at(w,x),.member=member,
    .xData=old_member(w,x,member),.rIn=logic_and_left(nr),.readEdge=apply(truth(g,law),member)};
  Symbol test=c.formula.second;
  Theorem yes=node_skip_case(&c,true),no=node_skip_case(&c,false);
  Theorem same=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
  same=fol_align_conclusion(same,eq_value(edge,value));
  Theorem closed=change_point(logic_and_left(fr),w->live,logic_eq_symmetry(same));
  Theorem face=chain(move_argument(w,f,edge,value,same),logic_and_right(fr));
  Theorem node=chain(move_argument(w,n,at(w,f,edge),r,face),logic_and_right(nr));
  return bool_implications_conjoin(same,bool_implications_conjoin(closed,node));
}

static Theorem function_data(const Walkup *w,const WalkupPermutation *p,Symbol g){
  Theorem law=four_color_finitary_fact(w->s,"permutation-closed-carrier",p->d,p->graph);
  Theorem closed=apply(truth(g,law),p->permutation);
  return bool_implications_conjoin(logic_and_left(p->injective),bool_implications_conjoin(p->domain,closed));
}

static Theorem finite_live(const Walkup *w,Symbol g){
  Symbol d=w->d,z=w->z,body=neg(eq_value(context.Bvar0,ctx_lift(z)));
  Theorem definition=opened(w->carrier,d,z);
  Theorem subset=fol_rewrite_reverse(truth(g,set_select_subset(d,body)),
    proof_congruence(sets.Subset,definition,proof_refl(d)));
  Theorem law=cardinal_truth(w->s,"finite-subset",w->live,d);
  return apply(truth(g,law),bool_implications_conjoin(w->finite,subset));
}

static Theorem walkup_step_law(const Walkup *w,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(
    logic_weaken(g,w->valid),logic_weaken(g,w->zIn)),member);
  Theorem law=four_color_finitary_fact(w->s,"map-walkup-e-step",pair(w->map,w->z),x);
  return apply(truth(g,law),premise);
}

static Theorem checked_selectors(DefinitionState *s,Symbol map,Theorem validity,
                                  const Symbol fields[4],Theorem normalization){
  Symbol selectors[]={require_map_darts(s),require_map_edge(s),require_map_node(s),require_map_face(s)};
  Theorem values[4];
  for(unsigned i=0;i<4;++i)
    values[i]=four_color_raw_map_field(s,selectors[i],map,fields[i],normalization);
  return bool_implications_conjoin(validity,bool_implications_conjoin(values[0],
    bool_implications_conjoin(values[1],bool_implications_conjoin(values[2],values[3]))));
}

static Theorem walkup_record_definition(const Walkup *w){
  Symbol op=require_map_walkup_edge(w->s);
  FolFold raw;fol_unfold_begin(&raw,op);
  Theorem definition=opened(op,w->map,w->z);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,w->record));
  fol_fold_end(&raw);
  return definition;
}

static Theorem walkup_valid(const Walkup *w,Symbol g){
  DefinitionState *s=w->s;
  Symbol atOp=w->at,n=w->next[NODE],e=w->next[EDGE],f=w->next[FACE],b=context.Bvar0;
  Symbol in=set_in(b,ctx_lift(w->live)),edge=term(atOp,ctx_lift(e),b);
  Symbol closed=require_closed_under(s),valid=require_is_finite_map(s);
  Theorem closureDef=opened(closed,w->live,e);
  Symbol q[2]={get_thm(closureDef)->f,quant_all_implies(in,
    eq_value(term(atOp,ctx_lift(n),term(atOp,ctx_lift(f),edge)),b))};
  Theorem every[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=fol_witness(q[i],false),local=both(g,set_in(x,w->live));
    Theorem step=walkup_step_law(w,x,logic_and_right(logic_assume(local)));
    Theorem rules=logic_and_right(step);
    every[i]=fol_all_intro(q[i],logic_curry(i?logic_and_right(rules):logic_and_left(rules)));
  }
  Theorem eClosed=fol_rewrite_reverse(every[0],closureDef);
  Symbol body,graph;
  Theorem def=edge_definition(w,&body,&graph);
  Theorem function=fol_rewrite_reverse(truth(g,fun_graph_function(s,w->live,body)),
    proof_diagonal_congruence(require_function(s),def));
  Theorem d=chain(exact(g,proof_diagonal_congruence(require_function_domain(s),def)),
    truth(g,fun_graph_domain(s,w->live,body)));
  Theorem ed=bool_implications_conjoin(function,bool_implications_conjoin(d,eClosed));
  WalkupPermutation nodes=new_permutation(w,NODE,g),faces=new_permutation(w,FACE,g);
  Theorem system=bool_implications_conjoin(finite_live(w,g),bool_implications_conjoin(ed,
    bool_implications_conjoin(function_data(w,&faces,g),bool_implications_conjoin(function_data(w,&nodes,g),every[1]))));
  Theorem law=four_color_finitary_fact(s,"map-from-functions",w->record,Y);
  Theorem validity=apply(truth(g,law),system);
  Theorem constructed=walkup_record_definition(w);
  validity=fol_rewrite_reverse(validity,proof_diagonal_congruence(valid,constructed));
  Theorem normalization=compose(validity,four_color_normalization_identity(require_to_finite_map(s),w->out));
  Symbol fields[]={w->live,e,n,f};
  return checked_selectors(s,w->out,validity,fields,normalization);
}

static Symbol cycled(DefinitionState *s,Symbol map,unsigned steps){
  Symbol op=require_map_cycle_once(s);
  for(unsigned i=0;i<steps;++i)map=unary(op,map);
  return map;
}

Theorem four_color_cycle_definition(DefinitionState *s,Symbol map,unsigned steps){
  Symbol op=require_map_cycle_once(s),tail=p1(map),last=p1(tail);
  Symbol d=p0(map),e=p0(tail),n=p0(last),f=p1(last);
  FolFold raw;fol_unfold_begin(&raw,op);
  Theorem definition=opened(op,map,map);
  Symbol record=raw_map_record(d,n,f,e);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,record));
  if(steps==2){
    definition=proof_trans(proof_diagonal_congruence(op,definition),opened(op,record,record));
    definition=proof_trans(definition,fol_equal(get_thm(definition)->f,raw_map_record(d,f,e,n)));
  }
  fol_fold_end(&raw);
  return definition;
}

static Theorem cycle_valid(const Walkup *w){
  DefinitionState *s=w->s;
  Symbol g=get_thm(w->valid)->x,e=w->old[EDGE],n=w->old[NODE],f=w->old[FACE],b=context.Bvar0;
  Symbol next=at(w,ctx_lift(n),b),edge=at(w,ctx_lift(e),next),last=at(w,ctx_lift(f),edge);
  Symbol all=quant_all_implies(set_in(b,ctx_lift(w->d)),eq_value(last,b));
  Symbol x=fol_witness(all,false),local=both(g,set_in(x,w->d)),nx=at(w,n,x);
  Theorem member=logic_and_right(logic_assume(local));
  Theorem nxIn=old_value_member(w,NODE,x,member);
  Theorem equation=logic_and_left(old_inverse_values(w,nx,nxIn));
  Theorem cancelled=point_inverse(w,NODE,x,member);
  Theorem row=chain(logic_eq_symmetry(equation),cancelled);
  Theorem identity=fol_all_intro(all,logic_curry(row));
  Theorem pieces=bool_implications_conjoin(w->finite,bool_implications_conjoin(w->p[NODE].permutation,
    bool_implications_conjoin(w->p[FACE].permutation,bool_implications_conjoin(w->p[EDGE].permutation,identity))));
  Symbol valid=require_is_finite_map(s),record=raw_map_record(w->d,n,f,e),out=cycled(s,w->map,1);
  Theorem validity=fol_rewrite_reverse(pieces,opened(valid,record,record));
  Theorem def=four_color_cycle_definition(s,w->map,1);
  validity=fol_rewrite_reverse(validity,proof_diagonal_congruence(valid,def));
  Theorem normalized=compose(validity,four_color_normalization_identity(require_to_finite_map(s),out));
  Symbol fields[]={w->d,n,f,e};
  return checked_selectors(s,out,validity,fields,normalized);
}

static Theorem cycle_law(DefinitionState *s,Symbol map,Theorem valid){
  Symbol g=get_thm(valid)->x;
  Theorem law=four_color_finitary_fact(s,"map-cycle-valid",map,Y);
  return apply(truth(g,law),valid);
}

static Theorem cycle_iterate_valid(DefinitionState *s,Symbol map,Theorem valid,unsigned steps){
  for(unsigned i=0;i<steps;++i){
    valid=logic_and_left(cycle_law(s,map,valid));
    map=cycled(s,map,1);
  }
  return valid;
}

static Theorem cyclic_orbits(DefinitionState *s,Symbol guard){
  Symbol out=cycled(s,X,1),orb=require_finite_orbit(s),d=p0(X),tail=p1(X),last=p1(tail);
  Symbol old[]={p0(last),p1(last),p0(tail)};
  Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  Symbol outD=unary(require_map_darts(s),out);
  Theorem facts=logic_and_right(cycle_law(s,X,logic_assume(guard))),carrier=logic_and_left(facts);
  Theorem rest=logic_and_right(facts),results[3];
  for(unsigned i=0;i<3;++i){
    Theorem graph=i==2?rest:logic_and_left(rest);
    Symbol newGraph=unary(selectors[i],out);
    Theorem fields=logic_eq_congruence(boolean.Pair,carrier,graph);
    Theorem change=fol_object_congruence(fields,term(orb,context.Bvar0,ctx_lift(Y)));
    results[i]=fol_align_conclusion(change,eq_value(term(orb,pair(outD,newGraph),Y),term(orb,pair(d,old[i]),Y)));
    if(i<2)rest=logic_and_right(rest);
  }
  return bool_implications_conjoin(results[0],bool_implications_conjoin(results[1],results[2]));
}

static Theorem cyclic_walkup(const Walkup *w,unsigned steps,Symbol g){
  DefinitionState *s=w->s;
  unsigned back=3-steps;
  Symbol op=steps==1?require_map_walkup_node(s):require_map_walkup_face(s);
  Symbol input=cycled(s,w->map,steps),out=term(op,w->map,w->z);
  Walkup mid=walkup(s,input,w->z);
  Theorem typed=cycle_iterate_valid(s,w->map,w->valid,steps);
  Theorem cycledInput=four_color_cycle_definition(s,w->map,steps);
  Theorem d=exact(g,proof_diagonal_congruence(boolean.P0,cycledInput));
  d=fol_align_conclusion(d,eq_value(mid.d,w->d));
  Theorem z=change_set(w->zIn,w->z,logic_eq_symmetry(d));
  Theorem edge=four_color_finitary_fact(s,"map-walkup-e-valid",input,w->z);
  Theorem deleted=logic_and_left(apply(truth(g,edge),bool_implications_conjoin(typed,z)));
  Theorem rotated=cycle_iterate_valid(s,mid.out,deleted,back);
  Theorem def=opened(op,w->map,w->z);
  def=proof_trans(def,fol_equal(get_thm(def)->f,cycled(s,mid.out,back)));
  Theorem validity=fol_rewrite_reverse(rotated,proof_diagonal_congruence(require_is_finite_map(s),def));

  Symbol cycles=require_map_cycle_once(s),e=mid.next[EDGE];
  Symbol fields[]={w->live,skip_graph(w,w->old[EDGE]),steps==1?e:skip_graph(w,w->old[NODE]),
    steps==2?e:skip_graph(w,w->old[FACE])};
  Symbol record=raw_map_record(fields[0],fields[1],fields[2],fields[3]);
  Theorem middle=walkup_record_definition(&mid);
  for(unsigned i=0;i<back;++i)middle=proof_diagonal_congruence(cycles,middle);
  Theorem raw=proof_trans(proof_trans(def,middle),four_color_cycle_definition(s,mid.record,back));
  FolFold unfold;fol_unfold_begin(&unfold,cycles);
  raw=proof_trans(raw,fol_equal(get_thm(raw)->f,record));
  fol_fold_end(&unfold);
  Theorem normalized=compose(validity,four_color_normalization_identity(require_to_finite_map(s),out));
  normalized=chain(normalized,exact(g,raw));
  return checked_selectors(s,out,validity,fields,normalized);
}

static Theorem unaffected_edge(const Walkup *w,Symbol x,Theorem inputs){
  Symbol g=get_thm(inputs)->x;
  Theorem in=logic_and_left(inputs),unchanged=logic_and_right(inputs);
  EdgeFormula formula=edge_at(w,x);
  Theorem read=read_edge(w,x,in);
  Symbol yes=both(g,formula.first),no=both(g,neg(formula.first));
  Theorem a[3]={logic_and_right(logic_assume(yes)),0,0};
  Theorem b[3]={logic_and_right(logic_assume(no)),logic_weaken(no,logic_and_left(unchanged)),
    logic_weaken(no,logic_and_right(unchanged))};
  Theorem first=edge_selected(w,x,logic_weaken(yes,read),a,0);
  Theorem second=edge_selected(w,x,logic_weaken(no,read),b,3);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(formula.first))),first,second);
}

static Theorem walkup_values(const Walkup *w,unsigned coupled,Symbol x,Theorem member){
  DefinitionState *s=w->s;
  Symbol g=get_thm(member)->x;
  const char *laws[]={"map-walkup-e-valid","map-walkup-n-valid","map-walkup-f-valid"};
  Symbol op[]={require_map_walkup_edge(s),require_map_walkup_node(s),require_map_walkup_face(s)};
  Symbol selector[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  Symbol out=term(op[coupled],w->map,w->z),input=cycled(s,w->map,coupled);
  Symbol mixed=term(w->edgeGraph,input,w->z);
  Theorem premise=bool_implications_conjoin(w->valid,w->zIn);
  Theorem law=four_color_finitary_fact(s,laws[coupled],w->map,w->z);
  Theorem parts=logic_and_right(logic_and_right(apply(truth(g,law),premise)));
  Theorem rotatedMember=member,coupledRead;
  if(coupled){
    Theorem rotation=four_color_cycle_definition(s,w->map,coupled);
    Theorem carrier=exact(g,proof_diagonal_congruence(boolean.P0,rotation));
    carrier=fol_align_conclusion(carrier,eq_value(p0(input),w->d));
    Theorem domain=fol_object_congruence(carrier,term(w->carrier,context.Bvar0,ctx_lift(w->z)));
    rotatedMember=change_set(member,x,logic_eq_symmetry(domain));
  }
  law=four_color_finitary_fact(s,"map-walkup-e-edge-value",pair(input,w->z),x);
  coupledRead=apply(truth(g,law),rotatedMember);
  Theorem row[3];
  for(unsigned i=0;i<3;++i){
    Symbol p=w->old[i],oldGraph=i==coupled?mixed:skip_graph(w,p),newGraph=unary(selector[i],out);
    Theorem equal=i==2?parts:logic_and_left(parts);
    Theorem field=move_graph(w,newGraph,oldGraph,x,equal);
    Theorem read=coupledRead;
    if(i!=coupled){
      law=four_color_finitary_fact(s,"permutation-skip-value",skip_input(w,p),x);
      read=apply(truth(g,law),member);
    }
    row[i]=chain(field,read);
    if(i<2)parts=logic_and_right(parts);
  }
  return bool_implications_conjoin(row[0],bool_implications_conjoin(row[1],row[2]));
}

static Theorem reject_last(Theorem yes,Theorem no,Symbol test){
  Theorem contradiction=logic_curry(logic_contradiction(yes,no,boolean.False));
  return fol_rewrite(contradiction,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem old_injective(const Walkup *w,unsigned field,Symbol a,Symbol b,Theorem ain,Theorem bin,Theorem equal){
  const WalkupPermutation *p=&w->p[field];
  Symbol g=get_thm(equal)->x;
  Theorem aDom=change_set(ain,a,logic_eq_symmetry(p->domain));
  Theorem bDom=change_set(bin,b,logic_eq_symmetry(p->domain));
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->injective),bool_implications_conjoin(
    bool_implications_conjoin(aDom,bDom),equal));
  FolFold raw;fol_unfold_begin(&raw,w->at);
  Theorem out=compose(data,fun_injective_values(p->graph,a,b));
  fol_fold_end(&raw);
  return fol_align_conclusion(out,eq_value(a,b));
}

static Theorem node_after_entry(const Walkup *w,Symbol x,Theorem in,Theorem faceHitsZ){
  Symbol g=get_thm(in)->x,n=w->old[NODE],t=edge_at(w,x).fex;
  Theorem old=apply(fol_all_eliminate(logic_weaken(g,w->product),x),in);
  return chain(logic_eq_symmetry(move_argument(w,n,t,w->z,faceHitsZ)),old);
}

static Theorem read_coupled_edge(const Walkup *w,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem theorem=four_color_finitary_fact(w->s,"map-walkup-e-edge-value",pair(w->map,w->z),x);
  return apply(truth(g,theorem),in);
}

static Theorem ordinary_skip_edge(const Walkup *w,Symbol x,Theorem in,Theorem test,bool hit){
  Symbol g=get_thm(in)->x,e=w->old[EDGE],z=w->z;
  EdgeFormula f=edge_at(w,x);
  Theorem theorem=four_color_finitary_fact(w->s,"permutation-skip-value",skip_input(w,e),x);
  Theorem read=apply(truth(g,theorem),in);
  return chain(read,four_color_walkup_choose(eq_value(f.ex,z),f.ez,f.ex,hit,test));
}

static Theorem loop_node_case(const Walkup *w,Symbol x,Theorem member,Theorem eUnfixed,Theorem nFixed){
  Symbol g=get_thm(member)->x,z=w->z,e=w->old[EDGE],n=w->old[NODE],nz=at(w,n,z);
  EdgeFormula f=edge_at(w,x);
  Theorem xData=old_member(w,x,member),read=read_coupled_edge(w,x,member);
  Symbol impossible=both(g,f.second),positive=both(g,f.third),negative=both(g,neg(f.third));
  Theorem hit=logic_and_right(logic_assume(impossible));
  Theorem from=logic_eq_symmetry(node_after_entry(w,x,logic_weaken(impossible,logic_and_left(xData)),hit));
  Theorem same=chain(from,logic_weaken(impossible,nFixed));
  Theorem noFace=reject_last(same,logic_weaken(impossible,logic_and_right(xData)),f.second);
  Theorem ifHit=logic_and_right(logic_assume(positive)),ifMiss=logic_and_right(logic_assume(negative));
  Theorem yes[3]={logic_weaken(positive,eUnfixed),logic_weaken(positive,noFace),ifHit};
  Theorem no[3]={logic_weaken(negative,eUnfixed),logic_weaken(negative,noFace),ifMiss};
  Theorem first=edge_selected(w,x,logic_weaken(positive,read),yes,2);
  first=chain(first,move_argument(w,e,nz,z,logic_weaken(positive,nFixed)));
  first=chain(first,logic_eq_symmetry(ordinary_skip_edge(w,x,logic_weaken(positive,member),ifHit,true)));
  Theorem second=edge_selected(w,x,logic_weaken(negative,read),no,3);
  second=chain(second,logic_eq_symmetry(ordinary_skip_edge(w,x,logic_weaken(negative,member),ifMiss,false)));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(f.third))),first,second);
}

static Theorem loop_face_case(const Walkup *w,Symbol x,Theorem member,Theorem eUnfixed,Theorem fFixed){
  Symbol g=get_thm(member)->x,z=w->z,p=w->old[FACE],fz=at(w,p,z);
  EdgeFormula f=edge_at(w,x);
  Symbol positive=both(g,f.third),negative=both(g,neg(f.third)),impossible=both(negative,f.second);
  Theorem read=read_coupled_edge(w,x,member);
  Theorem hit=logic_and_right(logic_assume(positive)),miss=logic_and_right(logic_assume(negative));
  Theorem fixed=chain(move_argument(w,p,f.ex,z,hit),logic_weaken(positive,fFixed));
  Theorem xIn=logic_and_left(old_member(w,x,member)),exIn=old_value_member(w,EDGE,x,xIn);
  Theorem equal=chain(logic_and_right(logic_assume(impossible)),logic_eq_symmetry(logic_weaken(impossible,fFixed)));
  equal=fol_align_conclusion(equal,eq_value(f.fex,fz));
  Theorem bad=old_injective(w,FACE,f.ex,z,logic_weaken(impossible,exIn),logic_weaken(impossible,w->zIn),equal);
  Theorem noFace=reject_last(bad,logic_weaken(impossible,miss),f.second);
  Theorem yes[3]={logic_weaken(positive,eUnfixed),fixed,0};
  Theorem no[3]={logic_weaken(negative,eUnfixed),noFace,miss};
  Theorem first=edge_selected(w,x,logic_weaken(positive,read),yes,1);
  first=chain(first,logic_eq_symmetry(ordinary_skip_edge(w,x,logic_weaken(positive,member),hit,true)));
  Theorem second=edge_selected(w,x,logic_weaken(negative,read),no,3);
  second=chain(second,logic_eq_symmetry(ordinary_skip_edge(w,x,logic_weaken(negative,member),miss,false)));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(f.third))),first,second);
}

static Theorem loop_edge_at(const Walkup *w,Symbol x,Theorem in,Theorem loop){
  DefinitionState *s=w->s;
  Symbol g=get_thm(in)->x,z=w->z,e=w->old[EDGE],n=w->old[NODE],f=w->old[FACE];
  Symbol eFixed=eq_value(at(w,e,z),z),nFixed=eq_value(at(w,n,z),z),fFixed=eq_value(at(w,f,z),z);
  Symbol yes=both(g,eFixed),no=both(g,neg(eFixed));
  Theorem member=logic_weaken(yes,in),raw=read_coupled_edge(w,x,member),fixed=logic_and_right(logic_assume(yes));
  Theorem choose[3]={fixed,0,0};
  Theorem first=edge_selected(w,x,raw,choose,0);
  Theorem law=four_color_finitary_fact(s,"permutation-skip-fixed",skip_input(w,e),x);
  Theorem typed=bool_implications_conjoin(logic_weaken(yes,w->p[EDGE].permutation),logic_weaken(yes,w->zIn));
  Theorem skip=apply(truth(yes,law),bool_implications_conjoin(bool_implications_conjoin(typed,member),fixed));
  first=chain(first,logic_eq_symmetry(skip));
  Symbol absent=neg(eFixed),others=term(boolean.Or,nFixed,fFixed);
  Theorem expanded=fol_rewrite(logic_weaken(no,loop),opened(require_walkup_loop(s),w->map,z));
  expanded=fol_align_conclusion(expanded,term(boolean.Or,eFixed,others));
  Symbol reject=both(no,eFixed),handle=both(no,others);
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(reject)),logic_extract(reject,absent),others);
  Theorem remaining=logic_or_cases(expanded,impossible,logic_and_right(logic_assume(handle)));
  Symbol nCase=both(no,nFixed),fCase=both(no,fFixed);
  Theorem second=loop_node_case(w,x,logic_weaken(nCase,in),logic_extract(nCase,absent),
    logic_and_right(logic_assume(nCase)));
  Theorem third=loop_face_case(w,x,logic_weaken(fCase,in),logic_extract(fCase,absent),
    logic_and_right(logic_assume(fCase)));
  Theorem rest=logic_or_cases(remaining,second,third);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(eFixed))),first,rest);
}

static Theorem loop_edge_graph(const Walkup *w,Theorem loop){
  DefinitionState *s=w->s;
  Symbol g=get_thm(loop)->x,q=w->next[EDGE],p=skip_graph(w,w->old[EDGE]);
  Symbol body,graph;
  Theorem qDef=edge_definition(w,&body,&graph);
  Theorem qFn=fol_rewrite_reverse(truth(g,fun_graph_function(s,w->live,body)),
    proof_diagonal_congruence(require_function(s),qDef));
  Theorem qDom=chain(exact(g,proof_diagonal_congruence(require_function_domain(s),qDef)),
    truth(g,fun_graph_domain(s,w->live,body)));
  qDom=fol_align_conclusion(qDom,eq_value(fun_domain(q),w->live));
  Theorem law=four_color_finitary_fact(s,"permutation-skip-valid",skip_input(w,w->old[EDGE]),Y);
  WalkupPermutation oldSkip=permutation_data(s,w->live,p,apply(truth(g,law),skip_types(w,EDGE,g)));
  Theorem ext=fun_extensionality(q,p);
  ThmBody cond=view(get_thm(ext)->x,boolean.And),tail=view(cond.y,boolean.And);
  Symbol all=tail.y,x=fol_witness(all,false),local=both(g,set_in(x,fun_domain(q)));
  Theorem in=change_set(logic_and_right(logic_assume(local)),x,qDom);
  Theorem result=loop_edge_at(w,x,in,loop);
  FolFold raw;fol_unfold_begin(&raw,w->at);
  result=fol_align_conclusion(result,eq_value(fun_apply(q,x),fun_apply(p,x)));
  fol_fold_end(&raw);
  Theorem agreement=fol_all_intro(all,logic_curry(result));
  Theorem same=chain(qDom,logic_eq_symmetry(oldSkip.domain));
  Theorem data=bool_implications_conjoin(bool_implications_conjoin(qFn,logic_and_left(oldSkip.injective)),
    bool_implications_conjoin(same,agreement));
  return apply(truth(g,ext),data);
}

typedef struct {
  const Walkup *w;
  Symbol a,b;
  Theorem oldA,live[2],different,eAtA,fAtB,notEz,notFz;
} EdgeSuccessorSwap;

static EdgeSuccessorSwap edge_successor_swap(const Walkup *w,Theorem noLoop){
  DefinitionState *s=w->s;
  Symbol g=get_thm(noLoop)->x,z=w->z,e=w->old[EDGE],n=w->old[NODE],f=w->old[FACE],fz=at(w,f,z);
  Symbol a=at(w,fun_inverse(e),z),b=at(w,n,z),eb=at(w,e,b);
  Symbol tests[]={eq_value(at(w,e,z),z),eq_value(b,z),eq_value(fz,z)};
  Theorem stated=fol_rewrite(noLoop,proof_diagonal_congruence(boolean.Not,opened(require_walkup_loop(s),w->map,z)));
  Symbol disjunction=term(boolean.Or,tests[0],term(boolean.Or,tests[1],tests[2]));
  Symbol all=both(neg(tests[0]),both(neg(tests[1]),neg(tests[2])));
  Theorem absent=fol_rewrite(stated,boolean_equation(neg(disjunction),all,3,tests));
  Theorem noE=logic_and_left(absent),noN=logic_and_left(logic_and_right(absent)),noF=logic_and_right(logic_and_right(absent));
  Theorem findA=inverse_read(w,&w->p[EDGE],z,logic_weaken(g,w->zIn));
  Theorem aIn=logic_and_left(findA),eAtA=logic_and_right(findA);
  Theorem bIn=old_value_member(w,NODE,z,logic_weaken(g,w->zIn));
  Theorem value=logic_and_left(old_inverse_values(w,b,bIn));
  Theorem fAtB=chain(logic_eq_symmetry(value),point_inverse(w,NODE,z,logic_weaken(g,w->zIn)));
  Symbol ez=at(w,e,z);
  Symbol aIsZ=eq_value(a,z),first=both(g,aIsZ);
  Theorem bad=move_argument(w,e,a,z,logic_and_right(logic_assume(first)));
  bad=chain(logic_eq_symmetry(bad),logic_weaken(first,eAtA));
  bad=fol_align_conclusion(bad,eq_value(ez,z));
  Theorem aNotZ=reject_last(bad,logic_weaken(first,noE),aIsZ);
  Theorem aLive=rewrite(bool_implications_conjoin(aIn,aNotZ),logic_eq_symmetry(delete_membership(w,w->d,a,g)));
  Theorem bLive=rewrite(bool_implications_conjoin(bIn,noN),logic_eq_symmetry(delete_membership(w,w->d,b,g)));
  Symbol ab=eq_value(a,b),second=both(g,ab);
  Theorem x=move_argument(w,e,a,b,logic_and_right(logic_assume(second)));
  Theorem eBZ=chain(logic_eq_symmetry(x),logic_weaken(second,eAtA));
  Theorem fBZ=move_argument(w,f,eb,z,eBZ);
  Theorem wrong=chain(logic_eq_symmetry(fBZ),logic_weaken(second,fAtB));
  Theorem different=reject_last(wrong,logic_weaken(second,noF),ab);
  return (EdgeSuccessorSwap){.w=w,.a=a,.b=b,.oldA=aIn,.live={aLive,bLive},
    .different=different,.eAtA=eAtA,.fAtB=fAtB,.notEz=noE,.notFz=noF};
}

static Theorem no_face_entry(const Walkup *w,Symbol x,Theorem in,Theorem notB){
  Symbol g=get_thm(in)->x,test=edge_at(w,x).second,local=both(g,test);
  Theorem yes=logic_eq_symmetry(node_after_entry(w,x,logic_weaken(local,in),logic_and_right(logic_assume(local))));
  return reject_last(yes,logic_weaken(local,notB),test);
}

static Theorem no_edge_entry(const EdgeSuccessorSwap *v,Symbol x,Theorem in,Theorem notA){
  const Walkup *w=v->w;
  Symbol g=get_thm(in)->x,test=edge_at(w,x).third,local=both(g,test);
  Theorem hit=logic_and_right(logic_assume(local));
  Theorem values=chain(hit,logic_eq_symmetry(logic_weaken(local,v->eAtA)));
  Theorem equal=old_injective(w,EDGE,x,v->a,logic_weaken(local,in),logic_weaken(local,v->oldA),values);
  return reject_last(equal,logic_weaken(local,notA),test);
}

static Theorem skip_at_other_cut(const EdgeSuccessorSwap *v,Symbol g){
  const Walkup *w=v->w;
  Symbol z=w->z,b=v->b,test=edge_at(w,b).third,local=both(g,test);
  Symbol face=w->old[FACE],eb=at(w,w->old[EDGE],b);
  Theorem transfer=move_argument(w,face,eb,z,logic_and_right(logic_assume(local)));
  Theorem wrong=chain(logic_eq_symmetry(transfer),logic_weaken(local,v->fAtB));
  Theorem miss=reject_last(wrong,logic_weaken(local,v->notFz),test);
  return ordinary_skip_edge(w,b,logic_weaken(g,v->live[1]),miss,false);
}

static Theorem swapped_edge_row(const EdgeSuccessorSwap *v,Symbol x,Theorem member){
  const Walkup *w=v->w;
  Symbol g=get_thm(member)->x,a=v->a,b=v->b,e=w->old[EDGE],f=w->old[FACE];
  Symbol p=skip_graph(w,e),pa=at(w,p,a),pb=at(w,p,b),px=at(w,p,x);
  Symbol first=eq_value(x,a),second=eq_value(x,b),tail=ite(second,pa,px);
  Symbol yes=both(g,first),no=both(g,neg(first)),node=both(no,second),ordinary=both(no,neg(second));
  Theorem xIn=logic_and_left(old_member(w,x,member)),raw=read_coupled_edge(w,x,member);

  Theorem xA=logic_and_right(logic_assume(yes));
  Theorem xBtest=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(xA),b,false);
  Theorem xNotB=rewrite(logic_weaken(yes,v->different),logic_eq_congruence(boolean.Not,xBtest,xBtest));
  Theorem faceMiss=no_face_entry(w,x,logic_weaken(yes,xIn),xNotB);
  Theorem edgeHit=chain(move_argument(w,e,x,a,xA),logic_weaken(yes,v->eAtA));
  Theorem condA[3]={logic_weaken(yes,v->notEz),faceMiss,edgeHit};
  Theorem onA=edge_selected(w,x,logic_weaken(yes,raw),condA,2);
  Theorem dst=skip_at_other_cut(v,yes);
  onA=chain(onA,logic_eq_symmetry(dst));
  onA=chain(onA,logic_eq_symmetry(four_color_walkup_choose(first,pb,tail,true,xA)));

  Theorem xB=logic_and_right(logic_assume(node));
  Theorem eB=move_argument(w,e,x,b,xB);
  Theorem fB=move_argument(w,f,at(w,e,x),at(w,e,b),eB);
  Theorem faceHit=chain(fB,logic_weaken(node,v->fAtB));
  Theorem condB[3]={logic_weaken(node,v->notEz),faceHit,0};
  Theorem onB=edge_selected(w,x,logic_weaken(node,raw),condB,1);
  Theorem src=ordinary_skip_edge(w,a,logic_weaken(node,v->live[0]),logic_weaken(node,v->eAtA),true);
  onB=chain(onB,logic_eq_symmetry(src));
  Theorem bResult=four_color_walkup_choose(first,pb,tail,false,logic_extract(node,neg(first)));
  bResult=chain(bResult,four_color_walkup_choose(second,pa,px,true,xB));
  onB=chain(onB,logic_eq_symmetry(bResult));

  Theorem xNotA=logic_extract(ordinary,neg(first)),xNotBOrd=logic_and_right(logic_assume(ordinary));
  Theorem old=logic_weaken(ordinary,xIn);
  Theorem eMiss=no_edge_entry(v,x,old,xNotA),fMiss=no_face_entry(w,x,old,xNotBOrd);
  Theorem condOrd[3]={logic_weaken(ordinary,v->notEz),fMiss,eMiss};
  Theorem outside=edge_selected(w,x,logic_weaken(ordinary,raw),condOrd,3);
  Theorem unchanged=ordinary_skip_edge(w,x,logic_weaken(ordinary,member),eMiss,false);
  outside=chain(outside,logic_eq_symmetry(unchanged));
  Theorem other=four_color_walkup_choose(first,pb,tail,false,xNotA);
  other=chain(other,four_color_walkup_choose(second,pa,px,false,xNotBOrd));
  outside=chain(outside,logic_eq_symmetry(other));

  Theorem rest=logic_or_cases(truth(no,proof_symm(bool_or_complement(second))),onB,outside);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(first))),onA,rest);
}

static Theorem live_orbit(const Walkup *w,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,old=w->old[EDGE];
  Theorem law=four_color_finitary_fact(w->s,"permutation-skip-orbit",skip_input(w,old),x);
  return apply(truth(g,law),bool_implications_conjoin(skip_types(w,EDGE,g),member));
}

static Theorem old_same_orbit(const Walkup *w,Symbol root,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,old=pair(w->d,w->old[EDGE]);
  Theorem law=four_color_finitary_fact(w->s,"orbit-equal",old,pair(root,x));
  Theorem proof=bool_implications_conjoin(logic_weaken(g,w->finite),
    bool_implications_conjoin(logic_weaken(g,w->p[EDGE].permutation),member));
  return apply(truth(g,law),proof);
}

static Theorem cross_is_same_orbit(const EdgeSuccessorSwap *v,Symbol g){
  const Walkup *w=v->w;
  DefinitionState *s=w->s;
  Symbol e=w->old[EDGE],a=v->a,b=v->b,z=w->z,op=require_finite_orbit(s),old=pair(w->d,e);
  Symbol after=pair(w->live,skip_graph(w,e)),oa=term(op,old,a),ob=term(op,old,b);
  Symbol ra=term(op,after,a),rb=term(op,after,b),same=eq_value(ra,rb);
  Symbol crossOp=require_walkup_cross_edge(s),cross=term(crossOp,w->map,z);
  Theorem crossDefinition=opened(crossOp,w->map,z);
  Theorem closed=apply(truth(g,four_color_finitary_fact(s,"permutation-closed-carrier",w->d,e)),w->p[EDGE].permutation);
  Theorem orbitClosed=apply(truth(g,four_color_finitary_fact(s,"orbit-closed",old,a)),closed);
  Theorem aIn=apply(truth(g,four_color_finitary_fact(s,"orbit-self",old,a)),v->oldA);
  Theorem step=apply(fol_all_eliminate(fol_rewrite(orbitClosed,opened(require_closed_under(s),oa,e)),a),aIn);
  Theorem zInA=change_point(step,oa,v->eAtA);
  Theorem aToZ=old_same_orbit(w,a,z,zInA);
  Theorem aResidual=live_orbit(w,a,v->live[0]),bResidual=live_orbit(w,b,v->live[1]);
  Symbol yes=both(g,cross),back=both(g,same);
  Theorem zInB=fol_rewrite(logic_and_right(logic_assume(yes)),crossDefinition);
  Theorem bToZ=old_same_orbit(w,b,z,zInB);
  Theorem oldSame=chain(logic_weaken(yes,aToZ),logic_eq_symmetry(bToZ));
  oldSame=fol_align_conclusion(oldSame,eq_value(oa,ob));
  Theorem move=fol_object_congruence(oldSame,term(w->carrier,context.Bvar0,ctx_lift(z)));
  Theorem forward=chain(chain(logic_weaken(yes,aResidual),move),logic_eq_symmetry(logic_weaken(yes,bResidual)));
  forward=fol_align_conclusion(forward,same);

  Theorem self=apply(truth(back,four_color_finitary_fact(s,"orbit-self",after,a)),logic_weaken(back,v->live[0]));
  Theorem shared=change_set(self,a,logic_and_right(logic_assume(back)));
  Theorem residual=change_set(shared,a,bResidual);
  Theorem original=logic_and_left(rewrite(residual,delete_membership(w,ob,a,back)));
  Theorem bToA=old_same_orbit(w,b,a,original);
  Theorem root=change_set(logic_weaken(back,zInA),z,logic_eq_symmetry(bToA));
  Theorem backward=fol_rewrite_reverse(root,crossDefinition);
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}

static Theorem walkup_edge_swap(const Walkup *w,Theorem noLoop){
  DefinitionState *s=w->s;
  Symbol g=get_thm(noLoop)->x,p=skip_graph(w,w->old[EDGE]),q=w->next[EDGE];
  Symbol data=pair(w->live,pair(p,q)),op=require_permutation_successor_swap(s);
  EdgeSuccessorSwap swap=edge_successor_swap(w,noLoop);
  Theorem definition=opened(op,data,pair(swap.a,swap.b));
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),local=both(g,set_in(x,w->live));
  Theorem row=swapped_edge_row(&swap,x,logic_and_right(logic_assume(local)));
  Theorem rows=fol_rewrite_reverse(fol_all_intro(all,logic_curry(row)),definition);
  Theorem typed=bool_implications_conjoin(swap.live[0],bool_implications_conjoin(swap.live[1],swap.different));
  Theorem match=cross_is_same_orbit(&swap,g);
  return bool_implications_conjoin(typed,bool_implications_conjoin(rows,match));
}

static Theorem third_fixed_by_inverse(const Walkup *w,unsigned inverseField,unsigned innerField,
    unsigned resultField,Theorem inverseFix,Theorem innerFix){
  Symbol g=get_thm(inverseFix)->x,z=w->z,inv=fun_inverse(w->old[inverseField]);
  Theorem typed=logic_weaken(g,w->zIn),value=point_inverse(w,inverseField,z,typed);
  Theorem same=move_argument(w,inv,at(w,w->old[inverseField],z),z,inverseFix);
  Theorem inverse=chain(logic_eq_symmetry(same),value);
  Theorem product=old_inverse_values(w,z,typed);
  product=inverseField==NODE?logic_and_left(product):logic_and_right(product);
  Symbol outer=w->old[resultField],inside=at(w,w->old[innerField],z);
  Theorem read=move_argument(w,outer,inside,z,innerFix);
  return chain(logic_eq_symmetry(chain(product,read)),inverse);
}

static Theorem two_fields_fix(const Walkup *w){
  Symbol g=get_thm(w->zIn)->x,z=w->z,val[3],fixed[3];
  for(unsigned i=0;i<3;++i){val[i]=at(w,w->old[i],z);fixed[i]=eq_value(val[i],z);}
  Symbol en=both(g,both(fixed[EDGE],fixed[NODE]));
  Symbol ef=both(g,both(fixed[EDGE],fixed[FACE]));
  Symbol nf=both(g,both(fixed[NODE],fixed[FACE]));
  Theorem a=logic_and_right(logic_assume(en)),b=logic_and_right(logic_assume(ef));
  Theorem c=logic_and_right(logic_assume(nf));
  Theorem f=third_fixed_by_inverse(w,NODE,EDGE,FACE,logic_and_right(a),logic_and_left(a));
  Theorem face=move_argument(w,w->old[FACE],val[EDGE],z,logic_and_left(b));
  face=chain(face,logic_and_right(b));
  Theorem n=node_after_entry(w,z,logic_weaken(ef,w->zIn),face);
  Theorem e=third_fixed_by_inverse(w,FACE,NODE,EDGE,logic_and_right(c),logic_and_left(c));
  return bool_implications_conjoin(logic_curry(f),bool_implications_conjoin(logic_curry(n),logic_curry(e)));
}

Theorem four_color_walkup_edge(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool point=!strcmp(name,"map-walkup-e-edge-value"),step=!strcmp(name,"map-walkup-e-step");
  bool loop=!strcmp(name,"map-walkup-e-loop-edge");
  bool swap=!strcmp(name,"map-walkup-e-edge-swap");
  bool fixed=!strcmp(name,"map-walkup-e-two-fixed");
  if(point){
    (void)fun_graph_value(s,X,Y,X);
  }else if(step){
    const char *laws[]={"map-walkup-e-edge-value","delete-dart-carrier-member","permutation-skip-valid",
      "permutation-skip-inverse","permutation-skip-value","map-inverse-values"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_apply_range(X,Y);
    (void)fun_inverse_readback(X,Y);
    (void)fun_inverse_value(X,Y);
    (void)fun_injective_values(X,X,Y);
  }else if(loop){
    const char *laws[]={"map-walkup-e-edge-value","delete-dart-carrier-member","permutation-skip-valid",
      "permutation-skip-value","permutation-skip-fixed"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_graph_function(s,X,Y);
    (void)fun_graph_domain(s,X,Y);
    (void)fun_extensionality(X,Y);
    (void)fun_apply_range(X,Y);
    (void)fun_injective_values(X,X,Y);
  }else if(swap){
    const char *laws[]={"map-walkup-e-edge-value","delete-dart-carrier-member","permutation-skip-value",
      "permutation-skip-orbit","map-inverse-values","permutation-closed-carrier","orbit-self","orbit-closed","orbit-equal"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_apply_range(X,Y);
    (void)fun_inverse_readback(X,Y);
    (void)fun_inverse_value(X,Y);
    (void)fun_injective_values(X,X,Y);
  }else if(fixed){
    (void)four_color_finitary_fact(s,"map-inverse-values",X,Y);
    (void)fun_inverse_value(X,Y);
  }else{
    theory_require(!strcmp(name,"map-walkup-e-valid"),"unknown WalkupE proof");
    const char *laws[]={"map-walkup-e-step","map-from-functions","permutation-closed-carrier","permutation-skip-valid"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)cardinal_truth(s,"finite-subset",X,Y);
    (void)fun_graph_function(s,X,Y);
    (void)fun_graph_domain(s,X,Y);
  }
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_delete_dart_carrier(s),0,2},
    {require_permutation_skip(s),0,2},{require_walkup_edge_graph(s),0,2},{require_map_walkup_edge(s),0,2},
    {require_function_graph(s),2,2},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},
    {require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1},{require_finite(s),0,1},
    {require_finite_orbit(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),result;
  Walkup w=walkup(s,point||step?p0(X):X,point||step?p1(X):Y);
  if(point)result=read_edge(&w,Y,input);
  else{
    walkup_hypotheses(&w,step||loop||swap?logic_and_left(input):input);
    if(step)result=coupled_step(&w,Y,logic_and_right(input));
    else if(loop)result=loop_edge_graph(&w,logic_and_right(input));
    else if(swap)result=walkup_edge_swap(&w,logic_and_right(input));
    else if(fixed)result=two_fields_fix(&w);
    else result=walkup_valid(&w,law.x);
  }
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

Theorem four_color_walkup_cycle(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool cycle=!strcmp(name,"map-cycle-valid"),orbits=!strcmp(name,"map-cycle-orbits");
  bool unchanged=!strcmp(name,"map-walkup-e-unchanged"),isNode=!strcmp(name,"map-walkup-n-valid");
  bool eValues=!strcmp(name,"map-walkup-e-values"),nValues=!strcmp(name,"map-walkup-n-values");
  bool fValues=!strcmp(name,"map-walkup-f-values"),values=eValues||nValues||fValues;
  if(cycle){
    (void)four_color_finitary_fact(s,"map-inverse-values",X,Y);
    (void)fun_apply_range(X,Y);
    (void)fun_inverse_value(X,Y);
  }else if(unchanged){
    (void)fun_graph_value(s,X,Y,X);
  }else if(values){
    const char *law=eValues?"map-walkup-e-valid":nValues?"map-walkup-n-valid":"map-walkup-f-valid";
    (void)four_color_finitary_fact(s,law,X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-e-edge-value",X,Y);
    (void)four_color_finitary_fact(s,"permutation-skip-value",X,Y);
  }else{
    (void)four_color_finitary_fact(s,"map-cycle-valid",X,Y);
    if(!orbits)(void)four_color_finitary_fact(s,"map-walkup-e-valid",X,Y);
  }
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_delete_dart_carrier(s),0,2},
    {require_permutation_skip(s),0,2},{require_walkup_edge_graph(s),0,2},{require_map_walkup_edge(s),0,2},
    {require_function_graph(s),2,2},{require_permutation_on(s),0,2},{require_is_finite_map(s),0,1},
    {require_to_finite_map(s),0,1},{require_map_cycle_once(s),0,1},{require_finite_orbit(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),result;
  bool point=unchanged||values;
  Walkup w=walkup(s,point?p0(X):X,point?p1(X):Y);
  if(cycle){
    raw_map_validity(&w,input);
    result=cycle_valid(&w);
  }else if(orbits)result=cyclic_orbits(s,law.x);
  else if(unchanged)result=unaffected_edge(&w,Y,input);
  else if(values){
    walkup_hypotheses(&w,logic_and_left(input));
    result=walkup_values(&w,eValues?0:nValues?1:2,Y,logic_and_right(input));
  }
  else{
    theory_require(isNode||!strcmp(name,"map-walkup-f-valid"),"unknown cyclic Walkup proof");
    walkup_hypotheses(&w,input);
    result=cyclic_walkup(&w,isNode?1:2,law.x);
  }
  if(values){
    FolFold raw;fol_unfold_begin(&raw,require_map_cycle_once(s));
    result=fol_align_conclusion(result,law.y);
    fol_fold_end(&raw);
  }else result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
