#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/four-color/contracts.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/graphs.h"
#include <string.h>

enum { EDGE, NODE, FACE };

typedef struct {
  DefinitionState *s;
  Symbol g,m[3],out,z,ez,rawD[2],d[2],live[2],field[2][3],raw[2][3];
  Symbol at,drop,normalize,plain,planar,closed,closedUnder,darts,selector[3];
  Theorem base,normal[2],valid[3],plainOld,in[2],rawCarrier[2],firstClipped,secondClipped,definition;
} PairedWalkup;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem eq){return truth(g,eq_introduce(eq));}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem kernel_chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem rewrite(Theorem proof,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem reject(Symbol test,Theorem impossible){
  return fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contradict(Theorem on,Theorem off){
  off=fol_align_conclusion(off,neg(get_thm(on)->y));
  return logic_contradiction(on,off,boolean.False);
}

static Theorem fact(DefinitionState *s,const char *name,Symbol map,Symbol x,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,map,x));
}

static Symbol at(const PairedWalkup *v,Symbol graph,Symbol x){return term(v->at,graph,x);}
static Symbol field(const PairedWalkup *v,unsigned stage,unsigned which,Symbol x){
  return at(v,unary(v->selector[which],v->m[stage]),x);
}

static Theorem change_set(Symbol x,Theorem member,Theorem equal){
  Theorem move=fol_object_congruence(logic_weaken(get_thm(member)->x,equal),set_in(ctx_lift(x),context.Bvar0));
  return rewrite(member,move);
}

static Theorem change_point(Theorem equal,Symbol set,Theorem member){
  Theorem move=fol_object_congruence(equal,set_in(context.Bvar0,ctx_lift(set)));
  return rewrite(member,move);
}

static Theorem delete_member(const PairedWalkup *v,Symbol domain,Symbol z,Symbol x){
  Theorem law=four_color_finitary_fact(v->s,"delete-dart-carrier-member",pair(domain,pair(boolean.False,z)),x);
  ThmBody eq=view(get_thm(law)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(law,equality_axioms.Eq,eq.x,eq.y));
}

static Theorem plain_at(const PairedWalkup *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=fol_rewrite(logic_weaken(g,v->plainOld),opened(v->plain,v->m[0],v->m[0]));
  Symbol y=field(v,0,EDGE,x);
  Theorem actual=apply(fol_all_eliminate(rule,x),member);
  return fol_align_conclusion(actual,both(eq_value(field(v,0,EDGE,y),x),neg(eq_value(y,x))));
}

static Theorem value_member(const PairedWalkup *v,Symbol map,unsigned which,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,d=unary(v->darts,map),graph=unary(v->selector[which],map);
  Theorem closed=fact(v->s,"map-closed-carrier",map,Y,g);
  Theorem parts=fol_rewrite(closed,opened(v->closed,map,d));
  if(which==EDGE)parts=logic_and_left(parts);
  else parts=which==NODE?logic_and_left(logic_and_right(parts)):logic_and_right(logic_and_right(parts));
  Theorem rule=fol_rewrite(parts,opened(v->closedUnder,d,graph));
  Theorem value=apply(fol_all_eliminate(rule,x),member);
  return fol_align_conclusion(value,set_in(at(v,graph,x),d));
}

static Theorem as_raw_value(const PairedWalkup *v,unsigned i,unsigned j,Symbol x,Symbol g){
  Theorem graph=four_color_raw_map_field(v->s,v->selector[j],v->m[i],v->raw[i][j],v->normal[i]);
  graph=logic_weaken(g,graph);
  Theorem current=fol_object_congruence(graph,at(v,context.Bvar0,ctx_lift(x)));
  return fol_align_conclusion(current,eq_value(field(v,i,j,x),at(v,v->raw[i][j],x)));
}

static PairedWalkup paired_walkup(DefinitionState *s,Symbol m,Symbol z,Theorem base){
  Symbol g=get_thm(base)->x,nWalk=require_map_walkup_node(s),eWalk=require_map_walkup_edge(s);
  Symbol atOp=require_graph_apply(s),edge=require_map_edge(s),darts=require_map_darts(s),drop=require_delete_dart_carrier(s);
  Symbol ez=term(atOp,unary(edge,m),z),mid=term(nWalk,m,z),out=term(eWalk,mid,ez);
  Symbol paired=require_map_paired_walkup(s);
  PairedWalkup v={.s=s,.g=g,.m={m,mid,out},.out=term(paired,m,z),.z=z,.ez=ez,.at=atOp,.drop=drop,
    .rawD={p0(m),p0(mid)},.d={unary(darts,m),unary(darts,mid)},.darts=darts,
    .normalize=require_to_finite_map(s),.plain=require_map_plain(s),.planar=require_map_planar(s),
    .closed=require_map_closed(s),.closedUnder=require_closed_under(s),
    .selector={edge,require_map_node(s),require_map_face(s)},.base=base};
  v.live[0]=term(drop,v.rawD[0],z);
  v.live[1]=term(drop,v.live[0],ez);
  for(unsigned i=0;i<2;++i){
    Symbol tail=p1(v.m[i]),last=p1(tail);
    v.raw[i][EDGE]=p0(tail);v.raw[i][NODE]=p0(last);v.raw[i][FACE]=p1(last);
    for(unsigned j=0;j<3;++j)v.field[i][j]=unary(v.selector[j],v.m[i]);
  }
  Theorem inputs=logic_and_left(base);
  v.valid[0]=logic_and_left(inputs);v.plainOld=logic_and_right(inputs);
  v.in[0]=logic_and_right(base);
  v.normal[0]=compose(v.valid[0],four_color_normalization_identity(v.normalize,m));
  v.rawCarrier[0]=four_color_raw_map_field(s,darts,m,v.rawD[0],v.normal[0]);
  Theorem begin=bool_implications_conjoin(v.valid[0],v.in[0]);
  Theorem first=apply(fact(s,"map-walkup-n-valid",m,z,g),begin);
  v.valid[1]=logic_and_left(first);
  v.normal[1]=compose(v.valid[1],four_color_normalization_identity(v.normalize,mid));
  v.rawCarrier[1]=four_color_raw_map_field(s,darts,mid,v.rawD[1],v.normal[1]);
  v.firstClipped=chain(logic_eq_symmetry(v.rawCarrier[1]),logic_and_left(logic_and_right(first)));

  Theorem zNormal=change_set(z,v.in[0],logic_eq_symmetry(v.rawCarrier[0]));
  Theorem ezOld=value_member(&v,m,EDGE,z,zNormal);
  Theorem distinct=logic_and_right(plain_at(&v,z,zNormal));
  Theorem old=change_set(ez,ezOld,v.rawCarrier[0]);
  Theorem live=fol_rewrite_reverse(bool_implications_conjoin(old,distinct),delete_member(&v,v.rawD[0],z,ez));
  v.in[1]=change_set(ez,live,logic_eq_symmetry(v.firstClipped));

  Theorem next=bool_implications_conjoin(v.valid[1],v.in[1]);
  Theorem second=apply(fact(s,"map-walkup-e-valid",mid,ez,g),next);
  v.valid[2]=logic_and_left(second);
  v.secondClipped=logic_and_left(logic_and_right(second));
  FolFold raw[2];
  fol_unfold_begin(&raw[0],paired);
  fol_unfold_begin(&raw[1],edge);
  v.definition=opened(paired,m,z);
  v.definition=kernel_chain(v.definition,fol_equal(get_thm(v.definition)->f,out));
  fol_fold_end(&raw[1]);
  fol_fold_end(&raw[0]);
  return v;
}

static Theorem first_inputs(const PairedWalkup *v,Symbol g){
  return bool_implications_conjoin(logic_weaken(g,v->valid[0]),logic_weaken(g,v->in[0]));
}

static Theorem second_inputs(const PairedWalkup *v,Symbol g){
  return bool_implications_conjoin(logic_weaken(g,v->valid[1]),logic_weaken(g,v->in[1]));
}

static Theorem reduced_clips(const PairedWalkup *v){
  Symbol g=v->g,dart=v->darts,b=context.Bvar0,raw=term(v->drop,b,ctx_lift(v->ez));
  Theorem clips=chain(v->secondClipped,fol_object_congruence(v->firstClipped,raw));
  Theorem norm=compose(v->valid[2],four_color_normalization_identity(v->normalize,v->m[2]));
  Theorem rawField=four_color_raw_map_field(v->s,dart,v->m[2],p0(v->m[2]),norm);
  Theorem actual=exact(g,proof_diagonal_congruence(dart,v->definition));
  Theorem projection=exact(g,proof_diagonal_congruence(boolean.P0,v->definition));
  return bool_implications_conjoin(chain(actual,clips),chain(chain(projection,logic_eq_symmetry(rawField)),clips));
}

static Theorem reduction_planar(const PairedWalkup *v){
  DefinitionState *s=v->s;
  Symbol g=both(v->g,unary(v->planar,v->m[0]));
  Theorem plan=logic_and_right(logic_assume(g));
  Theorem input=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(g,v->valid[0]),plan),
    logic_weaken(g,v->in[0]));
  Theorem before=apply(fact(s,"map-walkup-n-planar",v->m[0],v->z,g),input);
  Theorem second=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(g,v->valid[1]),before),
    logic_weaken(g,v->in[1]));
  Theorem after=apply(fact(s,"map-walkup-e-planar",v->m[1],v->ez,g),second);
  return logic_curry(fol_rewrite_reverse(after,proof_diagonal_congruence(v->planar,v->definition)));
}

static Theorem reduction_valid(const PairedWalkup *v){
  Symbol valid=require_is_finite_map(v->s);
  Theorem proved=fol_rewrite_reverse(v->valid[2],proof_diagonal_congruence(valid,v->definition));
  return bool_implications_conjoin(proved,bool_implications_conjoin(reduced_clips(v),reduction_planar(v)));
}

static Theorem reduction_size(const PairedWalkup *v){
  DefinitionState *s=v->s;
  Symbol g=v->g,succ=require_successor(s),card=require_nat_cardinality(s);
  Theorem first=apply(fact(s,"map-walkup-n-dart-count",v->m[0],v->z,g),first_inputs(v,g));
  Theorem second=apply(fact(s,"map-walkup-e-dart-count",v->m[1],v->ez,g),second_inputs(v,g));
  Theorem twice=fol_object_congruence(second,unary(succ,context.Bvar0));
  Theorem view=proof_diagonal_congruence(v->darts,v->definition);
  view=proof_diagonal_congruence(card,view);
  view=proof_diagonal_congruence(succ,proof_diagonal_congruence(succ,view));
  return chain(chain(exact(g,view),twice),first);
}

static Theorem first_values(const PairedWalkup *v,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  Theorem law=fact(v->s,"map-walkup-n-values",pair(v->m[0],v->z),x,g);
  return apply(law,bool_implications_conjoin(first_inputs(v,g),live));
}

static Theorem second_values(const PairedWalkup *v,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  Theorem shape=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,v->firstClipped)),
    term(v->drop,context.Bvar0,ctx_lift(v->ez)));
  Theorem point=change_set(x,live,shape);
  Theorem law=fact(v->s,"map-walkup-e-values",pair(v->m[1],v->ez),x,g);
  return apply(law,bool_implications_conjoin(second_inputs(v,g),point));
}

static Theorem raw_test_value(Theorem value,Symbol arg,Theorem tested,bool holds){
  Theorem condition=fol_object_congruence(value,eq_value(context.Bvar0,ctx_lift(arg)));
  if(!holds)condition=fol_object_congruence(condition,neg(context.Bvar0));
  return rewrite(tested,condition);
}

static Theorem selected_formula(Theorem expression,Theorem condition,bool on){
  ThmBody eq=view(get_thm(expression)->y,equality_axioms.Eq),arm=view(eq.y,conditional.Ite);
  ThmBody options=view(arm.y,boolean.Pair);
  condition=fol_align_conclusion(condition,on?arm.x:neg(arm.x));
  Theorem selection=four_color_walkup_choose(arm.x,options.x,options.y,on,condition);
  return chain(expression,selection);
}

static Theorem outer_view(const PairedWalkup *v,unsigned which,Symbol x,Theorem proof){
  Symbol g=get_thm(proof)->x;
  Theorem graph=proof_diagonal_congruence(v->selector[which],v->definition);
  Theorem value=proof_congruence(v->at,graph,proof_refl(x));
  return chain(exact(g,value),proof);
}

static Theorem edge_first_fixed(const PairedWalkup *v,Symbol g){
  Symbol ez=v->ez,z=v->z;
  Theorem first=change_set(ez,logic_weaken(g,v->in[1]),v->firstClipped);
  Theorem eq=logic_and_left(first_values(v,ez,first));
  Theorem zNormal=change_set(z,logic_weaken(g,v->in[0]),logic_eq_symmetry(v->rawCarrier[0]));
  Theorem good=logic_and_left(plain_at(v,z,zNormal));
  good=fol_align_conclusion(good,eq_value(field(v,0,EDGE,ez),z));
  Theorem hit=chain(logic_eq_symmetry(as_raw_value(v,0,EDGE,ez,g)),good);
  Theorem value=selected_formula(eq,hit,true);
  Theorem chosen=as_raw_value(v,0,EDGE,z,g);
  return chain(value,logic_eq_symmetry(chosen));
}

static Theorem edge_avoids_z(const PairedWalkup *v,Symbol x,Theorem inOld,Theorem distinct){
  Symbol g=get_thm(inOld)->x,test=eq_value(field(v,0,EDGE,x),v->z),bad=both(g,test);
  Theorem typed=logic_weaken(bad,inOld),doubleEdge=logic_and_left(plain_at(v,x,typed));
  Theorem condition=logic_and_right(logic_assume(bad));
  Theorem value=fol_object_congruence(condition,at(v,ctx_lift(v->field[0][EDGE]),context.Bvar0));
  Theorem exposed=chain(logic_eq_symmetry(doubleEdge),value);
  exposed=fol_align_conclusion(exposed,eq_value(x,v->ez));
  return reject(test,contradict(exposed,logic_weaken(bad,distinct)));
}

static Theorem reduction_edge(const PairedWalkup *v,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x,z=v->z,ez=v->ez;
  Theorem parts=fol_rewrite(live,delete_member(v,v->live[0],ez,x));
  Theorem inFirst=logic_and_left(parts);
  Theorem old=logic_and_left(fol_rewrite(inFirst,delete_member(v,v->rawD[0],z,x)));
  old=change_set(x,old,logic_eq_symmetry(v->rawCarrier[0]));
  Theorem avoids=edge_avoids_z(v,x,old,logic_and_right(parts));
  Theorem u=as_raw_value(v,0,EDGE,x,g);
  Theorem unchanged=selected_formula(logic_and_left(first_values(v,x,inFirst)),raw_test_value(u,z,avoids,false),false);
  unchanged=chain(unchanged,logic_eq_symmetry(u));
  Theorem fixed=chain(logic_eq_symmetry(as_raw_value(v,1,EDGE,ez,g)),edge_first_fixed(v,g));
  Theorem after=selected_formula(logic_and_left(second_values(v,x,live)),fixed,true);
  Theorem raw=logic_eq_symmetry(as_raw_value(v,1,EDGE,x,g));
  return outer_view(v,EDGE,x,chain(chain(after,raw),unchanged));
}

static Theorem on_original_carrier(const PairedWalkup *v,Symbol x,Theorem inFirst){
  Theorem old=logic_and_left(fol_rewrite(inFirst,delete_member(v,v->rawD[0],v->z,x)));
  return change_set(x,old,logic_eq_symmetry(v->rawCarrier[0]));
}

static Theorem node_cancel(const PairedWalkup *v,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem same){
  Symbol g=get_thm(same)->x,n=v->field[0][NODE];
  Theorem typed=fact(v->s,"map-permutations",v->m[0],Y,g);
  Theorem nf=logic_and_right(logic_and_right(typed));
  Theorem node=fol_rewrite(logic_and_left(nf),opened(require_permutation_on(v->s),v->d[0],n));
  Theorem inj=fol_align_conclusion(logic_and_left(node),fun_injective(n));
  Theorem dom=fol_align_conclusion(logic_and_left(logic_and_right(node)),eq_value(fun_domain(n),v->d[0]));
  xIn=change_set(x,xIn,logic_eq_symmetry(dom));
  yIn=change_set(y,yIn,logic_eq_symmetry(dom));
  Theorem input=bool_implications_conjoin(inj,bool_implications_conjoin(bool_implications_conjoin(xIn,yIn),same));
  FolFold raw;
  fol_unfold_begin(&raw,v->at);
  Theorem equal=compose(input,fun_injective_values(n,x,y));
  equal=fol_align_conclusion(equal,eq_value(x,y));
  fol_fold_end(&raw);
  return equal;
}

static Theorem other_node_target(const PairedWalkup *v,Symbol x,Symbol y,Symbol target,
    Theorem xIn,Theorem yIn,Theorem known,Theorem distinct){
  Symbol g=get_thm(known)->x,test=eq_value(field(v,0,NODE,y),target),bad=both(g,test);
  Theorem yHit=logic_and_right(logic_assume(bad));
  Theorem same=chain(logic_weaken(bad,known),logic_eq_symmetry(yHit));
  Theorem equal=node_cancel(v,x,y,logic_weaken(bad,xIn),logic_weaken(bad,yIn),same);
  return reject(test,contradict(equal,logic_weaken(bad,distinct)));
}

static Theorem avoid_other(Symbol value,Symbol first,Symbol different,Theorem equal,Theorem opposite){
  Symbol g=get_thm(equal)->x,test=eq_value(value,different),bad=both(g,test);
  Theorem match=chain(logic_eq_symmetry(logic_and_right(logic_assume(bad))),logic_weaken(bad,equal));
  match=fol_align_conclusion(match,eq_value(different,first));
  return reject(test,contradict(match,logic_weaken(bad,opposite)));
}

static Theorem raw_node_face_at_z(const PairedWalkup *v,Symbol g){
  Symbol z=v->z,rawFace=at(v,v->raw[0][FACE],z);
  Theorem normal=change_set(z,logic_weaken(g,v->in[0]),logic_eq_symmetry(v->rawCarrier[0]));
  Theorem base=bool_implications_conjoin(logic_weaken(g,v->valid[0]),logic_weaken(g,v->plainOld));
  Theorem product=apply(fact(v->s,"map-node-face-edge",v->m[0],z,g),bool_implications_conjoin(base,normal));
  Theorem face=as_raw_value(v,0,FACE,z,g);
  Theorem move=fol_object_congruence(face,at(v,ctx_lift(v->field[0][NODE]),context.Bvar0));
  Theorem raw=chain(move,as_raw_value(v,0,NODE,rawFace,g));
  return chain(logic_eq_symmetry(raw),product);
}

static Theorem first_node_at(const PairedWalkup *v,Symbol x,Theorem live,Theorem nNotFixed,
    Theorem toEdge,bool edgeHit,Theorem toZ,bool zHit){
  Symbol g=get_thm(live)->x,z=v->z,ez=v->ez,nx=field(v,0,NODE,x);
  Theorem equation=logic_and_left(logic_and_right(first_values(v,x,live)));
  Theorem nZ=as_raw_value(v,0,NODE,z,g);
  equation=selected_formula(equation,raw_test_value(nZ,z,nNotFixed,false),false);

  Theorem edgeTest;
  if(edgeHit){
    Theorem zOn=change_set(z,logic_weaken(g,v->in[0]),logic_eq_symmetry(v->rawCarrier[0]));
    Theorem cancel=logic_and_left(plain_at(v,z,zOn));
    Theorem lift=fol_object_congruence(toEdge,at(v,ctx_lift(v->field[0][EDGE]),context.Bvar0));
    edgeTest=chain(lift,cancel);
  }else{
    Theorem inside=on_original_carrier(v,x,live);
    Theorem typed=value_member(v,v->m[0],NODE,x,inside);
    edgeTest=edge_avoids_z(v,nx,typed,toEdge);
  }
  Theorem nX=as_raw_value(v,0,NODE,x,g);
  Theorem first=fol_object_congruence(nX,at(v,ctx_lift(v->field[0][EDGE]),context.Bvar0));
  Theorem inside=at(v,v->raw[0][NODE],x),edgeValue=chain(first,as_raw_value(v,0,EDGE,inside,g));
  equation=selected_formula(equation,raw_test_value(edgeValue,z,edgeTest,edgeHit),edgeHit);
  if(edgeHit)return chain(equation,logic_eq_symmetry(nZ));
  equation=selected_formula(equation,raw_test_value(nX,z,toZ,zHit),zHit);
  return chain(equation,zHit?raw_node_face_at_z(v,g):logic_eq_symmetry(nX));
}

static Theorem second_node_at(const PairedWalkup *v,Symbol x,Theorem live,Theorem firstNode,
    Theorem firstTest,bool hits,Theorem replacement){
  Symbol g=get_thm(live)->x,ez=v->ez;
  Theorem firstGraph=as_raw_value(v,1,NODE,x,g);
  Theorem test=raw_test_value(firstGraph,ez,firstTest,hits);
  Theorem result=logic_and_left(logic_and_right(second_values(v,x,live)));
  result=selected_formula(result,test,hits);
  Symbol point=hits?ez:x;
  Theorem normal=logic_eq_symmetry(as_raw_value(v,1,NODE,point,g));
  result=chain(chain(result,normal),hits?replacement:firstNode);
  return outer_view(v,NODE,x,result);
}

static Theorem reduction_node_at_z(const PairedWalkup *v,Symbol x,Theorem live,Theorem inFirst,
    Theorem xNez,Theorem noFix,Theorem nxZ){
  Symbol g=get_thm(live)->x,z=v->z,ez=v->ez,nx=field(v,0,NODE,x);
  Theorem ezFirst=change_set(ez,logic_weaken(g,v->in[1]),v->firstClipped);
  Theorem zNorm=change_set(z,logic_weaken(g,v->in[0]),logic_eq_symmetry(v->rawCarrier[0]));
  Theorem ezNz=logic_and_right(plain_at(v,z,zNorm));
  Theorem nxNez=avoid_other(nx,z,ez,nxZ,ezNz);
  Theorem first=first_node_at(v,x,inFirst,logic_and_left(noFix),nxNez,false,nxZ,true);
  Theorem ezNoZ=other_node_target(v,x,ez,z,on_original_carrier(v,x,inFirst),
    on_original_carrier(v,ez,ezFirst),nxZ,xNez);
  Theorem replacement=first_node_at(v,ez,ezFirst,logic_and_left(noFix),
    logic_and_right(noFix),false,ezNoZ,false);
  return second_node_at(v,x,live,first,first,true,replacement);
}

static Theorem reduction_node_away_from_z(const PairedWalkup *v,Symbol x,Theorem live,Theorem inFirst,
    Theorem xNz,Theorem noFix,Theorem nxNz,bool hitsEdge,Theorem nxEdge){
  Symbol g=get_thm(live)->x,z=v->z,ez=v->ez,nz=field(v,0,NODE,z),nx=field(v,0,NODE,x);
  Theorem first=first_node_at(v,x,inFirst,logic_and_left(noFix),nxEdge,hitsEdge,nxNz,false);
  Theorem remaining=nxEdge;
  if(hitsEdge){
    Theorem zIn=change_set(z,logic_weaken(g,v->in[0]),logic_eq_symmetry(v->rawCarrier[0]));
    remaining=other_node_target(v,x,z,ez,on_original_carrier(v,x,inFirst),zIn,nxEdge,xNz);
  }
  Symbol value=hitsEdge?nz:nx;
  Theorem move=fol_object_congruence(logic_eq_symmetry(first),neg(eq_value(context.Bvar0,ctx_lift(ez))));
  remaining=rewrite(fol_align_conclusion(remaining,neg(eq_value(value,ez))),move);
  return second_node_at(v,x,live,first,remaining,false,0);
}

static Theorem reduction_node(const PairedWalkup *v,Symbol x,Theorem live,Theorem noFix){
  Symbol g=get_thm(live)->x,z=v->z,ez=v->ez,nx=field(v,0,NODE,x),nz=field(v,0,NODE,z),nez=field(v,0,NODE,ez);
  Symbol testZ=eq_value(nx,z),testE=eq_value(nx,ez),ifE=ite(testE,nz,nx),claim=ite(testZ,nez,ifE);
  Theorem parts=fol_rewrite(live,delete_member(v,v->live[0],ez,x));
  Theorem inFirst=logic_and_left(parts),notEz=logic_and_right(parts);
  Theorem notZ=logic_and_right(fol_rewrite(inFirst,delete_member(v,v->rawD[0],z,x)));
  Symbol yes=both(g,testZ),no=both(g,neg(testZ));
  Theorem hitsZ=logic_and_right(logic_assume(yes));
  Theorem ifZ=reduction_node_at_z(v,x,logic_weaken(yes,live),logic_weaken(yes,inFirst),
    logic_weaken(yes,notEz),logic_weaken(yes,noFix),hitsZ);
  Theorem choice=four_color_walkup_choose(testZ,nez,ifE,true,hitsZ);
  ifZ=chain(ifZ,logic_eq_symmetry(choice));

  Theorem rest[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=both(no,i?neg(testE):testE);
    Theorem neither=logic_weaken(h,logic_and_right(logic_assume(no))),hitsE=logic_and_right(logic_assume(h));
    Theorem value=reduction_node_away_from_z(v,x,logic_weaken(h,live),logic_weaken(h,inFirst),
      logic_weaken(h,notZ),logic_weaken(h,noFix),neither,i==0,hitsE);
    Theorem details=four_color_walkup_choose(testE,nz,nx,i==0,hitsE);
    Theorem selected=chain(four_color_walkup_choose(testZ,nez,ifE,false,neither),details);
    rest[i]=chain(value,logic_eq_symmetry(selected));
  }
  Symbol aim=eq_value(at(v,unary(v->selector[NODE],v->out),x),claim);
  Theorem b=logic_or_cases(truth(no,proof_symm(bool_or_complement(testE))),
    fol_align_conclusion(rest[0],aim),fol_align_conclusion(rest[1],aim));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(testZ))),fol_align_conclusion(ifZ,aim),b);
}

static Theorem preserved_edge(const PairedWalkup *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=fact(v->s,"map-paired-walkup-edge",pair(v->m[0],v->z),x,g);
  return apply(rule,bool_implications_conjoin(logic_weaken(g,v->base),member));
}

static Theorem reduction_plain(const PairedWalkup *v){
  DefinitionState *s=v->s;
  Symbol goal=unary(v->plain,v->out),d=unary(v->darts,v->out),operator=unary(v->selector[EDGE],v->out);
  Theorem def=opened(v->plain,v->out,v->out);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),g=both(v->g,set_in(x,d));
  Theorem member=logic_and_right(logic_assume(g));
  Symbol oldEdge=field(v,0,EDGE,x),nextEdge=at(v,operator,x);
  Theorem validity=apply(fact(s,"map-paired-walkup-valid",v->m[0],v->z,g),logic_weaken(g,v->base));
  Theorem clip=logic_and_left(logic_and_left(logic_and_right(validity)));
  Theorem live=change_set(x,member,clip);
  Theorem preserves=preserved_edge(v,x,live);
  Theorem image=value_member(v,v->out,EDGE,x,member);
  Theorem sameImage=change_point(preserves,d,image);
  Theorem imageLive=change_set(oldEdge,sameImage,clip);
  Theorem preservesAgain=preserved_edge(v,oldEdge,imageLive);
  Theorem doubleEdge=fol_object_congruence(preserves,at(v,ctx_lift(operator),context.Bvar0));
  Theorem before=logic_and_left(fol_rewrite(live,delete_member(v,v->live[0],v->ez,x)));
  before=logic_and_left(fol_rewrite(before,delete_member(v,v->rawD[0],v->z,x)));
  before=change_set(x,before,logic_eq_symmetry(v->rawCarrier[0]));
  Theorem plain=plain_at(v,x,before);
  Theorem roundTrip=chain(chain(doubleEdge,preservesAgain),logic_and_left(plain));
  Theorem different=raw_test_value(logic_eq_symmetry(preserves),x,logic_and_right(plain),false);
  Theorem row=bool_implications_conjoin(roundTrip,different);
  row=fol_align_conclusion(row,both(eq_value(at(v,operator,nextEdge),x),neg(eq_value(nextEdge,x))));
  Theorem property=fol_all_intro(all,logic_curry(row));
  return fol_align_conclusion(fol_rewrite_reverse(property,def),goal);
}

typedef struct {
  const PairedWalkup *v;
  Symbol g,m[2],d[2],n[2],space[2],o[2],root;
  Theorem nonfixed,absent[2],subset[2],closed[2],contains[2],carrier;
} RetainedOrbit;

static Theorem typed_from_subset(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),member);
}

static Theorem step_from_closure(const RetainedOrbit *r,unsigned i,Symbol a,Symbol x,Theorem closed,Theorem member){
  const PairedWalkup *v=r->v;
  Theorem body=fol_rewrite(logic_weaken(get_thm(member)->x,closed),opened(v->closedUnder,a,r->n[i]));
  return apply(fol_all_eliminate(body,x),member);
}

static Theorem outside_deleted(Symbol test,Symbol a,Symbol x,Symbol set,Theorem member,Theorem absent){
  Symbol g=get_thm(member)->x,local=both(g,test);
  Theorem selected=logic_and_right(logic_assume(local));
  selected=fol_align_conclusion(selected,eq_value(x,a));
  Theorem contradiction=change_point(selected,set,logic_weaken(local,member));
  return reject(test,contradict(contradiction,logic_weaken(local,absent)));
}

static Theorem orbit_dart_retained(const RetainedOrbit *r,Symbol x,Theorem member){
  const PairedWalkup *v=r->v;
  Theorem old=typed_from_subset(r->o[0],r->d[0],x,r->subset[0],member);
  Theorem raw=change_set(x,old,v->rawCarrier[0]);
  Theorem noZ=outside_deleted(eq_value(x,v->z),v->z,x,r->o[0],member,r->absent[0]);
  Theorem noEz=outside_deleted(eq_value(x,v->ez),v->ez,x,r->o[0],member,r->absent[1]);
  Theorem first=fol_rewrite_reverse(bool_implications_conjoin(raw,noZ),delete_member(v,v->rawD[0],v->z,x));
  return fol_rewrite_reverse(bool_implications_conjoin(first,noEz),delete_member(v,v->live[0],v->ez,x));
}

static Theorem orbit_unchanged_step(const RetainedOrbit *r,Symbol x,Theorem member){
  const PairedWalkup *v=r->v;
  Symbol g=get_thm(member)->x,nx=at(v,r->n[0],x);
  Theorem goesTo=step_from_closure(r,0,r->o[0],x,r->closed[0],member);
  Theorem noZ=outside_deleted(eq_value(nx,v->z),v->z,nx,r->o[0],goesTo,r->absent[0]);
  Theorem noEz=outside_deleted(eq_value(nx,v->ez),v->ez,nx,r->o[0],goesTo,r->absent[1]);
  Theorem local=bool_implications_conjoin(logic_weaken(g,v->base),logic_weaken(g,r->nonfixed));
  Theorem node=apply(fact(v->s,"map-paired-walkup-node",pair(v->m[0],v->z),x,g),
    bool_implications_conjoin(local,orbit_dart_retained(r,x,member)));
  node=selected_formula(node,noZ,false);
  return selected_formula(node,noEz,false);
}

static Theorem orbit_cross_closed(const RetainedOrbit *r,unsigned i,Theorem newInOld){
  const PairedWalkup *v=r->v;
  Symbol a=r->o[i];
  Theorem raw=opened(v->closedUnder,a,r->n[1-i]);
  Symbol all=get_thm(raw)->f,x=fol_witness(all,false),g=both(r->g,set_in(x,a));
  Theorem member=logic_and_right(logic_assume(g)),old=member;
  if(i)old=typed_from_subset(a,r->o[0],x,newInOld,member);
  Theorem same=orbit_unchanged_step(r,x,old);
  if(i==0)same=logic_eq_symmetry(same);
  Theorem actual=step_from_closure(r,i,a,x,r->closed[i],member);
  Theorem moved=change_point(same,a,actual);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(moved)),raw);
}

static RetainedOrbit retained_orbit_data(const PairedWalkup *v,Theorem fixed,Theorem live,Theorem absent){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,x=Y,orb=require_finite_orbit(s),d=unary(v->darts,v->out);
  RetainedOrbit r={.v=v,.g=g,.m={v->m[0],v->out},.d={v->d[0],d},.root=x,
    .n={v->field[0][NODE],unary(v->selector[NODE],v->out)},.nonfixed=fixed,
    .absent={logic_and_left(absent),logic_and_right(absent)}};
  Theorem checked=apply(fact(s,"map-paired-walkup-valid",v->m[0],v->z,g),logic_weaken(g,v->base));
  r.carrier=logic_and_left(logic_and_left(logic_and_right(checked)));
  Theorem first=logic_and_left(fol_rewrite(live,delete_member(v,v->live[0],v->ez,x)));
  Theorem in[]={on_original_carrier(v,x,first),change_set(x,live,logic_eq_symmetry(r.carrier))};
  for(unsigned i=0;i<2;++i){
    r.space[i]=pair(r.d[i],r.n[i]);
    r.o[i]=term(orb,r.space[i],x);
    r.subset[i]=fact(s,"orbit-subset",r.space[i],x,g);
    r.contains[i]=apply(fact(s,"orbit-self",r.space[i],x,g),in[i]);
    Theorem all=fact(s,"map-closed-carrier",r.m[i],Y,g);
    Theorem carrier=fol_rewrite(all,opened(v->closed,r.m[i],r.d[i]));
    Theorem old=logic_and_left(logic_and_right(carrier));
    r.closed[i]=apply(fact(s,"orbit-closed",r.space[i],x,g),old);
  }
  Symbol op=require_map_node_orbit(s),oldNamed=term(op,r.m[0],x);
  for(unsigned i=0;i<2;++i){
    Symbol z=i?v->ez:v->z;
    Theorem open=opened(op,r.m[0],x);
    open=kernel_chain(open,fol_equal(get_thm(open)->f,r.o[0]));
    Theorem shape=proof_congruence(sets.In,proof_refl(z),open);
    Theorem old=fol_align_conclusion(r.absent[i],neg(set_in(z,oldNamed)));
    r.absent[i]=fol_rewrite(old,proof_diagonal_congruence(boolean.Not,shape));
  }
  return r;
}

static Theorem retained_node_orbit(const PairedWalkup *v,Theorem fixed,Theorem live,Theorem absent){
  DefinitionState *s=v->s;
  RetainedOrbit r=retained_orbit_data(v,fixed,live,absent);
  Symbol g=r.g,old=r.o[0],next=r.o[1],x=r.root;
  Symbol witness=set_subset_witness(old,r.d[1]),local=both(g,set_in(witness,old));
  Theorem typed=orbit_dart_retained(&r,witness,logic_and_right(logic_assume(local)));
  Theorem first=change_set(witness,typed,logic_eq_symmetry(r.carrier));
  Theorem intoNew=set_subset_intro(old,r.d[1],logic_curry(first));
  Theorem bounds=bool_implications_conjoin(intoNew,bool_implications_conjoin(r.contains[0],orbit_cross_closed(&r,0,0)));
  Theorem newSubOld=apply(fact(s,"orbit-least",r.space[1],pair(x,old),g),bounds);

  Theorem intoOld=apply(truth(g,set_subset_transitive(next,old,r.d[0])),bool_implications_conjoin(newSubOld,r.subset[0]));
  Theorem closed=orbit_cross_closed(&r,1,newSubOld);
  Theorem other=bool_implications_conjoin(intoOld,bool_implications_conjoin(r.contains[1],closed));
  Theorem oldSubNew=apply(fact(s,"orbit-least",r.space[0],pair(x,next),g),other);
  Theorem result=fol_rewrite(bool_implications_conjoin(newSubOld,oldSubNew),set_extensionality(next,old));
  Symbol op=require_map_node_orbit(s);
  Theorem a=opened(op,r.m[1],x),b=opened(op,r.m[0],x);
  a=kernel_chain(a,fol_equal(get_thm(a)->f,next));
  b=kernel_chain(b,fol_equal(get_thm(b)->f,old));
  return fol_rewrite_reverse(result,proof_congruence(equality_axioms.Eq,a,b));
}

Theorem four_color_paired_walkup(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool valid=!strcmp(name,"map-paired-walkup-valid"),size=!strcmp(name,"map-paired-walkup-size");
  bool plain=!strcmp(name,"map-paired-walkup-plain"),edge=!strcmp(name,"map-paired-walkup-edge");
  bool node=!strcmp(name,"map-paired-walkup-node");
  bool orbit=!strcmp(name,"map-paired-walkup-node-orbit");
  theory_require(valid||size||plain||edge||node||orbit,"unknown paired deletion proof");
  const char *common[]={"map-walkup-n-valid","map-walkup-e-valid","map-closed-carrier","delete-dart-carrier-member"};
  for(unsigned i=0;i<sizeof(common)/sizeof(*common);++i)(void)four_color_finitary_fact(s,common[i],X,Y);
  if(valid){
    (void)four_color_finitary_fact(s,"map-walkup-n-planar",X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-e-planar",X,Y);
  }else if(size){
    (void)four_color_finitary_fact(s,"map-walkup-n-dart-count",X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-e-dart-count",X,Y);
  }else if(plain){
    (void)four_color_finitary_fact(s,"map-paired-walkup-valid",X,Y);
    (void)four_color_finitary_fact(s,"map-paired-walkup-edge",X,Y);
  }else if(orbit){
    const char *deps[]={"map-paired-walkup-valid","map-paired-walkup-node","orbit-subset","orbit-self","orbit-closed","orbit-least"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }else{
    (void)four_color_finitary_fact(s,"map-walkup-n-values",X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-e-values",X,Y);
    if(node){
      (void)four_color_finitary_fact(s,"map-permutations",X,Y);
      (void)four_color_finitary_fact(s,"map-node-face-edge",X,Y);
      (void)fun_injective_values(X,X,Y);
    }
  }
  FolOperator ops[]={{require_map_darts(s),0,1},{require_to_finite_map(s),0,1},{require_is_finite_map(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_closed(s),0,2},
    {require_closed_under(s),0,2},{require_map_plain(s),0,1},{require_graph_apply(s),0,2},
    {require_map_planar(s),0,1},{require_map_walkup_edge(s),0,2},{require_map_walkup_node(s),0,2},
    {require_map_paired_walkup(s),0,2},{require_delete_dart_carrier(s),0,2},
    {require_nat_cardinality(s),0,1},{require_successor(s),0,1},{require_permutation_on(s),0,2},
    {require_finite_orbit(s),0,2},{require_map_node_orbit(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),out;
  bool point=edge||node||orbit;
  Theorem base=point?logic_and_left(input):input;
  if(node||orbit)base=logic_and_left(base);
  PairedWalkup v=paired_walkup(s,point?p0(X):X,point?p1(X):Y,base);
  if(valid)out=reduction_valid(&v);
  else if(size)out=reduction_size(&v);
  else if(plain)out=reduction_plain(&v);
  else if(edge)out=reduction_edge(&v,Y,logic_and_right(input));
  else{
    Theorem fixed=logic_weaken(law.x,logic_and_right(logic_and_left(input))),data=logic_and_right(input);
    if(node)out=reduction_node(&v,Y,data,fixed);
    else out=retained_node_orbit(&v,fixed,logic_and_left(data),logic_and_right(data));
  }
  out=fol_align_conclusion(out,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,out);
}
