#include "walkup-proof.h"
#include "color-bits.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/walkup.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/graphs.h"
#include <string.h>

enum { EDGE, NODE, FACE };

typedef struct {
  DefinitionState *s;
  Symbol m,d,p[3],at,clamp,validOp,coloring;
  Theorem valid,closed[3],injective[3],domain[3],range[3];
} ColorMap;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem truth(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(t));}
static Theorem exact(Symbol g,Theorem t){return truth(g,eq_introduce(t));}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem rewrite(Theorem t,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(t,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem reject(Symbol test,Theorem failure){
  return fol_rewrite(logic_curry(failure),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contradict(Theorem yes,Theorem no,Symbol goal){
  return logic_contradiction(yes,fol_align_conclusion(no,neg(get_thm(yes)->y)),goal);
}

static Theorem fact(const ColorMap *m,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(m->s,name,a,b));
}

static Symbol at(const ColorMap *m,Symbol p,Symbol x){return term(m->at,p,x);}
static Symbol step(const ColorMap *m,unsigned op,Symbol x){return at(m,m->p[op],x);}
static Symbol inverse_step(const ColorMap *m,unsigned op,Symbol x){
  return at(m,unary(require_inverse(m->s),m->p[op]),x);
}
static Symbol color(const ColorMap *m,Symbol k,Symbol x){return unary(m->clamp,at(m,k,x));}
static Symbol face_back(const ColorMap *m,Symbol x){return step(m,EDGE,step(m,NODE,x));}

static Theorem color_move(const ColorMap *m,Symbol k,Theorem eq){
  return fol_object_congruence(eq,color(m,ctx_lift(k),context.Bvar0));
}

static Theorem move_set(Symbol x,Theorem in,Theorem eq){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,eq),set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem move_point(Symbol set,Theorem in,Theorem eq){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,eq),set_in(context.Bvar0,ctx_lift(set))));
}

static ColorMap color_map(DefinitionState *s,Symbol map,Theorem valid){
  Symbol darts=unary(require_map_darts(s),map),g=get_thm(valid)->x;
  ColorMap m={.s=s,.m=map,.d=darts,.at=require_graph_apply(s),.clamp=require_to_four_color(s),
    .validOp=require_is_finite_map(s),.coloring=require_map_coloring(s),.valid=valid,
    .p={unary(require_map_edge(s),map),unary(require_map_node(s),map),unary(require_map_face(s),map)}};
  Symbol closed=require_map_closed(s),under=require_closed_under(s),perm=require_permutation_on(s);
  Theorem all=fol_rewrite(fact(&m,"map-closed-carrier",map,Y,g),opened(closed,map,darts));
  Theorem c[]={logic_and_left(all),logic_and_left(logic_and_right(all)),logic_and_right(logic_and_right(all))};
  Theorem fields=logic_and_right(fact(&m,"map-permutations",map,Y,g));
  Theorem p[]={logic_and_left(fields),logic_and_left(logic_and_right(fields)),logic_and_right(logic_and_right(fields))};
  for(unsigned i=0;i<3;++i){
    m.closed[i]=fol_rewrite(c[i],opened(under,darts,m.p[i]));
    Theorem components=fol_rewrite(p[i],opened(perm,darts,m.p[i]));
    m.injective[i]=logic_and_left(components);
    m.domain[i]=logic_and_left(logic_and_right(components));
    m.range[i]=logic_and_right(logic_and_right(components));
  }
  return m;
}

static Theorem closed_step(const ColorMap *m,unsigned op,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem result=apply(fol_all_eliminate(logic_weaken(g,m->closed[op]),x),member);
  return fol_align_conclusion(result,set_in(step(m,op,x),m->d));
}

static Theorem inverse_readback(const ColorMap *m,unsigned op,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,p=m->p[op],y=inverse_step(m,op,x);
  Theorem range=move_set(x,member,logic_eq_symmetry(m->range[op]));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,m->injective[op]),range);
  FolFold raw[2];
  fol_unfold_begin(&raw[0],m->at);
  fol_unfold_begin(&raw[1],require_inverse(m->s));
  Theorem read=compose(guard,fun_inverse_readback(p,x));
  read=fol_align_conclusion(read,both(set_in(y,fun_domain(p)),eq_value(step(m,op,y),x)));
  fol_fold_end(&raw[1]);
  fol_fold_end(&raw[0]);
  return bool_implications_conjoin(move_set(y,logic_and_left(read),m->domain[op]),logic_and_right(read));
}

static Theorem face_roundtrip(const ColorMap *m,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,e=m->p[EDGE],f=step(m,FACE,x),inv=inverse_step(m,EDGE,x);
  Theorem valid=bool_implications_conjoin(logic_weaken(g,m->valid),member);
  Theorem law=apply(fact(m,"map-node-face-inverse-edge",m->m,x,g),valid);
  Theorem lifted=fol_object_congruence(law,at(m,ctx_lift(e),context.Bvar0));
  lifted=fol_align_conclusion(lifted,eq_value(face_back(m,f),at(m,e,inv)));
  return chain(lifted,logic_and_right(inverse_readback(m,EDGE,x,member)));
}

static Theorem color_node_forward(const ColorMap *m,Symbol k,Theorem source,Symbol all){
  Symbol x=fol_witness(all,false),member=set_in(x,m->d),g=both(get_thm(source)->x,member);
  Theorem xIn=logic_and_right(logic_assume(g)),old=logic_weaken(g,source);
  Symbol y=inverse_step(m,FACE,x),fy=step(m,FACE,y);
  Theorem reads=inverse_readback(m,FACE,x,xIn),yIn=logic_and_left(reads),yToX=logic_and_right(reads);
  Theorem data=apply(fol_all_eliminate(old,y),yIn);
  Theorem atX=apply(fol_all_eliminate(old,x),xIn);
  Theorem rebased=fol_object_congruence(logic_eq_symmetry(yToX),
    at(m,ctx_lift(m->p[EDGE]),at(m,ctx_lift(m->p[NODE]),context.Bvar0)));
  Theorem reaches=chain(rebased,face_roundtrip(m,y,yIn));
  Theorem oldColors=fol_align_conclusion(logic_and_left(data),eq_value(color(m,k,fy),color(m,k,y)));
  Theorem finishes=chain(color_move(m,k,reaches),logic_eq_symmetry(oldColors));
  finishes=chain(finishes,color_move(m,k,yToX));
  return fol_all_intro(all,logic_curry(bool_implications_conjoin(finishes,logic_and_right(atX))));
}

static Theorem color_node_backward(const ColorMap *m,Symbol k,Theorem source,Symbol all){
  Symbol x=fol_witness(all,false),member=set_in(x,m->d),g=both(get_thm(source)->x,member),fx=step(m,FACE,x);
  Theorem xIn=logic_and_right(logic_assume(g)),node=logic_weaken(g,source);
  Theorem yIn=closed_step(m,FACE,x,xIn);
  Theorem atFx=apply(fol_all_eliminate(node,fx),yIn),atX=apply(fol_all_eliminate(node,x),xIn);
  Theorem condition=fol_align_conclusion(logic_and_left(atFx),eq_value(color(m,k,face_back(m,fx)),color(m,k,fx)));
  Theorem step=color_move(m,k,face_roundtrip(m,x,xIn));
  Theorem same=chain(logic_eq_symmetry(condition),step);
  return fol_all_intro(all,logic_curry(bool_implications_conjoin(same,logic_and_right(atX))));
}

static Theorem color_node_equivalence(const ColorMap *m,Symbol k,ThmBody forms){
  Symbol g=get_thm(m->valid)->x;
  Theorem faceDef=opened(m->coloring,m->m,k);
  Theorem from=logic_and_right(logic_assume(both(g,forms.x)));
  Theorem forward=color_node_forward(m,k,fol_rewrite(from,faceDef),forms.y);
  Theorem back=logic_and_right(logic_assume(both(g,forms.y)));
  Theorem backward=color_node_backward(m,k,back,get_thm(faceDef)->f);
  backward=fol_rewrite_reverse(backward,faceDef);
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}

static Theorem as_node_coloring(const ColorMap *m,Symbol k,Theorem colored){
  Symbol g=get_thm(colored)->x;
  Theorem equivalence=apply(fact(m,"map-coloring-node",m->m,k,g),logic_weaken(g,m->valid));
  return rewrite(colored,equivalence);
}

static Theorem exclude_fixed(const ColorMap *m,Symbol k,Symbol x,Theorem nodeColors,Theorem member){
  Symbol g=get_thm(member)->x,test=eq_value(step(m,NODE,x),x),local=both(g,test);
  Theorem row=apply(fol_all_eliminate(nodeColors,x),member),fixed=logic_and_right(logic_assume(local));
  Symbol paint=color(m,ctx_lift(k),at(m,ctx_lift(m->p[EDGE]),context.Bvar0));
  Theorem change=fol_object_congruence(fixed,paint);
  Theorem conflict=chain(logic_eq_symmetry(change),logic_weaken(local,logic_and_left(row)));
  Theorem deny=fol_align_conclusion(logic_weaken(local,logic_and_right(row)),neg(get_thm(conflict)->y));
  return reject(test,logic_contradiction(conflict,deny,boolean.False));
}

Theorem four_color_node_coloring(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool equiv=!strcmp(name,"map-coloring-node");
  theory_require(equiv||!strcmp(name,"map-coloring-node-nonfixed"),"unknown node coloring law");
  const char *deps[]={"map-closed-carrier","map-permutations","map-node-face-inverse-edge"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  if(!equiv)(void)four_color_finitary_fact(s,"map-coloring-node",X,Y);
  (void)fun_inverse_readback(X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_four_color(s),0,1},
    {require_map_coloring(s),0,2},{require_is_finite_map(s),0,1},{require_permutation_on(s),0,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_inverse(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),out;
  if(equiv){
    ColorMap m=color_map(s,X,input);
    out=color_node_equivalence(&m,Y,view(law.y,equality_axioms.Eq));
  }else{
    Symbol m0=unary(boolean.P0,X),k=unary(boolean.P1,X);
    Theorem source=logic_and_left(input);
    ColorMap m=color_map(s,m0,logic_and_left(source));
    Theorem node=as_node_coloring(&m,k,logic_and_right(source));
    out=exclude_fixed(&m,k,Y,node,logic_and_right(input));
  }
  out=fol_align_conclusion(out,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,out);
}

typedef struct {
  ColorMap m,h;
  Symbol g,z,e,n,added,f,live,partial,raw;
  Theorem base,plain,oldCarrier,newCarrier,zIn,eIn,nonfixed;
} PairedColorMap;

static Theorem node_coloring_rule(const ColorMap *m,Symbol k,Symbol g){
  return apply(fact(m,"map-coloring-node",m->m,k,g),logic_weaken(g,m->valid));
}

static PairedColorMap paired_color_map(DefinitionState *s,Symbol map,Symbol z,Theorem base){
  Symbol g=get_thm(base)->x,op=require_map_paired_walkup(s),drop=require_delete_dart_carrier(s);
  Theorem source=logic_and_left(base),valid=logic_and_left(source);
  PairedColorMap v={.m=color_map(s,map,valid),.g=g,.z=z,.base=base,.raw=unary(boolean.P0,map)};
  ColorMap *m=&v.m;
  v.e=step(m,EDGE,z);v.n=step(m,NODE,z);v.added=step(m,NODE,v.e);v.f=step(m,FACE,z);
  v.partial=term(drop,v.raw,z);v.live=term(drop,v.partial,v.e);
  Theorem norm=compose(valid,four_color_normalization_identity(require_to_finite_map(s),map));
  v.oldCarrier=four_color_raw_map_field(s,require_map_darts(s),map,v.raw,norm);
  Theorem shortened=apply(fact(m,"map-paired-walkup-valid",map,z,g),base);
  v.h=color_map(s,term(op,map,z),logic_and_left(shortened));
  v.newCarrier=logic_and_left(logic_and_left(logic_and_right(shortened)));
  v.zIn=move_set(z,logic_and_right(base),logic_eq_symmetry(v.oldCarrier));
  v.eIn=closed_step(m,EDGE,z,v.zIn);
  Theorem plain=logic_and_right(source);
  v.plain=fol_rewrite(plain,opened(require_map_plain(s),map,map));
  return v;
}

static Theorem old_edge_twice(const PairedColorMap *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,v->plain),x),member);
  return fol_align_conclusion(logic_and_left(row),eq_value(step(&v->m,EDGE,step(&v->m,EDGE,x)),x));
}

static Theorem old_edge_distinct(const PairedColorMap *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,v->plain),x),member);
  return fol_align_conclusion(logic_and_right(row),neg(eq_value(step(&v->m,EDGE,x),x)));
}

static Theorem erase_member(const PairedColorMap *v,Symbol area,Symbol excluded,Symbol x){
  Theorem t=four_color_finitary_fact(v->m.s,"delete-dart-carrier-member",pair(area,pair(boolean.False,excluded)),x);
  ThmBody eq=view(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,eq.x,eq.y));
}

static Theorem live_details(const PairedColorMap *v,Symbol x,Theorem raw){
  Theorem second=fol_rewrite(raw,erase_member(v,v->partial,v->e,x));
  Theorem first=fol_rewrite(logic_and_left(second),erase_member(v,v->raw,v->z,x));
  Theorem carrier=move_set(x,logic_and_left(first),logic_eq_symmetry(v->oldCarrier));
  return bool_implications_conjoin(carrier,bool_implications_conjoin(logic_and_right(first),logic_and_right(second)));
}

static Theorem old_member(const PairedColorMap *v,Symbol x,Theorem inside){
  return logic_and_left(live_details(v,x,move_set(x,inside,v->newCarrier)));
}

static Theorem new_member(const PairedColorMap *v,Symbol x,Theorem in,Theorem noZ,Theorem noE){
  Theorem raw=move_set(x,in,v->oldCarrier);
  Theorem first=fol_rewrite_reverse(bool_implications_conjoin(raw,noZ),erase_member(v,v->raw,v->z,x));
  Theorem next=fol_rewrite_reverse(bool_implications_conjoin(first,noE),erase_member(v,v->partial,v->e,x));
  return move_set(x,next,logic_eq_symmetry(v->newCarrier));
}

static Theorem surviving_edge(const PairedColorMap *v,Symbol x,Theorem inside){
  const ColorMap *m=&v->m;
  Symbol g=get_thm(inside)->x;
  Theorem raw=move_set(x,inside,v->newCarrier);
  Theorem law=fact(m,"map-paired-walkup-edge",pair(m->m,v->z),x,g);
  return apply(law,bool_implications_conjoin(logic_weaken(g,v->base),raw));
}

static Theorem reduced_node(const PairedColorMap *v,Symbol x,Theorem inside){
  const ColorMap *m=&v->m;
  Symbol g=get_thm(inside)->x;
  Theorem raw=move_set(x,inside,v->newCarrier);
  Theorem law=fact(m,"map-paired-walkup-node",pair(m->m,v->z),x,g);
  Theorem conditions=bool_implications_conjoin(logic_weaken(g,v->base),logic_weaken(g,v->nonfixed));
  return apply(law,bool_implications_conjoin(conditions,raw));
}

static Theorem choose_node(const PairedColorMap *v,Symbol x,Theorem base,Theorem first,Theorem second,
    bool matchZ,bool matchE){
  Symbol nx=step(&v->m,NODE,x),testZ=eq_value(nx,v->z),testE=eq_value(nx,v->e),rest=ite(testE,v->n,nx);
  Symbol g=get_thm(first)->x;
  Theorem a=four_color_walkup_choose(testZ,v->added,rest,matchZ,first);
  Theorem out=chain(logic_weaken(g,base),a);
  if(matchZ)return out;
  return chain(out,four_color_walkup_choose(testE,v->n,nx,matchE,second));
}

static Theorem choose_cases(Symbol g,Symbol test,Theorem yes,Theorem no){
  Theorem cases=truth(g,proof_symm(bool_or_complement(test)));
  return logic_or_cases(cases,yes,no);
}

static Theorem node_row(const ColorMap *m,Symbol k,Symbol x,Theorem all,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,all),x),member);
  Symbol here=color(m,k,x),edge=color(m,k,step(m,EDGE,x));
  return fol_align_conclusion(row,both(eq_value(color(m,k,face_back(m,x)),here),neg(eq_value(edge,here))));
}

static Theorem edge_color_move(const ColorMap *m,Symbol k,Theorem nodeEq){
  Symbol u=at(m,ctx_lift(m->p[EDGE]),context.Bvar0);
  return fol_object_congruence(nodeEq,color(m,ctx_lift(k),u));
}

static Theorem change_inequality(Theorem old,Theorem left,Theorem right){
  Theorem eq=logic_eq_congruence(equality_axioms.Eq,left,right);
  return rewrite(old,fol_object_congruence(eq,neg(context.Bvar0)));
}

static Theorem restricted_node_row(const PairedColorMap *v,Symbol k,Theorem old,Symbol x,Theorem xIn){
  const ColorMap *m=&v->m,*h=&v->h;
  Symbol g=get_thm(xIn)->x,nx=step(m,NODE,x),nh=step(h,NODE,x),testZ=eq_value(nx,v->z),testE=eq_value(nx,v->e);
  Theorem src=node_row(m,k,x,old,old_member(v,x,xIn));
  Theorem nhIn=closed_step(h,NODE,x,xIn);
  Theorem sameE=surviving_edge(v,nh,nhIn);
  Theorem equation=reduced_node(v,x,xIn);
  Symbol atZ=both(g,testZ),other=both(g,neg(testZ));
  Theorem hitZ=logic_and_right(logic_assume(atZ));
  Theorem toAdded=choose_node(v,x,equation,hitZ,0,true,false);
  Theorem fromEz=logic_and_left(node_row(m,k,v->e,old,logic_weaken(atZ,v->eIn)));
  Theorem toEz=logic_eq_symmetry(edge_color_move(m,k,hitZ));
  Theorem replace=chain(color_move(m,k,logic_weaken(atZ,sameE)),edge_color_move(m,k,toAdded));
  replace=chain(chain(chain(replace,fromEz),toEz),logic_weaken(atZ,logic_and_left(src)));

  Symbol atE=both(other,testE),kept=both(other,neg(testE));
  Theorem hitE=logic_and_right(logic_assume(atE));
  Theorem skipZ=logic_and_right(logic_assume(other));
  Theorem toN=choose_node(v,x,equation,logic_weaken(atE,skipZ),hitE,false,true);
  Theorem fromZ=logic_and_left(node_row(m,k,v->z,old,logic_weaken(atE,v->zIn)));
  Theorem toZ=chain(edge_color_move(m,k,hitE),color_move(m,k,old_edge_twice(v,v->z,logic_weaken(atE,v->zIn))));
  Theorem second=chain(color_move(m,k,logic_weaken(atE,sameE)),edge_color_move(m,k,toN));
  second=chain(chain(chain(second,fromZ),logic_eq_symmetry(toZ)),logic_weaken(atE,logic_and_left(src)));

  Theorem stay=choose_node(v,x,equation,logic_weaken(kept,skipZ),logic_and_right(logic_assume(kept)),false,false);
  Theorem third=chain(color_move(m,k,logic_weaken(kept,sameE)),edge_color_move(m,k,stay));
  third=chain(third,logic_weaken(kept,logic_and_left(src)));
  Theorem same=choose_cases(g,testZ,replace,choose_cases(other,testE,second,third));
  Theorem edge=color_move(m,k,logic_eq_symmetry(surviving_edge(v,x,xIn)));
  Theorem keep=change_inequality(logic_and_right(src),edge,truth(g,eq_reflexive(color(m,k,x))));
  return bool_implications_conjoin(same,keep);
}

static Theorem paired_coloring_restrict(PairedColorMap *v,Symbol k,Theorem source){
  const ColorMap *m=&v->m,*h=&v->h;
  Theorem old=as_node_coloring(m,k,source);
  v->nonfixed=bool_implications_conjoin(exclude_fixed(m,k,v->z,old,v->zIn),exclude_fixed(m,k,v->e,old,v->eIn));
  Theorem rule=node_coloring_rule(h,k,v->g);
  Symbol all=view(get_thm(rule)->y,equality_axioms.Eq).y,x=fol_witness(all,false),g=both(v->g,set_in(x,h->d));
  Theorem row=restricted_node_row(v,k,old,x,logic_and_right(logic_assume(g)));
  return rewrite(fol_all_intro(all,logic_curry(row)),logic_eq_symmetry(rule));
}

typedef struct {
  PairedColorMap *v;
  Symbol tail,k,out,body,edgeColor,zColor,delta,xor,edgeBack;
  bool fixed;
  Theorem nodeColors,zRead,eRead,difference,front,terminal,fixedEdge;
} ColorLift;

static Theorem clamp_color(const ColorMap *m,Symbol k,Symbol x,Symbol g){
  Symbol c=color(m,k,x);
  Theorem typed=truth(g,four_color_member(m->s,at(m,k,x)));
  return compose(typed,four_color_normalization_identity(m->clamp,c));
}

static Theorem xor_rule(Theorem t,Symbol a,Symbol b,Symbol g){
  return exact(g,proof_template_instantiate(t,a,b));
}

static Theorem read_lift(const ColorLift *l,Symbol x,Theorem xIn,Theorem zTest,Theorem eTest,
    bool isZ,bool isEdge){
  const ColorMap *m=&l->v->m;
  Symbol g=get_thm(xIn)->x,z=l->v->z,e=l->v->e,plain=color(m,l->k,x);
  Symbol follow=ite(eq_value(x,e),l->edgeColor,plain);
  FolFold raw[2];
  fol_unfold_begin(&raw[0],m->at);
  fol_unfold_begin(&raw[1],require_function_graph(m->s));
  Theorem row=compose(xIn,fun_graph_value(m->s,m->d,l->body,x));
  Symbol value=ite(eq_value(x,z),l->zColor,follow);
  row=fol_align_conclusion(row,eq_value(at(m,l->out,x),value));
  fol_fold_end(&raw[1]);
  fol_fold_end(&raw[0]);
  row=chain(row,four_color_walkup_choose(eq_value(x,z),l->zColor,follow,isZ,zTest));
  if(!isZ)row=chain(row,four_color_walkup_choose(eq_value(x,e),l->edgeColor,plain,isEdge,eTest));
  row=fol_object_congruence(row,unary(m->clamp,context.Bvar0));
  Theorem stable;
  if(isZ&&l->fixed)stable=xor_rule(four_color_xor_clamp(m->s),l->delta,l->edgeColor,g);
  else{
    Symbol input=isZ?l->v->f:isEdge?l->edgeBack:x;
    stable=clamp_color(m,l->k,input,g);
  }
  return chain(row,stable);
}

static Theorem read_survivor(const ColorLift *l,Symbol x,Theorem in){
  PairedColorMap *v=l->v;
  Theorem detail=live_details(v,x,move_set(x,in,v->newCarrier));
  Theorem distinct=logic_and_right(detail);
  return read_lift(l,x,logic_and_left(detail),logic_and_left(distinct),logic_and_right(distinct),false,false);
}

static Theorem inequation_symmetry(Symbol a,Symbol b,Theorem distinct){
  return fol_rewrite(distinct,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
}

static Theorem difference_at_cuts(const ColorLift *l){
  const ColorMap *m=&l->v->m;
  Symbol g=l->v->g,a=l->edgeColor,d=l->delta,out=term(l->xor,l->zColor,a);
  Theorem flip=xor_rule(four_color_xor_commutative(m->s),l->zColor,a,g);
  Theorem inner=xor_rule(four_color_xor_commutative(m->s),d,a,g);
  Theorem move=fol_object_congruence(inner,term(l->xor,ctx_lift(a),context.Bvar0));
  Theorem cancel=xor_rule(four_color_xor_cancel(m->s),a,d,g);
  Theorem typed=truth(g,four_color_member(m->s,unary(boolean.P1,unary(boolean.P1,Y))));
  Theorem stable=compose(typed,four_color_normalization_identity(m->clamp,d));
  return fol_align_conclusion(chain(chain(chain(flip,move),cancel),stable),eq_value(out,d));
}

static Theorem lift_proper_edge(const ColorLift *l,Theorem guard){
  const PairedColorMap *v=l->v;
  const ColorMap *m=&v->m,*h=&v->h;
  Symbol g=v->g,a=l->edgeColor,c=l->zColor,test=eq_value(c,a),local=both(g,test);
  Theorem assume=logic_and_right(logic_assume(local)),equal;
  if(l->fixed){
    Symbol diag=term(l->xor,a,a);
    Theorem diagonal=exact(local,four_color_xor_diagonal(m->s,a));
    Theorem move=fol_object_congruence(assume,term(l->xor,context.Bvar0,ctx_lift(a)));
    move=fol_align_conclusion(move,eq_value(term(l->xor,c,a),diag));
    equal=chain(chain(logic_eq_symmetry(logic_weaken(local,l->difference)),move),diagonal);
  }else{
    Symbol last=term(require_list_last_or(m->s),term(require_map_paired_perimeter(m->s),X,l->tail),boolean.False);
    Theorem lastIn=logic_and_left(l->terminal),lastStep=logic_and_right(l->terminal);
    Theorem nIn=closed_step(h,NODE,last,lastIn);
    Theorem toOld=surviving_edge(v,step(h,NODE,last),nIn);
    Theorem ends=chain(color_move(m,l->k,toOld),edge_color_move(m,l->k,lastStep));
    Theorem row=logic_and_left(node_row(h,l->k,last,l->nodeColors,lastIn));
    Theorem aEqLast=chain(logic_eq_symmetry(ends),row);
    Theorem lastEq=chain(logic_eq_symmetry(logic_weaken(local,aEqLast)),logic_eq_symmetry(assume));
    Symbol b=color(m,l->k,v->added),start=color(m,l->k,last);
    Theorem switchToC=fol_object_congruence(lastEq,term(l->xor,context.Bvar0,ctx_lift(b)));
    equal=chain(switchToC,xor_rule(four_color_xor_commutative(m->s),c,b,local));
    equal=fol_align_conclusion(equal,eq_value(term(l->xor,start,b),term(l->xor,b,c)));
  }
  return reject(test,contradict(equal,logic_weaken(local,guard),boolean.False));
}

static Theorem unequal_edge_back_z(const ColorLift *l,Theorem addIn){
  const PairedColorMap *v=l->v;
  const ColorMap *m=&v->m;
  Symbol p=l->edgeBack,test=eq_value(p,v->z),g=get_thm(addIn)->x,local=both(g,test);
  Theorem chosen=logic_and_right(logic_assume(local));
  Theorem move=fol_object_congruence(chosen,at(m,ctx_lift(m->p[EDGE]),context.Bvar0));
  Theorem twice=old_edge_twice(v,v->added,logic_weaken(local,addIn));
  Theorem same=chain(logic_eq_symmetry(twice),move);
  return reject(test,contradict(same,logic_and_right(logic_weaken(local,v->nonfixed)),boolean.False));
}

static Theorem lift_edge_node_row(const ColorLift *l){
  const PairedColorMap *v=l->v;
  const ColorMap *m=&v->m;
  Symbol g=v->g,p=l->edgeBack,test=eq_value(p,v->e),hit=both(g,test),miss=both(g,neg(test));
  Theorem atE=color_move(m,l->out,logic_and_right(logic_assume(hit)));
  Theorem addedIn=closed_step(m,NODE,v->e,v->eIn);
  Theorem xIn=closed_step(m,EDGE,v->added,addedIn);
  Theorem noZ=unequal_edge_back_z(l,addedIn),noE=logic_and_right(logic_assume(miss));
  Theorem remaining=new_member(v,p,logic_weaken(miss,xIn),logic_weaken(miss,noZ),noE);
  Theorem good=chain(read_survivor(l,p,remaining),logic_eq_symmetry(logic_weaken(miss,l->eRead)));
  return choose_cases(g,test,atE,good);
}

static Theorem lift_fixed_z_node_row(const ColorLift *l){
  const PairedColorMap *v=l->v;
  const ColorMap *m=&v->m;
  Theorem move=fol_object_congruence(l->fixedEdge,at(m,ctx_lift(m->p[EDGE]),context.Bvar0));
  Theorem same=chain(move,old_edge_twice(v,v->z,v->zIn));
  return color_move(m,l->out,same);
}

static Theorem external_z_reduced_color(const ColorLift *l){
  const PairedColorMap *v=l->v;
  const ColorMap *m=&v->m,*h=&v->h;
  Theorem fIn=logic_and_left(l->front),fStep=logic_and_right(l->front);
  Symbol w=step(h,NODE,v->f);
  Theorem nIn=closed_step(h,NODE,v->f,fIn),same=surviving_edge(v,w,nIn);
  Theorem through=chain(color_move(m,l->k,same),edge_color_move(m,l->k,fStep));
  Theorem row=logic_and_left(node_row(h,l->k,v->f,l->nodeColors,fIn));
  return chain(logic_eq_symmetry(through),row);
}

static Theorem lift_external_z_node_row(const ColorLift *l,Theorem zReduced){
  const PairedColorMap *v=l->v;
  const ColorMap *h=&v->h;
  Theorem fIn=logic_and_left(l->front),fStep=logic_and_right(l->front);
  Symbol w=step(h,NODE,v->f),hx=step(h,EDGE,w),x=step(&v->m,EDGE,v->n);
  Theorem nIn=closed_step(h,NODE,v->f,fIn),ehIn=closed_step(h,EDGE,w,nIn);
  Theorem same=surviving_edge(v,w,nIn);
  Theorem substituted=fol_object_congruence(fStep,at(h,ctx_lift(v->m.p[EDGE]),context.Bvar0));
  Theorem gear=fol_align_conclusion(chain(same,substituted),eq_value(hx,x));
  Theorem live=move_point(h->d,ehIn,gear),value=read_survivor(l,x,live);
  return chain(chain(value,zReduced),logic_eq_symmetry(l->zRead));
}

static Theorem lifted_live_node(const ColorLift *l,Symbol x,Theorem xIn,Theorem zReduced){
  const PairedColorMap *v=l->v;
  const ColorMap *m=&v->m,*h=&v->h;
  Symbol g=get_thm(xIn)->x,n=step(m,NODE,x),hn=step(h,NODE,x),nx=face_back(m,x),hx=face_back(h,x);
  Symbol zTest=eq_value(n,v->z),eTest=eq_value(n,v->e),wish=eq_value(color(m,l->out,nx),color(m,l->out,x));
  Theorem row=logic_and_left(node_row(h,l->k,x,l->nodeColors,xIn));
  Theorem nhIn=closed_step(h,NODE,x,xIn),sameEdge=surviving_edge(v,hn,nhIn),formula=reduced_node(v,x,xIn);
  Theorem fromReduced=logic_eq_symmetry(read_survivor(l,x,xIn));
  Symbol first=both(g,zTest),remaining=both(g,neg(zTest));
  Theorem hit=logic_and_right(logic_assume(first));
  Theorem take=choose_node(v,x,formula,hit,0,true,false);
  Theorem left=chain(edge_color_move(m,l->out,hit),logic_weaken(first,l->eRead));
  Theorem hFirst=chain(color_move(m,l->k,logic_weaken(first,sameEdge)),edge_color_move(m,l->k,take));
  left=chain(chain(left,logic_eq_symmetry(hFirst)),logic_weaken(first,row));
  left=chain(left,logic_weaken(first,fromReduced));

  Symbol second=both(remaining,eTest),ordinary=both(remaining,neg(eTest));
  Theorem other=logic_and_right(logic_assume(remaining)),hitsE=logic_and_right(logic_assume(second));
  Theorem nBranch=choose_node(v,x,formula,logic_weaken(second,other),hitsE,false,true);
  Theorem right;
  if(l->fixed){
    Theorem nhEqualsE=chain(nBranch,logic_weaken(second,l->fixedEdge));
    Theorem nhLive=live_details(v,hn,move_set(hn,logic_weaken(second,nhIn),v->newCarrier));
    right=contradict(nhEqualsE,logic_and_right(logic_and_right(nhLive)),wish);
  }else{
    Theorem toZ=chain(edge_color_move(m,l->out,hitsE),color_move(m,l->out,old_edge_twice(v,v->z,logic_weaken(second,v->zIn))));
    Theorem hSecond=chain(color_move(m,l->k,logic_weaken(second,sameEdge)),edge_color_move(m,l->k,nBranch));
    right=chain(chain(toZ,logic_weaken(second,l->zRead)),logic_eq_symmetry(logic_weaken(second,zReduced)));
    right=chain(chain(right,logic_eq_symmetry(hSecond)),logic_weaken(second,row));
    right=chain(right,logic_weaken(second,fromReduced));
  }
  Theorem stay=choose_node(v,x,formula,logic_weaken(ordinary,other),logic_and_right(logic_assume(ordinary)),false,false);
  Theorem change=fol_object_congruence(stay,at(m,ctx_lift(m->p[EDGE]),context.Bvar0));
  Theorem invariant=fol_align_conclusion(chain(logic_weaken(ordinary,sameEdge),change),eq_value(hx,nx));
  Theorem hxIn=closed_step(h,EDGE,hn,nhIn);
  Theorem nxIn=move_point(h->d,logic_weaken(ordinary,hxIn),invariant);
  Theorem third=chain(read_survivor(l,nx,nxIn),color_move(m,l->k,logic_eq_symmetry(invariant)));
  third=chain(chain(third,logic_weaken(ordinary,row)),logic_weaken(ordinary,fromReduced));
  return choose_cases(g,zTest,left,choose_cases(remaining,eTest,right,third));
}

static Theorem lifted_live_row(const ColorLift *l,Symbol x,Theorem xIn,Theorem zReduced){
  const PairedColorMap *v=l->v;
  const ColorMap *h=&v->h,*m=&v->m;
  Symbol hx=step(h,EDGE,x);
  Theorem same=lifted_live_node(l,x,xIn,zReduced);
  Theorem old=node_row(h,l->k,x,l->nodeColors,xIn),xRead=read_survivor(l,x,xIn);
  Theorem hxIn=closed_step(h,EDGE,x,xIn),view=surviving_edge(v,x,xIn);
  Theorem across=read_survivor(l,hx,hxIn);
  Theorem through=color_move(m,l->out,view);
  Theorem transfer=chain(logic_eq_symmetry(across),through);
  Theorem edge=change_inequality(logic_and_right(old),transfer,logic_eq_symmetry(xRead));
  return bool_implications_conjoin(same,edge);
}

static Theorem cut_row(const ColorLift *l,Theorem decision,Theorem node,Theorem deny,bool first){
  const PairedColorMap *v=l->v;
  const ColorMap *m=&v->m;
  Symbol g=get_thm(decision)->x;
  Theorem move=fol_object_congruence(decision,color(m,ctx_lift(l->out),
    at(m,ctx_lift(m->p[EDGE]),at(m,ctx_lift(m->p[NODE]),context.Bvar0))));
  Theorem there=chain(move,logic_weaken(g,node));
  Theorem point=color_move(m,l->out,decision);
  Theorem same=chain(there,logic_eq_symmetry(point));
  Theorem ew=fol_object_congruence(logic_eq_symmetry(decision),color(m,ctx_lift(l->out),at(m,ctx_lift(m->p[EDGE]),context.Bvar0)));
  Theorem left=logic_eq_symmetry(logic_weaken(g,first?l->eRead:l->zRead));
  if(!first)left=chain(left,color_move(m,l->out,logic_eq_symmetry(old_edge_twice(v,v->z,logic_weaken(g,v->zIn)))));
  left=chain(left,ew);
  Theorem right=chain(logic_eq_symmetry(logic_weaken(g,first?l->zRead:l->eRead)),logic_eq_symmetry(point));
  Theorem different=change_inequality(logic_weaken(g,deny),left,right);
  return bool_implications_conjoin(same,different);
}

static Theorem prove_lifted_coloring(const ColorLift *l,Theorem distinct){
  const PairedColorMap *v=l->v;
  const ColorMap *m=&v->m;
  Theorem rule=node_coloring_rule(m,l->out,v->g);
  Symbol all=view(get_thm(rule)->y,equality_axioms.Eq).y,x=fol_witness(all,false),g=both(v->g,set_in(x,m->d));
  Theorem xIn=logic_and_right(logic_assume(g));
  Theorem zReduced=l->fixed?0:external_z_reduced_color(l);
  Theorem sameZ=l->fixed?lift_fixed_z_node_row(l):lift_external_z_node_row(l,zReduced);
  Theorem sameE=lift_edge_node_row(l);
  Symbol zTest=eq_value(x,v->z),eTest=eq_value(x,v->e),zArm=both(g,zTest),skip=both(g,neg(zTest));
  Symbol eArm=both(skip,eTest),common=both(skip,neg(eTest));
  Theorem swapped=inequation_symmetry(l->zColor,l->edgeColor,distinct);
  Theorem first=cut_row(l,logic_and_right(logic_assume(zArm)),sameZ,swapped,true);
  Theorem second=cut_row(l,logic_and_right(logic_assume(eArm)),sameE,distinct,false);
  Theorem noZ=logic_and_right(logic_assume(skip));
  Theorem member=new_member(v,x,logic_weaken(common,xIn),logic_weaken(common,noZ),logic_and_right(logic_assume(common)));
  Theorem third=lifted_live_row(l,x,member,zReduced);
  Theorem row=choose_cases(g,zTest,first,choose_cases(skip,eTest,second,third));
  return rewrite(fol_all_intro(all,logic_curry(row)),logic_eq_symmetry(rule));
}

static Theorem paired_coloring_lift(PairedColorMap *v,bool fixed,Symbol target,Theorem input){
  const ColorMap *m=&v->m;
  Symbol g=v->g,tail=unary(boolean.P0,Y),other=unary(boolean.P1,Y);
  Symbol k=fixed?unary(boolean.P0,other):other,d=fixed?unary(m->clamp,unary(boolean.P1,other)):boolean.False;
  ColorLift l={.v=v,.tail=tail,.k=k,.delta=d,.xor=require_four_color_xor(m->s),.fixed=fixed,
    .edgeBack=step(m,EDGE,v->added)};
  Theorem boundary=logic_and_left(input),conditions=logic_and_right(input);
  const char *name=fixed?"map-paired-perimeter-fixed-links":"map-paired-perimeter-external-links";
  Theorem links=apply(fact(m,name,X,tail,g),boundary);
  Theorem data=logic_and_right(links);
  if(fixed)l.fixedEdge=logic_and_left(data);
  else{l.front=logic_and_left(data);l.terminal=logic_and_left(logic_and_right(data));}
  l.nodeColors=as_node_coloring(&v->h,k,logic_and_left(conditions));
  l.edgeColor=color(m,k,l.edgeBack);
  l.zColor=fixed?term(l.xor,d,l.edgeColor):color(m,k,v->f);
  Symbol x=context.Bvar0;
  l.body=ite(eq_value(x,ctx_lift(v->z)),ctx_lift(l.zColor),
    ite(eq_value(x,ctx_lift(v->e)),ctx_lift(l.edgeColor),color(m,ctx_lift(k),x)));
  l.out=fun_graph(m->s,m->d,l.body);
  Theorem eNeZ=old_edge_distinct(v,v->z,v->zIn);
  l.zRead=read_lift(&l,v->z,v->zIn,truth(g,eq_reflexive(v->z)),0,true,false);
  l.eRead=read_lift(&l,v->e,v->eIn,eNeZ,truth(g,eq_reflexive(v->e)),false,true);
  if(fixed)l.difference=difference_at_cuts(&l);
  Theorem distinct=lift_proper_edge(&l,logic_and_right(conditions));
  Theorem proper=prove_lifted_coloring(&l,distinct);

  ThmBody existential=view(target,quantifiers.ExistsAnd);
  Theorem expanded=fol_evaluate(l.out,existential.y);
  Symbol q=get_thm(expanded)->f;
  Symbol all=fixed?view(q,boolean.And).x:q;
  Symbol dart=fol_witness(all,false),here=both(g,set_in(dart,v->h.d));
  Theorem agreement=fol_all_intro(all,logic_curry(read_survivor(&l,dart,logic_and_right(logic_assume(here)))));
  if(fixed){
    Theorem diff=logic_eq_congruence(l.xor,l.zRead,l.eRead);
    agreement=bool_implications_conjoin(agreement,chain(diff,l.difference));
  }
  return fol_exists_intro(target,l.out,bool_implications_conjoin(proper,agreement));
}

Theorem four_color_paired_coloring(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool restrictColor=!strcmp(name,"map-paired-coloring-restrict"),fixed=!strcmp(name,"map-paired-coloring-lift-fixed");
  theory_require(restrictColor||fixed||!strcmp(name,"map-paired-coloring-lift-external"),"unknown paired coloring law");
  const char *deps[]={"map-closed-carrier","map-permutations","map-coloring-node","map-paired-walkup-valid",
    "delete-dart-carrier-member","map-paired-walkup-edge","map-paired-walkup-node"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  if(!restrictColor){
    const char *links=fixed?"map-paired-perimeter-fixed-links":"map-paired-perimeter-external-links";
    (void)four_color_finitary_fact(s,links,X,Y);
    (void)four_color_xor_commutative(s);
    if(fixed){
      (void)four_color_xor_cancel(s);
      (void)four_color_xor_clamp(s);
      (void)four_color_xor_diagonal(s,X);
    }
    (void)four_color_member(s,X);
    (void)fun_graph_value(s,X,Y,X);
  }
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_four_color(s),0,1},
    {require_map_coloring(s),0,2},{require_is_finite_map(s),0,1},{require_permutation_on(s),0,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_map_plain(s),0,1},
    {require_to_finite_map(s),0,1},{require_map_paired_walkup(s),0,2},{require_delete_dart_carrier(s),0,2},
    {require_map_paired_perimeter(s),0,2},{require_list_last_or(s),0,2},{require_four_color_xor(s),0,2},
    {require_function_graph(s),2,2},{require_list_cons(s),0,2},{require_to_list(s),0,1},
    {require_is_list(s),0,1},{require_map_node_perimeter(s),0,2},{require_map_quasicubic(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  Theorem data=logic_and_left(input),base=restrictColor?data:logic_and_left(logic_and_left(data));
  PairedColorMap v=paired_color_map(s,unary(boolean.P0,X),unary(boolean.P1,X),base);
  Theorem out;
  if(restrictColor)out=paired_coloring_restrict(&v,Y,logic_and_right(input));
  else{
    v.nonfixed=logic_and_left(logic_and_right(logic_and_left(data)));
    out=paired_coloring_lift(&v,fixed,law.y,input);
  }
  out=fol_align_conclusion(out,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,out);
}
