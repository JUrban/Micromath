#include "patch-proof.h"
#include "color-bits.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/patch.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef struct {
  Patch patch;
  PatchSide side[2];
  Symbol at,clamp,colors,k[2],glue,graph,body;
  Theorem definition,agreement,coloring[2];
} ColoringPatch;

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem truth(Symbol g,Theorem eq){return logic_from_truth(g,proof_equation(eq));}

static Theorem apply(Theorem implication,Theorem premise){
  return logic_apply(implication,fol_align_conclusion(premise,view(get_thm(implication)->y,boolean.Impl).x));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem rewrite(Theorem premise,Theorem equality){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(first.y,second.y)));
}

static Theorem change_member(Theorem member,Theorem equality,Symbol x){
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(get_thm(member)->x,equality),x,true));
}

static Symbol color(const ColoringPatch *c,Symbol graph,Symbol x){
  return unary(c->clamp,term(c->at,graph,x));
}

static ColoringPatch coloring_patch(DefinitionState *s,Symbol colors,Theorem valid){
  Symbol op=four_color_patch_require(s,PATCH_GLUE_COLORING),graph=require_function_graph(s);
  ColoringPatch c={.patch=four_color_patch_data(s,valid),.colors=colors,.k={p0(colors),p1(colors)},
    .at=require_graph_apply(s),.clamp=require_to_four_color(s),.glue=term(op,X,colors)};
  c.side[0]=four_color_patch_side(&c.patch,PATCH_DISK_SIDE);
  c.side[1]=four_color_patch_side(&c.patch,PATCH_REMAINDER_SIDE);
  c.definition=opened(op,X,colors);
  ThmBody data=view(get_thm(c.definition)->f,graph);
  c.body=data.y;c.graph=fun_graph(s,c.patch.ambientCarrier,c.body);
  c.definition=proof_trans(c.definition,fol_equal(get_thm(c.definition)->f,c.graph));
  return c;
}

static Theorem at_color(const ColoringPatch *c,Symbol graph,Symbol a,Symbol b,Theorem same){
  Symbol body=color(c,ctx_lift(graph),context.Bvar0);
  Theorem result=fol_object_congruence(same,body);
  return fol_align_conclusion(result,eq_value(color(c,graph,a),color(c,graph,b)));
}

static Theorem inverse_value(const ColoringPatch *c,unsigned side,Symbol x,Theorem typed){
  const PatchSide *a=&c->side[side];Symbol g=get_thm(typed)->x,h=a->graph;
  Symbol hx=term(c->at,h,x),iv=term(c->at,fun_inverse(h),hx);
  Theorem domain=change_member(typed,logic_eq_symmetry(a->domain),x);
  Theorem input=bool_implications_conjoin(logic_weaken(g,a->injection),domain);
  FolFold raw;fol_unfold_begin(&raw,c->at);
  Theorem value=compose(input,fun_inverse_value(h,x));
  value=fol_align_conclusion(value,eq_value(iv,x));
  fol_fold_end(&raw);
  return value;
}

static Theorem choose_branch(Symbol condition,Symbol first,Symbol second,bool left){
  Symbol guard=left?condition:neg(condition),value=left?first:second;
  Theorem selection;
  if(left){
    selection=proof_trans(ite_same_then(condition,first,second,first),ite_diagonal(condition,first));
  }else{
    Theorem swap=proof_symm(ite_swap(condition,second,first));
    selection=ite_rewrite(proof_refl(guard),swap,proof_refl(second));
    selection=proof_trans(selection,ite_same_then(guard,second,first,second));
    selection=proof_trans(selection,ite_diagonal(guard,second));
  }
  return conditional_predicate_with_round(conditional_selection(guard,ite(condition,first,second),
    value,selection),logic_proposition(guard));
}

static Theorem selected_color(const ColoringPatch *c,unsigned side,Symbol x,Theorem typed,Theorem chosen){
  const Patch *p=&c->patch;DefinitionState *s=p->s;Symbol g=get_thm(typed)->x;
  Symbol h=c->side[side].graph,z=term(c->at,h,x),point=term(c->at,fun_inverse(h),z);
  Theorem member=four_color_patch_into_ambient(p,&c->side[side],side,x,typed);
  Theorem evaluated=fol_value(z,c->body);
  Symbol value=get_thm(evaluated)->f;
  ThmBody it=view(value,conditional.Ite),branches=view(it.y,boolean.Pair);
  Theorem law=choose_branch(it.x,branches.x,branches.y,side==PATCH_DISK_SIDE);
  Theorem selected=compose(chosen,law);
  Theorem rawValue=compose(member,fun_graph_value(s,p->ambientCarrier,c->body,z));
  FolFold raw;fol_unfold_begin(&raw,c->at);
  rawValue=fol_align_conclusion(rawValue,eq_value(term(c->at,c->graph,z),value));
  fol_fold_end(&raw);
  Theorem unfolded=proof_congruence(c->at,c->definition,proof_refl(z));
  Theorem actual=chain(chain(truth(g,eq_introduce(unfolded)),rawValue),selected);
  Theorem cleaned=inverse_value(c,side,x,typed);
  actual=chain(actual,at_color(c,c->k[side],point,x,cleaned));
  Theorem clamped=fol_object_congruence(actual,unary(c->clamp,context.Bvar0));
  Symbol expected=color(c,c->k[side],x);
  Theorem palette=truth(g,four_color_member(s,term(c->at,c->k[side],x)));
  Theorem fixed=compose(palette,four_color_normalization_identity(c->clamp,expected));
  return chain(clamped,fixed);
}

static Theorem agreed(const ColoringPatch *c,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem same){
  const Patch *p=&c->patch;DefinitionState *s=p->s;Symbol g=get_thm(same)->x;
  Symbol op=four_color_patch_require(s,PATCH_COLOR_AGREEMENT);
  Theorem agreement=fol_rewrite(logic_weaken(g,c->agreement),opened(op,X,c->colors));
  Theorem instance=fol_all_eliminate(agreement,pair(x,y));
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(xIn,yIn),same);
  Theorem result=apply(instance,premise);
  return fol_align_conclusion(result,eq_value(color(c,c->k[0],x),color(c,c->k[1],y)));
}

static Theorem read_color(const ColoringPatch *c,unsigned side,Symbol x,Theorem typed){
  const Patch *p=&c->patch;Symbol g=get_thm(typed)->x;
  const char *name=side?"patch-glue-remainder-value":"patch-glue-disk-value";
  Theorem premise=side?bool_implications_conjoin(logic_weaken(g,c->agreement),typed):typed;
  return four_color_patch_fact(p,name,pair(c->colors,x),premise);
}

static Theorem disk_read(const ColoringPatch *c,Symbol x,Theorem typed){
  const Patch *p=&c->patch;
  Theorem in=four_color_patch_image_member(p,&c->side[0],x,typed);
  return selected_color(c,PATCH_DISK_SIDE,x,typed,in);
}

static Theorem remainder_read(const ColoringPatch *c,Symbol y,Theorem typed){
  const Patch *p=&c->patch;Symbol g=p->g,z=term(c->at,c->side[1].graph,y);
  Symbol disk=set_in(z,p->diskImage),hit=both(g,disk),miss=both(g,neg(disk));
  Symbol x;
  Theorem back=four_color_patch_preimage(p,&c->side[0],z,logic_and_right(logic_assume(hit)),&x);
  Theorem found=logic_and_left(back),same=logic_and_right(back),hx=term(c->at,c->side[0].graph,x);
  Theorem value=read_color(c,0,x,found);
  Theorem first=chain(chain(at_color(c,c->glue,z,hx,logic_eq_symmetry(same)),value),
    agreed(c,x,y,found,logic_weaken(hit,typed),same));
  Theorem second=selected_color(c,PATCH_REMAINDER_SIDE,y,logic_weaken(miss,typed),logic_and_right(logic_assume(miss)));
  Symbol result=eq_value(color(c,c->glue,z),color(c,c->k[1],y));
  Theorem cases=truth(g,proof_symm(bool_or_complement(disk)));
  return logic_or_cases(cases,fol_align_conclusion(first,result),fol_align_conclusion(second,result));
}

static Theorem graph_at(const ColoringPatch *c,Symbol graph,Symbol from,Symbol to,Theorem equal){
  Theorem result=fol_object_congruence(equal,term(c->at,ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(result,eq_value(term(c->at,graph,from),term(c->at,graph,to)));
}

static Theorem side_colors(const ColoringPatch *c,unsigned side,Symbol x,Theorem typed){
  DefinitionState *s=c->patch.s;Symbol g=get_thm(typed)->x,op=require_map_coloring(s);
  Theorem proof=fol_rewrite(logic_weaken(g,c->coloring[side]),opened(op,c->side[side].map,c->k[side]));
  return apply(fol_all_eliminate(proof,x),typed);
}

static Theorem colors_from(const ColoringPatch *c,unsigned side,Symbol from,Symbol to,
                           Theorem typed,Theorem equal){
  Symbol image=term(c->at,c->side[side].graph,from);
  Theorem left=at_color(c,c->glue,to,image,logic_eq_symmetry(equal));
  return chain(left,read_color(c,side,from,typed));
}

static Theorem edge_color(const ColoringPatch *c,const MapStructure *m,const MapStructure *ambient,
    unsigned side,Symbol x,Symbol z,Theorem typed,Theorem origin,Theorem outside,Theorem root,Theorem local){
  const Patch *p=&c->patch;Symbol at=c->at,g=get_thm(typed)->x,h=c->side[side].graph,hx=term(at,h,x);
  Symbol edge=ambient->edge.graph,ex=term(at,m->edge.graph,x),ez=term(at,edge,z);
  Theorem input=side?typed:bool_implications_conjoin(typed,outside);
  Theorem morphism=fol_all_eliminate(logic_weaken(g,p->edgePreserved[side]),x);
  Theorem equation=chain(apply(morphism,input),graph_at(c,edge,hx,z,origin));
  Theorem exIn=four_color_patch_permutation_value(p,&m->edge,x,typed);
  Theorem edgeValue=colors_from(c,side,ex,ez,exIn,equation);
  Theorem comparison=logic_eq_symmetry(logic_eq_congruence(equality_axioms.Eq,edgeValue,root));
  Theorem difference=logic_eq_congruence(boolean.Not,comparison,comparison);
  return rewrite(logic_and_right(local),difference);
}

static Theorem face_off(const ColoringPatch *c,const MapStructure *m,const MapStructure *ambient,
    unsigned side,Symbol x,Symbol z,Theorem typed,Theorem origin,Theorem outside,Theorem root,Theorem local){
  const Patch *p=&c->patch;Symbol at=c->at,hx=term(at,c->side[side].graph,x);
  Symbol face=ambient->face.graph,fx=term(at,m->face.graph,x),fz=term(at,face,z);
  const char *name=side?"patch-remainder-face-off-boundary":"patch-disk-face-off-boundary";
  Theorem morphism=four_color_patch_fact(p,name,x,bool_implications_conjoin(typed,outside));
  Theorem equation=chain(morphism,graph_at(c,face,hx,z,origin));
  Theorem fxIn=four_color_patch_permutation_value(p,&m->face,x,typed);
  Theorem value=colors_from(c,side,fx,fz,fxIn,equation);
  return chain(chain(value,logic_and_left(local)),logic_eq_symmetry(root));
}

static Theorem remainder_face(const ColoringPatch *c,const MapStructure *m,const MapStructure *disk,
    const MapStructure *ambient,Symbol x,Symbol z,Theorem typed,Theorem origin,Theorem root,Theorem local){
  const Patch *p=&c->patch;Symbol at=c->at,g=get_thm(typed)->x,fx=term(at,m->face.graph,x);
  Symbol on=set_in(fx,c->side[1].range),hit=both(g,on),miss=both(g,neg(on));
  Theorem fxIn=four_color_patch_permutation_value(p,&m->face,x,typed);
  Theorem cross=four_color_patch_fact(p,"patch-remainder-seam",fx,logic_weaken(hit,fxIn));
  Theorem diskImage=rewrite(logic_and_right(logic_assume(hit)),logic_eq_symmetry(cross));
  Symbol target=term(at,c->side[1].graph,fx),d;
  Theorem pre=four_color_patch_preimage(p,&c->side[0],target,diskImage,&d);
  Theorem dIn=logic_and_left(pre),shared=logic_and_right(pre);
  Theorem pairIn=bool_implications_conjoin(dIn,logic_weaken(hit,typed));
  Theorem mixed=four_color_patch_fact(p,"patch-mixed-face",pair(d,x),pairIn);
  Theorem step=rewrite(shared,logic_eq_symmetry(mixed));
  Symbol hx=term(at,c->side[1].graph,x),face=ambient->face.graph,fd=term(at,disk->face.graph,d);
  step=chain(step,graph_at(c,face,hx,z,logic_weaken(hit,origin)));
  Symbol fz=term(at,face,z);
  Theorem fdIn=four_color_patch_permutation_value(p,&disk->face,d,dIn);
  Theorem value=colors_from(c,0,fd,fz,fdIn,step);
  Theorem diskOld=side_colors(c,0,d,dIn);
  Theorem first=chain(value,logic_and_left(diskOld));
  first=chain(first,agreed(c,d,fx,dIn,logic_weaken(hit,fxIn),shared));
  first=chain(chain(first,logic_weaken(hit,logic_and_left(local))),logic_eq_symmetry(logic_weaken(hit,root)));
  Theorem second=face_off(c,m,ambient,1,x,z,logic_weaken(miss,typed),logic_weaken(miss,origin),
    logic_and_right(logic_assume(miss)),logic_weaken(miss,root),logic_weaken(miss,local));
  Symbol result=eq_value(color(c,c->glue,fz),color(c,c->glue,z));
  Theorem cases=truth(g,proof_symm(bool_or_complement(on)));
  return logic_or_cases(cases,fol_align_conclusion(first,result),fol_align_conclusion(second,result));
}

static Theorem disk_origin(const ColoringPatch *c,Symbol z,Theorem ambientMember,Theorem notRemainder){
  const Patch *p=&c->patch;Symbol g=get_thm(ambientMember)->x;
  Symbol H=p->diskImage,J=p->remImage,h=set_in(z,H),j=set_in(z,J);
  Theorem law=truth(g,four_color_finitary_fact(p->s,"patch-cover-overlap",X,Y));
  Theorem partition=logic_and_left(apply(law,logic_weaken(g,p->valid)));
  Theorem member=change_member(ambientMember,logic_eq_symmetry(partition),z);
  Theorem either=fol_rewrite(member,set_union2_membership(z,H,J));
  Symbol disk=both(g,h),rem=both(g,j);
  Theorem contradiction=logic_contradiction(logic_extract(rem,j),logic_weaken(rem,notRemainder),h);
  return logic_or_cases(either,logic_extract(disk,h),contradiction);
}

static Theorem glued_at(const ColoringPatch *c,const MapStructure *m,const MapStructure *disk,
    const MapStructure *ambient,unsigned side,Symbol z,Theorem image,Theorem outside){
  const Patch *p=&c->patch;Symbol g=get_thm(image)->x,x;
  Theorem back=four_color_patch_preimage(p,&c->side[side],z,image,&x);
  Theorem typed=logic_and_left(back),origin=logic_and_right(back);
  Theorem root=colors_from(c,side,x,z,typed,origin);
  Theorem local=side_colors(c,side,x,typed);
  Theorem off=0;
  if(!side){
    Theorem seam=four_color_patch_fact(p,"patch-disk-seam",x,typed);
    Theorem moved=logic_eq_argument(sets.In,logic_eq_symmetry(origin),p->remImage,false);
    Theorem eq=chain(moved,seam);
    off=rewrite(outside,logic_eq_congruence(boolean.Not,eq,eq));
  }
  Theorem edge=edge_color(c,m,ambient,side,x,z,typed,origin,off,root,local);
  Theorem face=side?remainder_face(c,m,disk,ambient,x,z,typed,origin,root,local):
    face_off(c,m,ambient,0,x,z,typed,origin,off,root,local);
  return logic_weaken(g,bool_implications_conjoin(face,edge));
}

static Theorem glued_coloring(const ColoringPatch *c){
  const Patch *p=&c->patch;DefinitionState *s=p->s;Symbol at=c->at,mapColoring=require_map_coloring(s);
  MapStructure disk=four_color_patch_map(p,c->side[0].map,PATCH_DISK_ROLE);
  MapStructure rem=four_color_patch_map(p,c->side[1].map,PATCH_REMAINDER_ROLE);
  MapStructure ambient=four_color_patch_map(p,p->ambientMap,PATCH_AMBIENT_ROLE);
  Theorem def=opened(mapColoring,p->ambientMap,c->glue);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),g=both(p->g,set_in(z,p->ambientCarrier));
  Symbol inJ=set_in(z,p->remImage),yes=both(g,inJ),no=both(g,neg(inJ));
  Theorem rim=logic_and_right(logic_assume(yes)),outside=logic_and_right(logic_assume(no));
  Theorem first=glued_at(c,&rem,&disk,&ambient,1,z,rim,0);
  Theorem dims=disk_origin(c,z,logic_extract(no,set_in(z,p->ambientCarrier)),outside);
  Theorem second=glued_at(c,&disk,&disk,&ambient,0,z,dims,outside);
  Symbol fz=term(at,ambient.face.graph,z),ez=term(at,ambient.edge.graph,z),root=color(c,c->glue,z);
  Symbol value=both(eq_value(color(c,c->glue,fz),root),neg(eq_value(color(c,c->glue,ez),root)));
  Theorem split=truth(g,proof_symm(bool_or_complement(inJ)));
  Theorem colors=logic_or_cases(split,fol_align_conclusion(first,value),fol_align_conclusion(second,value));
  Theorem proof=fol_rewrite_reverse(fol_all_intro(all,logic_curry(colors)),def);

  Symbol guard=p->g,finite=require_finite(s),function=require_function(s),domain=require_function_domain(s);
  Theorem fn=truth(guard,fun_graph_function(s,p->ambientCarrier,c->body));
  Theorem dom=truth(guard,fun_graph_domain(s,p->ambientCarrier,c->body));
  dom=fol_align_conclusion(dom,eq_value(fun_domain(c->graph),p->ambientCarrier));
  Theorem fields=truth(guard,four_color_finitary_fact(s,"map-permutations",p->ambientMap,Y));
  Theorem domainFinite=fol_object_congruence(logic_eq_symmetry(dom),unary(finite,context.Bvar0));
  domainFinite=rewrite(logic_and_left(fields),domainFinite);
  Theorem isFinite=apply(truth(guard,cardinal_truth(s,"finite-function",c->graph,Y)),
    bool_implications_conjoin(fn,domainFinite));
  fn=fol_rewrite_reverse(fn,proof_diagonal_congruence(function,c->definition));
  isFinite=fol_rewrite_reverse(isFinite,proof_diagonal_congruence(finite,c->definition));
  Theorem change=proof_diagonal_congruence(domain,c->definition);
  dom=fol_rewrite_reverse(dom,proof_congruence(equality_axioms.Eq,change,proof_refl(p->ambientCarrier)));
  return bool_implications_conjoin(fn,bool_implications_conjoin(isFinite,bool_implications_conjoin(dom,proof)));
}

Theorem four_color_patch_coloring(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool disk=!strcmp(name,"patch-glue-disk-value"),rem=!strcmp(name,"patch-glue-remainder-value");
  bool glueColoring=!strcmp(name,"patch-glue-coloring");
  theory_require(disk||rem||glueColoring,"unknown patch coloring proof");
  if(rem)(void)four_color_finitary_fact(s,"patch-glue-disk-value",X,Y);
  if(glueColoring){
    const char *deps[]={"patch-glue-disk-value","patch-glue-remainder-value","patch-cover-overlap",
      "patch-disk-seam","patch-remainder-seam","patch-disk-face-off-boundary",
      "patch-remainder-face-off-boundary","patch-mixed-face","map-permutations"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)cardinal_truth(s,"finite-function",X,Y);
  }
  Symbol graph=require_function_graph(s),at=require_graph_apply(s),d=require_map_darts(s),
    glue=four_color_patch_require(s,PATCH_GLUE_COLORING),clamp=require_to_four_color(s);
  FolOperator ops[]={{graph,2,2},{at,0,2},{clamp,0,1},{d,0,1},{glue,0,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_list_map(s),2,2},
    {require_permutation_on(s),0,2},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_map_node(s),0,1},{require_finite(s),0,1}};
  FolFold folds[15];fol_operators_begin(folds,15,ops);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(statement.x),tail=logic_and_right(given);
  ColoringPatch c=coloring_patch(s,glueColoring?Y:p0(Y),logic_and_left(given));
  Theorem result;
  if(disk)result=disk_read(&c,p1(Y),tail);
  else if(rem){
    c.agreement=logic_and_left(tail);
    result=remainder_read(&c,p1(Y),logic_and_right(tail));
  }else{
    c.coloring[0]=logic_and_left(tail);
    c.coloring[1]=logic_and_left(logic_and_right(tail));
    c.agreement=logic_and_right(logic_and_right(tail));
    result=glued_coloring(&c);
  }
  fol_operators_end(folds,15);
  return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
}
