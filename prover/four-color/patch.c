#include "patch-proof.h"
#include "color-bits.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/graphs.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/snip.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/linear.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include <string.h>

enum { EDGE_FIELD, NODE_FIELD, FACE_FIELD };

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}

static Theorem truth(Symbol g,Theorem equation){
  return logic_from_truth(g,proof_equation(equation));
}

static Theorem apply(Theorem rule,Theorem premise){
  Symbol expected=view(get_thm(rule)->y,boolean.Impl).x;
  return logic_apply(rule,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem rewrite(Theorem premise,Theorem equality){
  Symbol expected=view(get_thm(equality)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(premise,expected),equality);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(first.y,second.y)));
}

static Theorem member_set(Theorem member,Theorem eq,Symbol x){
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(get_thm(member)->x,eq),x,true));
}

static Theorem subset_at(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol local=get_thm(member)->x;
  Theorem use=apply(truth(local,set_subset_eliminate(x,a,b)),logic_weaken(local,subset));
  return apply(use,member);
}

Patch four_color_patch_data(DefinitionState *s,Theorem validation){
  return four_color_patch_data_at(s,X,validation);
}

Patch four_color_patch_data_at(DefinitionState *s,Symbol record,Theorem validation){
  Symbol valid=four_color_patch_require(s,PATCH_VALID),dart=require_map_darts(s),g=get_thm(validation)->x;
  Symbol ambient=unary(four_color_patch_require(s,PATCH_AMBIENT),record);
  Symbol disk=unary(four_color_patch_require(s,PATCH_DISK_MAP),record);
  Symbol hd=unary(four_color_patch_require(s,PATCH_DISK_INJECTION),record);
  Symbol hr=unary(four_color_patch_require(s,PATCH_REMAINDER_INJECTION),record);
  Symbol mapped=unary(four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),record);
  Symbol carrier=unary(dart,ambient),H=fun_image(hd),J=fun_image(hr),seam=fun_image(mapped);
  Symbol complement=neg(set_in(context.Bvar0,ctx_lift(H))),outside=set_select(carrier,complement);
  Theorem parts=fol_rewrite(validation,opened(valid,record,record));
  Theorem tail=logic_and_right(parts),typed=logic_and_left(tail);
  tail=logic_and_right(tail);
  Theorem cycles=logic_and_left(tail);
  Theorem image=logic_and_left(logic_and_right(tail));
  Theorem maps=logic_and_left(parts),morph=logic_and_right(logic_and_right(tail));
  Theorem diskEdge=logic_and_left(morph);morph=logic_and_right(morph);
  Theorem diskNode=logic_and_left(morph);morph=logic_and_right(morph);
  Patch p={.s=s,.g=g,.record=record,.ambientMap=ambient,.ambientCarrier=carrier,.diskMap=disk,.diskGraph=hd,
    .diskWord=unary(four_color_patch_require(s,PATCH_DISK_BOUNDARY),record),.mapped=mapped,
    .diskImage=H,.remImage=J,.seam=seam,.outside=outside,.outsideBody=complement,
    .list=require_to_list(s),.len=require_list_length(s),.at=require_graph_apply(s),
    .valid=validation,.diskTyped=logic_and_left(typed),.remTyped=logic_and_right(typed),
    .diskCycle=logic_and_left(cycles),.remCycle=logic_and_left(logic_and_right(cycles)),
    .reverseEq=logic_and_right(logic_and_right(cycles)),
    .remImageEq=fol_align_conclusion(image,eq_value(J,set_union2(outside,seam))),
    .mapValid={logic_and_left(maps),logic_and_left(logic_and_right(maps)),logic_and_right(logic_and_right(maps))},
    .edgePreserved={diskEdge,logic_and_left(morph)},.nodePreserved={diskNode,logic_and_right(morph)}};
  return p;
}

PatchSide four_color_patch_side(const Patch *p,unsigned side){
  DefinitionState *s=p->s;
  Symbol map=p->diskMap,graph=p->diskGraph,word=p->diskWord,mapped=p->mapped;
  if(side){
    map=unary(four_color_patch_require(s,PATCH_REMAINDER_MAP),p->record);
    graph=unary(four_color_patch_require(s,PATCH_REMAINDER_INJECTION),p->record);
    word=unary(four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),p->record);
    mapped=unary(four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),p->record);
  }
  Symbol carrier=unary(require_map_darts(s),map),range=fun_image(unary(p->list,word));
  Theorem typed=side?p->remTyped:p->diskTyped;
  Theorem inj=fol_align_conclusion(logic_and_left(typed),fun_injective(graph));
  Theorem domain=fol_align_conclusion(logic_and_left(logic_and_right(typed)),eq_value(fun_domain(graph),carrier));
  Symbol op=side?require_map_node_perimeter(s):require_map_simple_edge_cycle(s);
  Theorem cycle=fol_rewrite(side?p->remCycle:p->diskCycle,opened(op,map,word));
  return (PatchSide){.map=map,.graph=graph,.word=word,.mapped=mapped,.carrier=carrier,
    .body=term(p->at,ctx_lift(graph),context.Bvar0),.range=range,.image=fun_image(graph),
    .injection=inj,.domain=domain,.cycle=cycle};
}

Theorem four_color_patch_image_member(const Patch *p,const PatchSide *side,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,at=term(p->at,side->graph,x);
  Theorem input=member_set(member,logic_eq_symmetry(side->domain),x);
  Theorem fun=logic_and_left(logic_weaken(g,side->injection));
  Theorem output=compose(bool_implications_conjoin(fun,input),fun_apply_range(side->graph,x));
  FolFold rawAt;
  fol_unfold_begin(&rawAt,p->at);
  output=fol_align_conclusion(output,set_in(at,side->image));
  fol_fold_end(&rawAt);
  return output;
}

Theorem four_color_patch_preimage(const Patch *p,const PatchSide *side,Symbol z,Theorem member,Symbol *x){
  Symbol g=get_thm(member)->x,h=side->graph,at=p->at;
  *x=term(at,fun_inverse(h),z);
  Theorem input=bool_implications_conjoin(logic_weaken(g,side->injection),member);
  FolFold raw;fol_unfold_begin(&raw,at);
  Theorem read=compose(input,fun_inverse_readback(h,z));
  read=fol_align_conclusion(read,both(set_in(*x,fun_domain(h)),eq_value(term(at,h,*x),z)));
  fol_fold_end(&raw);
  Theorem typed=member_set(logic_and_left(read),side->domain,*x);
  return bool_implications_conjoin(typed,logic_and_right(read));
}

static Theorem boundary_in_disk(const Patch *p){
  DefinitionState *s=p->s;PatchSide side=four_color_patch_side(p,0);
  Symbol H=p->diskImage,B=p->seam,z=set_subset_witness(B,H),g=both(p->g,set_in(z,B));
  Theorem laws=truth(g,four_color_finitary_fact(s,"patch-boundary-images",X,Y));
  Theorem image=logic_and_left(laws);
  Theorem member=member_set(logic_and_right(logic_assume(g)),image,z);
  Theorem exists=fol_rewrite(member,set_image_membership(z,side.range,side.body));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem evidence=fol_exists_eliminate(exists);
  Theorem in=subset_at(side.range,side.carrier,x,logic_and_left(side.cycle),logic_and_left(evidence));
  Theorem output=four_color_patch_image_member(p,&side,x,in);
  Theorem at=fol_align_conclusion(logic_and_right(evidence),eq_value(z,term(p->at,side.graph,x)));
  output=rewrite(output,logic_eq_argument(sets.In,logic_eq_symmetry(at),H,false));
  return set_subset_intro(B,H,logic_curry(output));
}

static Theorem outside_member(const Patch *p,Symbol x){
  Theorem access=set_select_membership(x,p->ambientCarrier,p->outsideBody);
  Theorem test=fol_evaluate(x,p->outsideBody);
  return proof_trans(access,proof_congruence(boolean.And,proof_refl(set_in(x,p->ambientCarrier)),test));
}

static Theorem cover(const Patch *p){
  Symbol H=p->diskImage,J=p->remImage,D=p->ambientCarrier,U=set_union2(H,J);
  Theorem typeH=logic_and_right(logic_and_right(p->diskTyped));
  Theorem typeJ=logic_and_right(logic_and_right(p->remTyped));
  Theorem up=compose(bool_implications_conjoin(typeH,typeJ),set_union_subset(H,J,D));
  Symbol x=set_subset_witness(D,U),g=both(p->g,set_in(x,D));
  Symbol inH=set_in(x,H),outH=neg(inH),left=both(g,inH),right=both(g,outH);
  Theorem cases=truth(g,proof_symm(bool_or_complement(inH)));
  Theorem a=logic_or_intro(logic_and_right(logic_assume(left)),set_in(x,J),false);
  Theorem data=bool_implications_conjoin(logic_extract(right,set_in(x,D)),logic_extract(right,outH));
  Theorem out=fol_rewrite_reverse(data,outside_member(p,x));
  Theorem j=logic_or_intro(out,set_in(x,p->seam),false);
  j=fol_rewrite_reverse(j,set_union2_membership(x,p->outside,p->seam));
  j=member_set(j,logic_eq_symmetry(p->remImageEq),x);
  Theorem b=logic_or_intro(j,inH,true);
  Theorem inside=fol_rewrite_reverse(logic_or_cases(cases,a,b),set_union2_membership(x,H,J));
  Theorem down=set_subset_intro(D,U,logic_curry(inside));
  return fol_rewrite(bool_implications_conjoin(up,down),set_extensionality(U,D));
}

static Theorem overlap(const Patch *p,Theorem boundarySubset){
  Symbol H=p->diskImage,J=p->remImage,B=p->seam,M=set_intersect2(H,J);
  Symbol x=set_subset_witness(M,B),g=both(p->g,set_in(x,M));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(g)),set_intersection_membership(x,H,J));
  Theorem a=logic_and_left(parts),b=member_set(logic_and_right(parts),p->remImageEq,x);
  b=fol_rewrite(b,set_union2_membership(x,p->outside,B));
  Symbol outside=set_in(x,p->outside),inside=set_in(x,B),bad=both(g,outside),good=both(g,inside);
  Theorem out=fol_rewrite(logic_and_right(logic_assume(bad)),outside_member(p,x));
  Theorem no=logic_contradiction(logic_weaken(bad,a),logic_and_right(out),inside);
  Theorem member=logic_or_cases(b,no,logic_and_right(logic_assume(good)));
  Theorem smaller=set_subset_intro(M,B,logic_curry(member));
  x=set_subset_witness(B,M);g=both(p->g,set_in(x,B));
  Theorem in=logic_and_right(logic_assume(g));
  a=subset_at(B,H,x,boundarySubset,in);
  b=fol_rewrite_reverse(logic_or_intro(in,set_in(x,p->outside),true),set_union2_membership(x,p->outside,B));
  b=member_set(b,logic_eq_symmetry(p->remImageEq),x);
  member=fol_rewrite_reverse(bool_implications_conjoin(a,b),set_intersection_membership(x,H,J));
  Theorem bigger=set_subset_intro(B,M,logic_curry(member));
  return fol_rewrite(bool_implications_conjoin(smaller,bigger),set_extensionality(M,B));
}

static Theorem mapped_boundary(DefinitionState *s,unsigned side,Symbol word,Symbol body){
  Symbol op=four_color_patch_require(s,side?PATCH_REMAINDER_IMAGE_BOUNDARY:PATCH_DISK_IMAGE_BOUNDARY);
  Theorem definition=opened(op,X,X);
  return proof_trans(definition,fol_equal(get_thm(definition)->f,term(require_list_map(s),word,body)));
}

static Theorem boundary_images(DefinitionState *s){
  (void)list_equation(s,"list-map-image",X,Y);
  Symbol at=require_graph_apply(s),image=require_function_image(s);
  FolOperator ops[]={{at,0,2},{require_list_map(s),2,2},{require_to_list(s),0,1}};
  FolFold folds[3];fol_operators_begin(folds,3,ops);
  Theorem results[2];
  for(unsigned side=0;side<2;++side){
    Symbol word=unary(four_color_patch_require(s,side?PATCH_REMAINDER_BOUNDARY:PATCH_DISK_BOUNDARY),X);
    Symbol graph=unary(four_color_patch_require(s,side?PATCH_REMAINDER_INJECTION:PATCH_DISK_INJECTION),X);
    Symbol body=term(at,ctx_lift(graph),context.Bvar0);
    Theorem equation=proof_diagonal_congruence(image,mapped_boundary(s,side,word,body));
    Theorem range=list_equation(s,"list-map-image",word,body);
    equation=proof_trans(equation,fol_equal(get_thm(equation)->f,get_thm(range)->out));
    results[side]=truth(boolean.True,eq_introduce(proof_trans(equation,range)));
  }
  Theorem result=logic_close(bool_implications_conjoin(results[0],results[1]));
  fol_operators_end(folds,3);
  return result;
}

static Theorem remainder_seam_image(const Patch *p){
  DefinitionState *s=p->s;Symbol rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol rem=unary(four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),X),reverse=unary(rev,p->mapped);
  Theorem range=fol_object_congruence(p->reverseEq,fun_image(context.Bvar0));
  range=fol_align_conclusion(range,eq_value(fun_image(rem),fun_image(reverse)));
  Theorem reverseRange=truth(p->g,four_color_finitary_fact(s,"patch-reverse-range",p->mapped,Y));
  PatchSide disk=four_color_patch_side(p,0);
  Theorem definition=mapped_boundary(s,0,disk.word,disk.body);
  Theorem valid=truth(p->g,list_truth(s,"list-map-valid",disk.word,disk.body));
  valid=fol_rewrite_reverse(valid,proof_diagonal_congruence(require_is_list(s),definition));
  Theorem normalized=apply(truth(p->g,list_truth(s,"to-list-identity",p->mapped,Y)),valid);
  normalized=fol_object_congruence(normalized,fun_image(context.Bvar0));
  return chain(chain(range,reverseRange),normalized);
}

static Theorem cross_image(const Patch *p,unsigned side,Symbol z,Theorem own,Theorem intersection){
  Symbol g=p->g,H=p->diskImage,J=p->remImage,M=set_intersect2(H,J);
  Symbol other=set_in(z,side?H:J),seam=set_in(z,p->seam);
  Symbol outside=both(g,other),inside=both(g,seam);
  Theorem ownMember=logic_weaken(outside,own),otherMember=logic_and_right(logic_assume(outside));
  Theorem bothImages=side?bool_implications_conjoin(otherMember,ownMember):
    bool_implications_conjoin(ownMember,otherMember);
  Theorem common=fol_rewrite_reverse(bothImages,set_intersection_membership(z,H,J));
  common=member_set(common,intersection,z);
  common=fol_align_conclusion(common,seam);
  Theorem back=member_set(logic_and_right(logic_assume(inside)),logic_eq_symmetry(intersection),z);
  back=fol_align_conclusion(back,set_in(z,M));
  Theorem parts=fol_rewrite(back,set_intersection_membership(z,H,J));
  Theorem converse=fol_align_conclusion(side?logic_and_left(parts):logic_and_right(parts),other);
  return logic_equivalence(logic_curry(common),logic_curry(converse));
}

static Theorem seam_member(const Patch *p,unsigned side,Theorem member){
  DefinitionState *s=p->s;Symbol g=p->g,x=Y;
  PatchSide a=four_color_patch_side(p,side);
  Symbol z=term(p->at,a.graph,x),rangeImage=set_image(a.range,a.body);
  Theorem own=four_color_patch_image_member(p,&a,x,member);
  Theorem coverage=apply(truth(g,four_color_finitary_fact(s,"patch-cover-overlap",X,Y)),p->valid);
  Theorem isSeam=cross_image(p,side,z,own,logic_and_right(coverage));
  Theorem images=truth(g,four_color_finitary_fact(s,"patch-boundary-images",X,Y));
  Theorem range=side?chain(logic_eq_symmetry(remainder_seam_image(p)),logic_and_right(images)):logic_and_left(images);
  range=fol_align_conclusion(range,eq_value(p->seam,rangeImage));
  Theorem moved=logic_eq_argument(sets.In,range,z,true);
  isSeam=chain(isSeam,moved);

  Theorem dom=logic_eq_symmetry(a.domain);
  Theorem subset=fol_object_congruence(dom,set_subset(ctx_lift(a.range),context.Bvar0));
  subset=rewrite(logic_and_left(a.cycle),subset);
  Theorem in=member_set(member,dom,x);
  Theorem data=bool_implications_conjoin(a.injection,bool_implications_conjoin(subset,in));
  Theorem membership=compose(data,fun_injective_image_membership(a.graph,a.range,x));
  FolFold raw;
  fol_unfold_begin(&raw,p->at);
  membership=fol_align_conclusion(membership,eq_value(set_in(z,rangeImage),set_in(x,a.range)));
  fol_fold_end(&raw);
  return chain(isSeam,membership);
}

typedef struct {
  PatchSide side;
  Symbol word,len,perm;
  Theorem normalizedLength,mappedLength,mappedFixed,cycle,definition;
} Boundary;

static Boundary boundary_data(const Patch *p,unsigned side){
  DefinitionState *s=p->s;Symbol g=p->g;
  Boundary b={.side=four_color_patch_side(p,side)};
  b.word=unary(p->list,b.side.word);b.len=unary(p->len,b.word);
  b.perm=unary(side?require_map_node(s):require_map_edge(s),b.side.map);
  b.cycle=logic_and_right(logic_and_right(b.side.cycle));
  b.normalizedLength=truth(g,list_truth(s,"list-length-normalized",b.side.word,Y));
  return b;
}

static Boundary mapped_data(const Patch *p,unsigned side){
  DefinitionState *s=p->s;Symbol g=p->g;
  Boundary b=boundary_data(p,side);
  b.definition=mapped_boundary(s,side,b.side.word,b.side.body);
  Theorem valid=truth(g,list_truth(s,"list-map-valid",b.side.word,b.side.body));
  valid=fol_rewrite_reverse(valid,proof_diagonal_congruence(require_is_list(s),b.definition));
  b.mappedFixed=apply(truth(g,list_truth(s,"to-list-identity",b.side.mapped,Y)),valid);
  Theorem mappedLength=truth(g,list_truth(s,"list-map-length",b.side.word,b.side.body));
  Theorem mapped=truth(g,eq_introduce(proof_diagonal_congruence(p->len,b.definition)));
  b.mappedLength=chain(chain(mapped,mappedLength),logic_eq_symmetry(b.normalizedLength));
  return b;
}

static Symbol cycle_successor(DefinitionState *s,Symbol n,Symbol i){
  Symbol next=unary(require_natural_successor(s),i);
  return ite(eq_value(next,n),boolean.False,next);
}

static Theorem change_entry(Symbol op,Symbol graph,Theorem index,Symbol a,Symbol b){
  Theorem moved=fol_object_congruence(index,term(op,ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(moved,eq_value(term(op,graph,a),term(op,graph,b)));
}

static Theorem cyclic_bound(const Patch *p,const Boundary *b,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem bound=apply(truth(g,list_truth(p->s,"list-cyclic-index",b->word,i)),member);
  return fol_align_conclusion(bound,set_in(cycle_successor(p->s,b->len,i),b->len));
}

static Theorem boundary_step(const Patch *p,const Boundary *b,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x,at=p->at,x=term(at,b->word,i),j=cycle_successor(p->s,b->len,i);
  Theorem next=apply(fol_all_eliminate(logic_weaken(g,b->cycle),i),member);
  return fol_align_conclusion(next,eq_value(term(at,b->perm,x),term(at,b->word,j)));
}

static Theorem mapped_entry(const Patch *p,const Boundary *b,Symbol i,Theorem member){
  DefinitionState *s=p->s;Symbol g=get_thm(member)->x,at=p->at,x=term(at,b->word,i);
  Theorem input=member_set(member,b->normalizedLength,i);
  Theorem law=list_truth(s,"list-map-value",pair(b->side.word,i),b->side.body);
  Theorem value=apply(truth(g,law),input);
  Theorem definition=proof_congruence(at,b->definition,proof_refl(i));
  Theorem result=chain(truth(g,eq_introduce(definition)),value);
  result=chain(result,truth(g,eq_introduce(fol_value(x,b->side.body))));
  return fol_align_conclusion(result,eq_value(term(at,b->side.mapped,i),term(at,b->side.graph,x)));
}

static Theorem reverse_position(const Patch *p,Symbol n,Symbol i,Theorem length,Symbol oldN){
  Symbol reverse=require_color_reverse_index(p->s);
  Theorem r=fol_object_congruence(length,term(reverse,context.Bvar0,ctx_lift(i)));
  return fol_align_conclusion(r,eq_value(term(reverse,oldN,i),term(reverse,n,i)));
}

/* Equal mapped words give the same ambient dart at opposite positions. */
static Theorem read_seam(const Patch *p,const Boundary *disk,const Boundary *rem,Symbol i,
                         Theorem member,Theorem reflectedPosition,Symbol j,Theorem imageLength){
  DefinitionState *s=p->s;Symbol g=p->g,rev=four_color_patch_require(s,PATCH_REVERSE_LIST),
    at=p->at,reverse=require_color_reverse_index(s),md=disk->side.mapped,mr=rem->side.mapped,
    old=unary(p->list,md),oldN=unary(p->len,old),rr=unary(rev,md);
  Theorem input=member_set(member,logic_eq_symmetry(imageLength),i);
  Theorem row=apply(truth(g,four_color_finitary_fact(s,"patch-reverse-value",md,i)),input);
  Theorem equal=fol_object_congruence(p->reverseEq,term(at,context.Bvar0,ctx_lift(i)));
  equal=fol_align_conclusion(equal,eq_value(term(at,mr,i),term(at,rr,i)));
  Symbol first=term(reverse,oldN,i);
  Theorem index=chain(reverse_position(p,disk->len,i,imageLength,oldN),reflectedPosition);
  Theorem atIndex=change_entry(at,old,index,first,j);
  Theorem word=fol_object_congruence(disk->mappedFixed,term(at,context.Bvar0,ctx_lift(j)));
  word=fol_align_conclusion(word,eq_value(term(at,old,j),term(at,md,j)));
  return chain(chain(chain(equal,row),atIndex),word);
}

static Theorem mapped_normalized_length(const Patch *p,const Boundary *disk){
  return chain(truth(p->g,list_truth(p->s,"list-length-normalized",disk->side.mapped,Y)),disk->mappedLength);
}

static Theorem remainder_length(const Patch *p,const Boundary *disk,const Boundary *rem,Theorem imageLength){
  DefinitionState *s=p->s;
  Symbol md=disk->side.mapped,mr=rem->side.mapped,rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Theorem shape=truth(p->g,four_color_finitary_fact(s,"patch-reverse-shape",md,Y));
  Theorem len=fol_object_congruence(p->reverseEq,unary(p->len,context.Bvar0));
  len=fol_align_conclusion(len,eq_value(unary(p->len,mr),unary(p->len,unary(rev,md))));
  return fol_align_conclusion(chain(chain(chain(logic_eq_symmetry(rem->mappedLength),len),
    logic_and_right(shape)),imageLength),eq_value(rem->len,disk->len));
}

static Theorem seam_step(const Patch *p,Theorem iIn){
  DefinitionState *s=p->s;Symbol g=p->g,at=p->at,reverse=require_color_reverse_index(s);
  Boundary disk=mapped_data(p,0),rem=mapped_data(p,1);
  Symbol n=disk.len,i=Y,si=cycle_successor(s,n,i),j=term(reverse,n,si),sj=cycle_successor(s,n,j);
  Symbol md=disk.side.mapped,mdLen=unary(p->len,unary(p->list,md));
  Theorem imageLength=mapped_normalized_length(p,&disk);
  imageLength=fol_align_conclusion(imageLength,eq_value(mdLen,n));
  Theorem remLength=remainder_length(p,&disk,&rem,imageLength);

  Theorem siIn=cyclic_bound(p,&disk,i,iIn);
  Theorem natural=truth(g,list_truth(s,"list-length-natural",disk.word,Y));
  Theorem indexLaw=four_color_finitary_fact(s,"color-reverse-index-bound",n,si);
  Theorem jIn=logic_and_right(apply(truth(g,indexLaw),bool_implications_conjoin(natural,siIn)));
  jIn=fol_align_conclusion(jIn,set_in(j,n));
  Theorem sjIn=cyclic_bound(p,&disk,j,jIn);
  Theorem jRem=member_set(jIn,logic_eq_symmetry(remLength),j);
  Theorem sjRem=member_set(sjIn,logic_eq_symmetry(remLength),sj);

  Theorem invol=truth(g,four_color_finitary_fact(s,"ring-reverse-index-involution",n,si));
  Theorem reverseJ=apply(invol,bool_implications_conjoin(natural,siIn));
  reverseJ=fol_align_conclusion(reverseJ,eq_value(term(reverse,n,j),si));
  invol=truth(g,four_color_finitary_fact(s,"ring-reverse-index-involution",n,i));
  Theorem reverseI=apply(invol,bool_implications_conjoin(natural,iIn));
  Theorem cyclic=apply(truth(g,four_color_finitary_fact(s,"ring-reverse-cyclic-index",disk.word,i)),iIn);
  cyclic=fol_align_conclusion(cyclic,eq_value(sj,term(reverse,n,i)));
  Theorem reverseSJ=fol_object_congruence(cyclic,term(reverse,ctx_lift(n),context.Bvar0));
  reverseSJ=chain(reverseSJ,reverseI);
  Theorem edges=read_seam(p,&disk,&rem,j,jIn,reverseJ,si,imageLength);
  Theorem nodes=read_seam(p,&disk,&rem,sj,sjIn,reverseSJ,i,imageLength);

  Symbol x=term(at,disk.word,i),y=term(at,rem.word,j);
  Symbol fx=term(at,disk.perm,x),fy=term(at,rem.perm,y);
  Symbol nd=term(at,disk.word,si),nr=term(at,rem.word,sj),
    sjAtRem=cycle_successor(s,rem.len,j);
  Theorem e=boundary_step(p,&disk,i,iIn),node=boundary_step(p,&rem,j,jRem);
  Symbol next=unary(require_natural_successor(s),j);
  Symbol adjust=ite(eq_value(ctx_lift(next),context.Bvar0),boolean.False,ctx_lift(next));
  Theorem stepEq=fol_object_congruence(remLength,adjust);
  node=chain(node,change_entry(at,rem.word,stepEq,sjAtRem,sj));
  Theorem eAt=change_entry(at,disk.side.graph,e,fx,nd);
  Theorem nAt=change_entry(at,rem.side.graph,node,fy,nr);
  Theorem a=chain(eAt,logic_eq_symmetry(mapped_entry(p,&disk,si,siIn)));
  a=chain(chain(a,logic_eq_symmetry(edges)),mapped_entry(p,&rem,j,jRem));
  Theorem b=logic_eq_symmetry(mapped_entry(p,&disk,i,iIn));
  b=chain(chain(chain(b,logic_eq_symmetry(nodes)),mapped_entry(p,&rem,sj,sjRem)),logic_eq_symmetry(nAt));
  Theorem valid=truth(g,list_truth(s,"to-list-valid",rem.side.word,Y));
  Theorem onRing=list_index_range(s,rem.word,j,valid,jRem);
  Theorem typed=subset_at(rem.side.range,rem.side.carrier,y,logic_and_left(rem.side.cycle),onRing);
  return bool_implications_conjoin(typed,bool_implications_conjoin(a,b));
}

static Permutation map_permutation(const Patch *p,Symbol map,unsigned field){
  DefinitionState *s=p->s;Symbol perm=require_permutation_on(s),dart=require_map_darts(s);
  Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  Permutation value={.graph=unary(selectors[field],map),.carrier=unary(dart,map)};
  Theorem law=truth(p->g,four_color_finitary_fact(s,"map-permutations",map,Y));
  Theorem proof=logic_and_right(law);
  for(unsigned i=0;i<field;++i)proof=logic_and_right(proof);
  if(field<2)proof=logic_and_left(proof);
  proof=fol_rewrite(proof,opened(perm,value.carrier,value.graph));
  value.injective=fol_align_conclusion(logic_and_left(proof),fun_injective(value.graph));
  value.domain=fol_align_conclusion(logic_and_left(logic_and_right(proof)),
    eq_value(fun_domain(value.graph),value.carrier));
  value.image=fol_align_conclusion(logic_and_right(logic_and_right(proof)),
    eq_value(fun_image(value.graph),value.carrier));
  return value;
}

Theorem four_color_patch_cancel_values(const Patch *p,Symbol graph,Theorem injective,Theorem domain,
                            Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem equals){
  Symbol g=get_thm(equals)->x;
  Theorem intoDomain=logic_eq_symmetry(domain);
  Theorem first=member_set(xIn,intoDomain,x),second=member_set(yIn,intoDomain,y);
  Theorem typed=bool_implications_conjoin(first,second);
  Theorem known=bool_implications_conjoin(logic_weaken(g,injective),bool_implications_conjoin(typed,equals));
  FolFold raw;
  fol_unfold_begin(&raw,p->at);
  Theorem result=compose(known,fun_injective_values(graph,x,y));
  fol_fold_end(&raw);
  return fol_align_conclusion(result,eq_value(x,y));
}

static Theorem boundary_index(const Patch *p,const Boundary *b,Symbol value,Theorem member,Symbol *i){
  Theorem located=list_range_witness(p->s,b->side.word,value,member,i);
  Theorem index=member_set(logic_and_left(located),logic_eq_symmetry(b->normalizedLength),*i);
  Theorem equation=fol_align_conclusion(logic_and_right(located),eq_value(value,term(p->at,b->word,*i)));
  return bool_implications_conjoin(index,equation);
}

static Theorem boundary_value(const Patch *p,const Boundary *b,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem valid=truth(g,list_truth(p->s,"to-list-valid",b->side.word,Y));
  return fol_align_conclusion(list_index_range(p->s,b->word,i,valid,member),
    set_in(term(p->at,b->word,i),b->side.range));
}

static Theorem boundary_lengths(const Patch *p){
  Boundary disk=mapped_data(p,PATCH_DISK_SIDE),rem=mapped_data(p,PATCH_REMAINDER_SIDE);
  Theorem length=remainder_length(p,&disk,&rem,mapped_normalized_length(p,&disk));
  return chain(chain(logic_eq_symmetry(rem.normalizedLength),length),disk.normalizedLength);
}

static Theorem boundary_match(const Patch *p,Theorem index){
  DefinitionState *s=p->s;
  Symbol g=p->g,i=Y,at=p->at,rev=require_color_reverse_index(s);
  Boundary disk=mapped_data(p,PATCH_DISK_SIDE),rem=mapped_data(p,PATCH_REMAINDER_SIDE);
  Symbol n=disk.len,j=term(rev,n,i),x=term(at,disk.word,j),y=term(at,rem.word,i);
  Theorem mappedLength=mapped_normalized_length(p,&disk);
  Theorem sameLength=remainder_length(p,&disk,&rem,mappedLength);
  Theorem inDisk=member_set(index,sameLength,i);
  Theorem natural=truth(g,list_truth(s,"list-length-natural",disk.word,Y));
  Theorem bound=four_color_finitary_fact(s,"color-reverse-index-bound",n,i);
  Theorem opposite=logic_and_right(apply(truth(g,bound),bool_implications_conjoin(natural,inDisk)));
  opposite=fol_align_conclusion(opposite,set_in(j,n));
  Theorem same=read_seam(p,&disk,&rem,i,inDisk,truth(g,eq_introduce(proof_refl(j))),j,mappedLength);
  same=chain(chain(logic_eq_symmetry(mapped_entry(p,&disk,j,opposite)),logic_eq_symmetry(same)),
    mapped_entry(p,&rem,i,index));
  Theorem xd=subset_at(disk.side.range,disk.side.carrier,x,logic_and_left(disk.side.cycle),
    boundary_value(p,&disk,j,opposite));
  Theorem yr=subset_at(rem.side.range,rem.side.carrier,y,logic_and_left(rem.side.cycle),
    boundary_value(p,&rem,i,index));
  return bool_implications_conjoin(opposite,bool_implications_conjoin(bool_implications_conjoin(xd,yr),same));
}

static Theorem disk_edge_boundary(const Patch *p,Theorem xIn){
  DefinitionState *s=p->s;Boundary disk=boundary_data(p,0);
  Symbol at=p->at,x=Y,e=disk.perm,ex=term(at,e,x),range=disk.side.range;
  Symbol on=set_in(x,range),nextOn=set_in(ex,range),g=both(p->g,on);
  Symbol i;
  Theorem found=boundary_index(p,&disk,x,logic_and_right(logic_assume(g)),&i);
  Theorem iIn=logic_and_left(found),first=logic_and_right(found);
  Symbol entry=term(at,disk.word,i),si=cycle_successor(s,disk.len,i);
  Theorem step=chain(change_entry(at,e,first,x,entry),boundary_step(p,&disk,i,iIn));
  Theorem siIn=cyclic_bound(p,&disk,i,iIn);
  Theorem next=boundary_value(p,&disk,si,siIn);
  Theorem forward=rewrite(next,logic_eq_argument(sets.In,logic_eq_symmetry(step),range,false));

  g=both(p->g,nextOn);
  found=boundary_index(p,&disk,ex,logic_and_right(logic_assume(g)),&i);
  iIn=logic_and_left(found);
  Symbol reverse=require_color_reverse_index(s),ri=term(reverse,disk.len,i);
  Symbol j=term(reverse,disk.len,cycle_successor(s,disk.len,ri)),sj=cycle_successor(s,disk.len,j);
  Theorem law=four_color_finitary_fact(s,"ring-cyclic-inverse",disk.word,i);
  Theorem before=apply(truth(g,law),iIn);
  Theorem jIn=logic_and_left(before),follows=logic_and_left(logic_and_right(before));
  follows=fol_align_conclusion(follows,eq_value(sj,i));
  Symbol prev=term(at,disk.word,j);
  step=chain(boundary_step(p,&disk,j,jIn),change_entry(at,disk.word,follows,sj,i));
  Theorem same=chain(step,logic_eq_symmetry(logic_and_right(found)));
  Theorem in=boundary_value(p,&disk,j,jIn);
  Theorem typed=subset_at(range,disk.side.carrier,prev,logic_and_left(disk.side.cycle),in);
  Permutation edge=map_permutation(p,disk.side.map,EDGE_FIELD);
  Theorem cancel=four_color_patch_cancel_values(p,e,edge.injective,edge.domain,prev,x,typed,logic_weaken(g,xIn),same);
  Theorem backward=rewrite(in,logic_eq_argument(sets.In,cancel,range,false));
  forward=fol_align_conclusion(forward,nextOn);
  backward=fol_align_conclusion(backward,on);
  return logic_equivalence(logic_curry(backward),logic_curry(forward));
}

Theorem four_color_patch_permutation_value(const Patch *p,const Permutation *perm,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,value=term(p->at,perm->graph,x);
  Theorem domain=member_set(member,logic_eq_symmetry(perm->domain),x);
  Theorem fn=logic_and_left(logic_weaken(g,perm->injective));
  Theorem result=compose(bool_implications_conjoin(fn,domain),fun_apply_range(perm->graph,x));
  FolFold raw;
  fol_unfold_begin(&raw,p->at);
  result=fol_align_conclusion(result,set_in(value,fun_image(perm->graph)));
  fol_fold_end(&raw);
  return member_set(result,perm->image,value);
}

static Theorem graph_equality(const Patch *p,Symbol graph,Theorem inj,Theorem domain,
                              Symbol x,Symbol y,Theorem xIn,Theorem yIn){
  Symbol g=get_thm(xIn)->x,a=eq_value(term(p->at,graph,x),term(p->at,graph,y)),b=eq_value(x,y);
  Symbol first=both(g,a),second=both(g,b);
  Theorem forward=four_color_patch_cancel_values(p,graph,inj,domain,x,y,logic_weaken(first,xIn),
    logic_weaken(first,yIn),logic_and_right(logic_assume(first)));
  Theorem backward=change_entry(p->at,graph,logic_and_right(logic_assume(second)),x,y);
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}

Theorem four_color_patch_fact(const Patch *p,const char *name,Symbol x,Theorem additional){
  Symbol g=get_thm(additional)->x;
  Theorem law=four_color_finitary_fact(p->s,name,p->record,x);
  return apply(truth(g,law),bool_implications_conjoin(logic_weaken(g,p->valid),additional));
}

static Theorem seam_on_boundary(const Patch *p,const Boundary *disk,const Boundary *rem,
                                const Permutation *node,Symbol x,Symbol y,Theorem yIn,Theorem on){
  DefinitionState *s=p->s;Symbol g=get_thm(on)->x,at=p->at,hd=disk->side.graph,hr=rem->side.graph;
  Symbol i;
  Theorem found=boundary_index(p,disk,x,on,&i);
  Symbol j=term(require_color_reverse_index(s),disk->len,cycle_successor(s,disk->len,i));
  Symbol x0=term(at,disk->word,i),y0=term(at,rem->word,j);
  Theorem a=four_color_patch_fact(p,"patch-seam-step",i,logic_and_left(found));
  Theorem y0In=logic_and_left(a),steps=logic_and_right(a);
  Theorem xEq=logic_and_right(found);
  Theorem xEdge=change_entry(at,disk->perm,xEq,x,x0);
  Symbol ex=term(at,disk->perm,x),ex0=term(at,disk->perm,x0),hy=term(at,hr,y);
  Theorem diskEdge=chain(change_entry(at,hd,xEdge,ex,ex0),logic_and_left(steps));
  Theorem first=logic_eq_argument(equality_axioms.Eq,diskEdge,hy,false);
  Theorem edgeSimplified=graph_equality(p,hr,rem->side.injection,rem->side.domain,y0,y,y0In,logic_weaken(g,yIn));
  first=chain(first,edgeSimplified);

  Symbol ny=term(at,node->graph,y),ny0=term(at,node->graph,y0),hny=term(at,hr,ny);
  Theorem diskNode=chain(change_entry(at,hd,xEq,x,x0),logic_and_right(steps));
  Theorem second=logic_eq_argument(equality_axioms.Eq,diskNode,hny,false);
  Theorem nodeImage=graph_equality(p,hr,rem->side.injection,rem->side.domain,ny0,ny,
    four_color_patch_permutation_value(p,node,y0,y0In),four_color_patch_permutation_value(p,node,y,logic_weaken(g,yIn)));
  Theorem nodes=graph_equality(p,node->graph,node->injective,node->domain,y0,y,y0In,logic_weaken(g,yIn));
  second=chain(chain(second,nodeImage),nodes);
  return chain(first,logic_eq_symmetry(second));
}

static Theorem negate_eq(Theorem equality){
  return logic_eq_congruence(boolean.Not,equality,equality);
}

static Theorem seam_off_boundary(const Patch *p,const Boundary *disk,const Boundary *rem,
                                 const Permutation *node,Symbol x,Symbol y,Theorem xIn,Theorem yIn,
                                 Theorem off,Symbol first,Symbol second){
  Symbol g=get_thm(off)->x,at=p->at;
  Symbol ex=term(at,disk->perm,x),ny=term(at,node->graph,y);
  Theorem oldTyped=logic_weaken(g,xIn),newTyped=logic_weaken(g,yIn);
  Theorem same=four_color_patch_fact(p,"patch-disk-edge-boundary",x,oldTyped);
  Theorem out= rewrite(off,negate_eq(logic_eq_symmetry(same)));
  Permutation edge=map_permutation(p,disk->side.map,EDGE_FIELD);
  Theorem exIn=four_color_patch_permutation_value(p,&edge,x,oldTyped);
  Theorem nyIn=four_color_patch_permutation_value(p,node,y,newTyped);
  Theorem absent[2],present[2];
  absent[0]=rewrite(out,negate_eq(logic_eq_symmetry(four_color_patch_fact(p,"patch-disk-seam",ex,exIn))));
  absent[1]=rewrite(off,negate_eq(logic_eq_symmetry(four_color_patch_fact(p,"patch-disk-seam",x,oldTyped))));
  present[0]=four_color_patch_image_member(p,&rem->side,y,newTyped);
  present[1]=four_color_patch_image_member(p,&rem->side,ny,nyIn);
  Symbol compare[]={first,second};
  Theorem directions[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=both(g,compare[i]);
    Theorem equality=logic_and_right(logic_assume(local));
    Theorem member=logic_eq_argument(sets.In,logic_eq_symmetry(equality),p->remImage,false);
    member=rewrite(logic_weaken(local,present[i]),member);
    Theorem denied=fol_align_conclusion(logic_weaken(local,absent[i]),neg(get_thm(member)->y));
    Theorem contradiction=logic_contradiction(member,denied,compare[1-i]);
    directions[i]=logic_curry(contradiction);
  }
  return logic_equivalence(directions[0],directions[1]);
}

static Theorem patch_seam(const Patch *p,Theorem typed){
  Symbol g=p->g,x=p0(Y),y=p1(Y),at=p->at;
  Boundary disk=boundary_data(p,0),rem=boundary_data(p,1);
  Symbol ex=term(at,disk.perm,x),ny=term(at,rem.perm,y);
  Symbol left=eq_value(term(at,disk.side.graph,ex),term(at,rem.side.graph,y));
  Symbol right=eq_value(term(at,disk.side.graph,x),term(at,rem.side.graph,ny));
  Symbol member=set_in(x,disk.side.range),hit=both(g,member),miss=both(g,neg(member));
  Permutation node=map_permutation(p,rem.side.map,NODE_FIELD);
  Theorem first=seam_on_boundary(p,&disk,&rem,&node,x,y,logic_and_right(typed),
    logic_and_right(logic_assume(hit)));
  Theorem second=seam_off_boundary(p,&disk,&rem,&node,x,y,logic_and_left(typed),logic_and_right(typed),
    logic_and_right(logic_assume(miss)),left,right);
  Symbol conclusion=eq_value(left,right);
  Theorem cases=truth(g,proof_symm(bool_or_complement(member)));
  return logic_or_cases(cases,fol_align_conclusion(first,conclusion),fol_align_conclusion(second,conclusion));
}

MapStructure four_color_patch_map(const Patch *p,Symbol map,unsigned role){
  return (MapStructure){.map=map,.valid=p->mapValid[role],
    .edge=map_permutation(p,map,EDGE_FIELD),.node=map_permutation(p,map,NODE_FIELD),
    .face=map_permutation(p,map,FACE_FIELD)};
}

static Symbol inverse_edge(const Patch *p,const MapStructure *m,Symbol x){
  return term(p->at,fun_inverse(m->edge.graph),x);
}

static Theorem inverse_read(const Patch *p,const MapStructure *m,Symbol x,Theorem typed){
  Symbol g=get_thm(typed)->x,edge=m->edge.graph,z=inverse_edge(p,m,x);
  Theorem range=member_set(typed,logic_eq_symmetry(m->edge.image),x);
  Theorem known=bool_implications_conjoin(logic_weaken(g,m->edge.injective),range);
  FolFold raw;
  fol_unfold_begin(&raw,p->at);
  Theorem info=compose(known,fun_inverse_readback(edge,x));
  info=fol_align_conclusion(info,both(set_in(z,fun_domain(edge)),eq_value(term(p->at,edge,z),x)));
  fol_fold_end(&raw);
  Theorem member=member_set(logic_and_left(info),m->edge.domain,z);
  return bool_implications_conjoin(member,logic_and_right(info));
}

static Theorem node_face_law(const Patch *p,const MapStructure *m,Symbol x,Theorem typed){
  Symbol g=get_thm(typed)->x;
  Theorem law=four_color_finitary_fact(p->s,"map-node-face-inverse-edge",m->map,x);
  Theorem at=apply(truth(g,law),bool_implications_conjoin(logic_weaken(g,m->valid),typed));
  Symbol f=term(p->at,m->face.graph,x);
  return fol_align_conclusion(at,eq_value(term(p->at,m->node.graph,f),inverse_edge(p,m,x)));
}

Theorem four_color_patch_into_ambient(const Patch *p,const PatchSide *side,unsigned kind,Symbol x,Theorem typed){
  Symbol target=term(p->at,side->graph,x);
  Theorem info=kind?p->remTyped:p->diskTyped;
  Theorem subset=logic_and_right(logic_and_right(info));
  return subset_at(side->image,p->ambientCarrier,target,subset,four_color_patch_image_member(p,side,x,typed));
}

/* Inverse edge commutation follows from a preserved forward edge at its
 * source inverse. Only the disk uses the explicit outside-boundary premise. */
static Theorem inverse_edge_transport(const Patch *p,const PatchSide *side,const MapStructure *m,
    const MapStructure *ambient,unsigned kind,Symbol x,Theorem typed,Theorem outside){
  Symbol g=get_thm(typed)->x,at=p->at,z=inverse_edge(p,m,x),left=term(at,side->graph,z),
    hx=term(at,side->graph,x),ez=term(at,m->edge.graph,z);
  Theorem origin=inverse_read(p,m,x,typed),in=logic_and_left(origin),same=logic_and_right(origin);
  Theorem input=in;
  if(!kind){
    Theorem cycle=four_color_patch_fact(p,"patch-disk-edge-boundary",z,in);
    Theorem moved=logic_eq_argument(sets.In,same,side->range,false);
    Theorem region=chain(logic_eq_symmetry(moved),cycle);
    input=bool_implications_conjoin(in,rewrite(outside,negate_eq(region)));
  }
  Theorem commute=apply(fol_all_eliminate(logic_weaken(g,p->edgePreserved[kind]),z),input);
  commute=chain(logic_eq_symmetry(commute),change_entry(at,side->graph,same,ez,x));
  Theorem point=four_color_patch_into_ambient(p,side,kind,z,in);
  Theorem domain=member_set(point,logic_eq_symmetry(ambient->edge.domain),left);
  Symbol edge=ambient->edge.graph,inv=fun_inverse(edge),value=term(at,edge,left);
  Theorem evidence=bool_implications_conjoin(logic_weaken(g,ambient->edge.injective),domain);
  FolFold raw;
  fol_unfold_begin(&raw,at);
  Theorem canceled=compose(evidence,fun_inverse_value(edge,left));
  canceled=fol_align_conclusion(canceled,eq_value(term(at,inv,value),left));
  fol_fold_end(&raw);
  Theorem atTarget=change_entry(at,inv,logic_eq_symmetry(commute),hx,value);
  return logic_eq_symmetry(chain(atTarget,canceled));
}

static Theorem preserved_node_of_face(const Patch *p,const PatchSide *side,const MapStructure *m,
    unsigned kind,Symbol x,Theorem typed,Theorem outside){
  Symbol g=get_thm(typed)->x,at=p->at,fx=term(at,m->face.graph,x);
  Theorem fIn=four_color_patch_permutation_value(p,&m->face,x,typed);
  Theorem args=kind?bool_implications_conjoin(fIn,outside):fIn;
  Theorem node=apply(fol_all_eliminate(logic_weaken(g,p->nodePreserved[kind]),fx),args);
  Symbol nfx=term(at,m->node.graph,fx);
  Theorem same=change_entry(at,side->graph,node_face_law(p,m,x,typed),nfx,inverse_edge(p,m,x));
  return chain(logic_eq_symmetry(node),same);
}

static Theorem face_off_boundary(const Patch *p,unsigned kind,Theorem args){
  Symbol at=p->at,x=Y;
  Theorem typed=logic_and_left(args),outside=logic_and_right(args);
  PatchSide side=four_color_patch_side(p,kind);
  MapStructure m=four_color_patch_map(p,side.map,kind+1);
  MapStructure ambient=four_color_patch_map(p,p->ambientMap,0);
  Symbol f=term(at,m.face.graph,x),hx=term(at,side.graph,x);
  Symbol a=term(at,side.graph,f),b=term(at,ambient.face.graph,hx);
  Theorem hxIn=four_color_patch_into_ambient(p,&side,kind,x,typed);
  Theorem read=preserved_node_of_face(p,&side,&m,kind,x,typed,outside);
  read=chain(read,inverse_edge_transport(p,&side,&m,&ambient,kind,x,typed,outside));
  Theorem same=chain(read,logic_eq_symmetry(node_face_law(p,&ambient,hx,hxIn)));
  Theorem source=four_color_patch_into_ambient(p,&side,kind,f,four_color_patch_permutation_value(p,&m.face,x,typed));
  Theorem target=four_color_patch_permutation_value(p,&ambient.face,hx,hxIn);
  return four_color_patch_cancel_values(p,ambient.node.graph,ambient.node.injective,ambient.node.domain,a,b,source,target,same);
}

static Theorem mixed_face(const Patch *p,Theorem args){
  Symbol at=p->at,x=p0(Y),y=p1(Y);
  Theorem xIn=logic_and_left(args),yIn=logic_and_right(args);
  PatchSide disk=four_color_patch_side(p,0),rem=four_color_patch_side(p,1);
  MapStructure d=four_color_patch_map(p,disk.map,1),r=four_color_patch_map(p,rem.map,2),
    ambient=four_color_patch_map(p,p->ambientMap,0);
  Symbol dx=term(at,d.face.graph,x),ry=term(at,r.face.graph,y),hy=term(at,rem.graph,y);
  Symbol a=term(at,disk.graph,dx),b=term(at,ambient.face.graph,hy);
  Theorem hyIn=four_color_patch_into_ambient(p,&rem,1,y,yIn);
  Theorem lower=four_color_patch_into_ambient(p,&disk,0,dx,four_color_patch_permutation_value(p,&d.face,x,xIn));
  Theorem upper=four_color_patch_permutation_value(p,&ambient.face,hy,hyIn);
  Theorem cancel=graph_equality(p,ambient.node.graph,ambient.node.injective,ambient.node.domain,a,b,lower,upper);
  Theorem left=preserved_node_of_face(p,&disk,&d,0,x,xIn,0);
  Theorem right=node_face_law(p,&ambient,hy,hyIn);
  right=chain(right,logic_eq_symmetry(inverse_edge_transport(p,&rem,&r,&ambient,1,y,yIn,0)));
  Symbol nry=term(at,r.node.graph,ry);
  Theorem local=change_entry(at,rem.graph,logic_eq_symmetry(node_face_law(p,&r,y,yIn)),
    inverse_edge(p,&r,y),nry);
  right=chain(right,local);
  Theorem compared=logic_eq_congruence(equality_axioms.Eq,left,right);
  Theorem first=chain(logic_eq_symmetry(cancel),compared);
  Symbol z=inverse_edge(p,&d,x),ez=term(at,d.edge.graph,z);
  Theorem back=inverse_read(p,&d,x,xIn),ryIn=four_color_patch_permutation_value(p,&r.face,y,yIn);
  Theorem seam=four_color_patch_fact(p,"patch-seam",pair(z,ry),bool_implications_conjoin(logic_and_left(back),ryIn));
  Theorem hEq=change_entry(at,disk.graph,logic_and_right(back),ez,x);
  Theorem changed=logic_eq_argument(equality_axioms.Eq,hEq,term(at,rem.graph,ry),false);
  return chain(chain(first,logic_eq_symmetry(seam)),changed);
}

static Theorem disk_face_simple(const Patch *p,Theorem args){
  DefinitionState *s=p->s;Boundary disk=boundary_data(p,0);
  Symbol g=p->g,at=p->at,x=p0(Y),y=p1(Y),map=disk.side.map,darts=disk.side.carrier;
  Symbol face=unary(require_map_face(s),map),orbit=require_map_face_orbit(s);
  Theorem properties=truth(g,four_color_finitary_fact(s,"map-permutations",map,Y));
  Theorem facePerm=logic_and_right(logic_and_right(logic_and_right(properties)));
  Theorem member=logic_and_right(logic_and_right(args));
  Theorem defX=opened(orbit,map,x),defY=opened(orbit,map,y);
  member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(y),defX));
  Theorem premise=bool_implications_conjoin(logic_and_left(properties),bool_implications_conjoin(facePerm,member));
  Theorem law=four_color_finitary_fact(s,"orbit-equal",pair(darts,face),Y);
  Theorem same=apply(truth(g,law),premise);
  same=chain(chain(truth(g,eq_introduce(defX)),same),truth(g,eq_introduce(proof_symm(defY))));

  Symbol body=term(orbit,ctx_lift(map),term(at,ctx_lift(disk.word),context.Bvar0));
  Symbol graph=fun_graph(s,disk.len,body),a[2]={x,y},i[2];
  Theorem inj=logic_and_left(logic_and_right(disk.side.cycle));
  inj=fol_align_conclusion(inj,fun_injective(graph));
  Theorem dom=truth(g,fun_graph_domain(s,disk.len,body));
  dom=fol_align_conclusion(dom,eq_value(fun_domain(graph),disk.len));
  Theorem in[2],point[2],positions[2]={logic_and_left(args),logic_and_left(logic_and_right(args))};
  for(unsigned k=0;k<2;++k){
    Theorem found=boundary_index(p,&disk,a[k],positions[k],&i[k]);
    Theorem bounded=logic_and_left(found);
    in[k]=member_set(bounded,logic_eq_symmetry(dom),i[k]);
    Symbol entry=term(at,disk.word,i[k]);
    Theorem result=compose(bounded,fun_graph_value(s,disk.len,body,i[k]));
    point[k]=logic_and_right(found);
    Theorem read=fol_object_congruence(logic_eq_symmetry(point[k]),term(orbit,ctx_lift(map),context.Bvar0));
    read=fol_align_conclusion(read,eq_value(term(orbit,map,entry),term(orbit,map,a[k])));
    same=k?chain(same,logic_eq_symmetry(chain(result,read))):chain(chain(result,read),same);
  }
  Theorem equal=compose(bool_implications_conjoin(inj,bool_implications_conjoin(
    bool_implications_conjoin(in[0],in[1]),same)),fun_injective_values(graph,i[0],i[1]));
  Theorem value=change_entry(at,disk.word,equal,i[0],i[1]);
  return chain(chain(point[0],value),logic_eq_symmetry(point[1]));
}

typedef struct {
  DefinitionState *s;
  Symbol at,len,normal,reversed,original,n,reverse,body,graph;
  Theorem definition;
} ReversedList;

static Symbol reverse_index(const ReversedList *r,Symbol i){
  return term(r->reverse,r->n,i);
}

static Theorem reversed_shape(const ReversedList *r){
  DefinitionState *s=r->s;Symbol g=boolean.True,valid=require_is_list(s);
  Theorem natural=truth(g,list_truth(s,"list-length-natural",r->original,Y));
  Theorem graph=apply(truth(g,list_truth(s,"list-graph-shape",r->n,r->body)),natural);
  Theorem validList=fol_rewrite_reverse(logic_and_left(graph),proof_diagonal_congruence(valid,r->definition));
  Theorem len=proof_diagonal_congruence(r->len,r->definition);
  Theorem length=fol_rewrite_reverse(logic_and_right(graph),
    proof_congruence(equality_axioms.Eq,len,proof_refl(r->n)));
  return logic_close(bool_implications_conjoin(validList,length));
}

static Theorem reversed_value(const ReversedList *r,Symbol i,Theorem member){
  DefinitionState *s=r->s;Symbol g=get_thm(member)->x,k=reverse_index(r,i);
  Symbol value=term(r->at,r->original,k);
  Theorem eval=compose(member,fun_graph_value(s,r->n,r->body,i));
  FolFold raw;
  fol_unfold_begin(&raw,r->at);
  eval=fol_align_conclusion(eval,eq_value(term(r->at,r->graph,i),value));
  fol_fold_end(&raw);
  Theorem equal=truth(g,eq_introduce(proof_congruence(r->at,r->definition,proof_refl(i))));
  return chain(equal,eval);
}

static Theorem reversed_bound(const ReversedList *r,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem natural=truth(g,list_truth(r->s,"list-length-natural",r->original,Y));
  Theorem law=four_color_finitary_fact(r->s,"color-reverse-index-bound",r->n,i);
  return logic_and_right(apply(truth(g,law),bool_implications_conjoin(natural,member)));
}

static Theorem reversed_range(const ReversedList *r){
  DefinitionState *s=r->s;Symbol a=r->original,b=r->reversed,op=r->at,A=fun_image(a),B=fun_image(b);
  Theorem shape=truth(boolean.True,four_color_finitary_fact(s,"patch-reverse-shape",X,Y));
  Theorem valid[2]={truth(boolean.True,list_truth(s,"to-list-valid",X,Y)),logic_and_left(shape)};
  Theorem normal=apply(truth(boolean.True,list_truth(s,"to-list-identity",b,Y)),valid[1]);
  Theorem length=truth(boolean.True,list_truth(s,"list-length-normalized",X,Y));
  Theorem domains[2]={logic_eq_symmetry(length),logic_and_right(shape)};
  Theorem proof[2];
  for(unsigned direction=0;direction<2;++direction){
    Symbol from=direction?A:B,to=direction?B:A,word=direction?X:b;
    Symbol z=set_subset_witness(from,to),g=both(boolean.True,set_in(z,from)),i;
    Theorem membership=logic_and_right(logic_assume(g));
    if(!direction){
      Theorem moved=fol_object_congruence(logic_weaken(g,normal),fun_image(context.Bvar0));
      membership=member_set(membership,logic_eq_symmetry(moved),z);
    }
    Theorem read=list_range_witness(s,word,z,membership,&i);
    Theorem index=member_set(logic_and_left(read),domains[1-direction],i);
    Symbol j=reverse_index(r,i);
    Theorem jIn=reversed_bound(r,i,index);
    Theorem value=logic_and_right(read);
    Theorem hit;
    if(!direction){
      Theorem named=fol_object_congruence(logic_weaken(g,normal),term(op,context.Bvar0,ctx_lift(i)));
      value=chain(value,named);
      value=chain(value,apply(truth(g,four_color_finitary_fact(s,"patch-reverse-value",X,i)),index));
      hit=list_index_range(s,a,j,logic_weaken(g,valid[0]),jIn);
    }else{
      Theorem natural=truth(g,list_truth(s,"list-length-natural",a,Y));
      Theorem law=four_color_finitary_fact(s,"ring-reverse-index-involution",r->n,i);
      Theorem twice=apply(truth(g,law),bool_implications_conjoin(natural,index));
      Theorem source=fol_object_congruence(twice,term(op,ctx_lift(a),context.Bvar0));
      Theorem at=apply(truth(g,four_color_finitary_fact(s,"patch-reverse-value",X,j)),jIn);
      value=chain(value,logic_eq_symmetry(chain(at,source)));
      Theorem jNew=member_set(jIn,logic_eq_symmetry(domains[1]),j);
      hit=list_index_range(s,b,j,logic_weaken(g,valid[1]),jNew);
    }
    hit=rewrite(hit,logic_eq_argument(sets.In,logic_eq_symmetry(value),to,false));
    proof[direction]=set_subset_intro(from,to,logic_curry(hit));
  }
  return logic_close(fol_rewrite(bool_implications_conjoin(proof[0],proof[1]),set_extensionality(B,A)));
}

static Theorem reverse_theorem(DefinitionState *s,const char *name,Symbol statement){
  bool shape=!strcmp(name,"patch-reverse-shape"),value=!strcmp(name,"patch-reverse-value");
  (void)list_truth(s,"list-length-natural",X,Y);
  if(shape)(void)list_truth(s,"list-graph-shape",X,Y);
  if(!shape&&!value){
    theory_require(!strcmp(name,"patch-reverse-range"),"unknown reversed list proof");
    const char *deps[]={"patch-reverse-shape","patch-reverse-value","color-reverse-index-bound",
      "ring-reverse-index-involution"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)list_truth(s,"to-list-valid",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
  }
  Symbol op=four_color_patch_require(s,PATCH_REVERSE_LIST);
  ReversedList r={.s=s,.at=require_graph_apply(s),.normal=require_to_list(s),
    .len=require_list_length(s),.reverse=require_color_reverse_index(s),.reversed=unary(op,X)};
  r.original=unary(r.normal,X);r.n=unary(r.len,r.original);
  Symbol i=term(r.reverse,ctx_lift(r.n),context.Bvar0);
  r.body=term(r.at,ctx_lift(r.original),i);
  r.graph=fun_graph(s,r.n,r.body);
  r.definition=opened(op,X,X);
  r.definition=proof_trans(r.definition,fol_equal(get_thm(r.definition)->f,r.graph));
  FolOperator ops[]={{r.at,0,2},{r.normal,0,1},{r.len,0,1},{r.reverse,0,2},
    {require_function_graph(s),2,2},{op,0,1}};
  FolFold folds[6];fol_operators_begin(folds,6,ops);
  Theorem result;
  if(shape)result=reversed_shape(&r);
  else if(value){
    ThmBody form=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(reversed_value(&r,Y,logic_assume(form.x)),form.y);
  }else result=reversed_range(&r);
  fol_operators_end(folds,6);
  return result;
}

#include "patch-count.inc"
#include "patch-plain.inc"
#include "patch-face-orbits.inc"
#include "patch-face-count.inc"
#include "patch-connected.inc"
#include "patch-field-orbits.inc"
#include "patch-precubic.inc"
#include "patch-field-count.inc"
#include "patch-bridgeless.inc"

Theorem four_color_patch_theorem(DefinitionState *s,const char *name,Symbol statement){
  ScratchMark mark=theory_scratch_mark();
  if(!strncmp(name,"patch-reverse-",14))
    return theory_scratch_return(mark,reverse_theorem(s,name,statement));
  if(!strcmp(name,"patch-boundary-images"))
    return theory_scratch_return(mark,boundary_images(s));
  if(!strcmp(name,"patch-disk-face-step-orbit")||!strcmp(name,"patch-disk-face-orbit")||!strcmp(name,"patch-remainder-face-step-orbit")||!strcmp(name,"patch-remainder-face-orbit")||!strcmp(name,"patch-disk-face-interior"))
    return theory_scratch_return(mark,patch_face_orbit_theorem(s,name,statement));
  if(!strcmp(name,"patch-face-count"))return theory_scratch_return(mark,patch_face_count_theorem(s,statement));
  if(!strcmp(name,"patch-connected-components"))return theory_scratch_return(mark,patch_connected_theorem(s,statement));
  if(!strcmp(name,"patch-edge-node-count"))return theory_scratch_return(mark,patch_field_count_theorem(s,statement));
  if(!strcmp(name,"patch-bridgeless-sides")||!strcmp(name,"patch-bridgeless-from-sides"))
    return theory_scratch_return(mark,patch_bridgeless_theorem(s,name,statement));
  if(!strcmp(name,"patch-precubic"))return theory_scratch_return(mark,patch_precubic_theorem(s,statement));
  if(!strcmp(name,"patch-plain"))return theory_scratch_return(mark,patch_plain_theorem(s,statement));
  if(!strcmp(name,"patch-dart-count"))
    return theory_scratch_return(mark,patch_count_theorem(s,statement));
  if(!strcmp(name,"patch-replacement-smaller"))
    return theory_scratch_return(mark,patch_replacement_smaller_theorem(s,statement));
  ThmBody target=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  bool boundary=!strcmp(name,"patch-boundary-subset"),diskSeam=!strcmp(name,"patch-disk-seam"),
    remSeam=!strcmp(name,"patch-remainder-seam");
  bool seam=diskSeam||remSeam;
  bool step=!strcmp(name,"patch-seam-step");
  bool match=!strcmp(name,"patch-boundary-match"),lengths=!strcmp(name,"patch-boundary-lengths");
  bool edgeBoundary=!strcmp(name,"patch-disk-edge-boundary");
  bool mixedSeam=!strcmp(name,"patch-seam");
  bool diskFace=!strcmp(name,"patch-disk-face-off-boundary"),remFace=!strcmp(name,"patch-remainder-face-off-boundary"),
    mixFace=!strcmp(name,"patch-mixed-face");
  bool face=diskFace||remFace||mixFace;
  bool simpleFace=!strcmp(name,"patch-disk-face-simple");
  Theorem bound=0;
  if(boundary||seam)(void)four_color_finitary_fact(s,"patch-boundary-images",X,Y);
  if(seam){
    (void)four_color_finitary_fact(s,"patch-cover-overlap",X,Y);
    if(remSeam){
      (void)four_color_finitary_fact(s,"patch-reverse-range",X,Y);
      (void)list_truth(s,"to-list-identity",X,Y);(void)list_truth(s,"list-map-valid",X,Y);
    }
  }else if(step||match||lengths){
    (void)four_color_finitary_fact(s,"patch-reverse-shape",X,Y);
    if(step||match){
      (void)four_color_finitary_fact(s,"patch-reverse-value",X,Y);
      (void)four_color_finitary_fact(s,"color-reverse-index-bound",X,Y);
      (void)list_truth(s,"list-map-value",X,Y);
      (void)list_truth(s,"list-length-natural",X,Y);
      (void)list_truth(s,"to-list-valid",X,Y);
    }
    if(step){
      (void)four_color_finitary_fact(s,"ring-reverse-index-involution",X,Y);
      (void)four_color_finitary_fact(s,"ring-reverse-cyclic-index",X,Y);
      (void)list_truth(s,"list-cyclic-index",X,Y);
    }
    const char *listDeps[]={"list-map-valid","list-map-length","list-length-normalized","to-list-identity"};
    for(unsigned i=0;i<sizeof(listDeps)/sizeof(*listDeps);++i)(void)list_truth(s,listDeps[i],X,Y);
  }else if(edgeBoundary){
    (void)four_color_finitary_fact(s,"ring-cyclic-inverse",X,Y);
    (void)four_color_finitary_fact(s,"map-permutations",X,Y);
    (void)list_truth(s,"list-cyclic-index",X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
    (void)list_truth(s,"to-list-valid",X,Y);
  }else if(mixedSeam){
    const char *deps[]={"map-permutations","patch-disk-seam","patch-seam-step","patch-disk-edge-boundary"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
  }else if(face){
    (void)four_color_finitary_fact(s,"map-permutations",X,Y);
    (void)four_color_finitary_fact(s,"map-node-face-inverse-edge",X,Y);
    if(diskFace)(void)four_color_finitary_fact(s,"patch-disk-edge-boundary",X,Y);
    if(mixFace)(void)four_color_finitary_fact(s,"patch-seam",X,Y);
  }else if(simpleFace){
    (void)four_color_finitary_fact(s,"map-permutations",X,Y);
    (void)four_color_finitary_fact(s,"orbit-equal",X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
  }else if(!boundary){
    theory_require(!strcmp(name,"patch-cover-overlap"),"unknown finite patch proof");
    bound=four_color_finitary_fact(s,"patch-boundary-subset",X,Y);
  }
  FolOperator ops[]={{require_map_darts(s),0,1},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_list_map(s),2,2},{require_is_list(s),0,1},
    {require_select(s),2,2},{require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},
    {four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1},
    {require_color_reverse_index(s),0,2},{require_natural_successor(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_permutation_on(s),0,2},
    {require_map_face_orbit(s),0,2},{require_function_graph(s),2,2},{require_finite_orbit(s),0,2}};
  FolFold folds[20];fol_operators_begin(folds,20,ops);
  Theorem assumed=logic_assume(target.x);
  Patch p=four_color_patch_data(s,seam||step||match||edgeBoundary||mixedSeam||face||simpleFace?logic_and_left(assumed):assumed);
  Theorem result;
  if(boundary)result=boundary_in_disk(&p);
  else if(seam)result=seam_member(&p,remSeam,logic_and_right(assumed));
  else if(step)result=seam_step(&p,logic_and_right(assumed));
  else if(match)result=boundary_match(&p,logic_and_right(assumed));
  else if(lengths)result=boundary_lengths(&p);
  else if(edgeBoundary)result=disk_edge_boundary(&p,logic_and_right(assumed));
  else if(mixedSeam)result=patch_seam(&p,logic_and_right(assumed));
  else if(mixFace)result=mixed_face(&p,logic_and_right(assumed));
  else if(face)result=face_off_boundary(&p,remFace,logic_and_right(assumed));
  else if(simpleFace)result=disk_face_simple(&p,logic_and_right(assumed));
  else result=bool_implications_conjoin(cover(&p),overlap(&p,apply(truth(p.g,bound),logic_assume(p.g))));
  fol_operators_end(folds,20);
  return theory_scratch_return(mark,fol_align_conclusion(result,target.y));
}
