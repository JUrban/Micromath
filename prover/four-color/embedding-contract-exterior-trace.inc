static Theorem occurrence_contract_seam_match(const Exterior *p,Symbol sourceWord,Symbol outside,
    Theorem compatibility,Theorem sourceOrder,Theorem remainder){
  DefinitionState *s=p->s;
  Symbol g=p->g,b=context.Bvar0,back=require_ring_rotate_back(s),rot=require_list_rotate_once(s);
  Symbol trace=require_color_trace(s),source=unary(trace,sourceWord);
  Symbol rev=four_color_patch_require(s,PATCH_REVERSE_LIST),turned=unary(back,source),reversed=unary(rev,turned);
  Theorem raw=chain(compatibility,fol_object_congruence(sourceOrder,unary(rot,unary(rev,b))));
  Theorem shape=logic_and_left(fact(s,"patch-reverse-shape",turned,Y,g));
  Theorem undo=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",reversed,Y,g),shape));
  Theorem shifted=chain(fol_object_congruence(raw,unary(back,b)),undo);
  Theorem seam=exterior_perimeter_seam(p,outside,remainder);
  Theorem cotrace=chain(logic_and_left(seam),shifted);
  Theorem rotated=chain(logic_and_right(seam),fol_object_congruence(cotrace,unary(rot,unary(rev,b))));
  Theorem list=logic_and_left(fact(s,"ring-rotate-back-shape",source,Y,g));
  Theorem twice=apply(fact(s,"patch-reverse-involution",turned,Y,g),list);
  Theorem reverse=fol_object_congruence(twice,unary(rot,b));
  Symbol boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  Theorem typed=fact(s,"color-trace-list",sourceWord,Y,g);
  typed=fol_align_conclusion(typed,unary(require_is_list(s),source));
  Theorem shift=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",source,Y,g),typed));
  Theorem equality=chain(chain(rotated,reverse),shift);
  return fol_align_conclusion(equality,eq_value(unary(trace,term(boundary,p->mirrored,outside)),source));
}

static Theorem occurrence_contract_exterior_trace(const Exterior *p,Theorem input){
  DefinitionState *s=p->s;
  Symbol g=p->g,b=context.Bvar0,m=p0(p0(X)),r=p1(p0(X)),cc=p0(Y),k=p1(Y);
  Symbol boundary=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  Symbol trace=require_color_trace(s),src=term(require_map_occurrence_contract_source_coloring(s),X,k);
  Symbol rem=term(four_color_patch_require(s,PATCH_RESTRICT_REMAINDER),p->patch,k);
  Symbol q=term(require_map_embedding_disk_rim(s),m,r),word=term(boundary,r,src),source=unary(trace,word);
  Theorem sourceColor=apply(fact(s,"embedding-occurs-contract-source-coloring",X,Y,g),input);
  Theorem remainder=apply(fact(s,"embedding-occurs-contract-remainder-coloring",X,Y,g),input);
  Theorem emb=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),logic_and_left(input));
  Theorem orientation=logic_and_right(apply(fact(s,"embedding-patch-contract-disk-colors",p0(X),pair(cc,src),g),
    bool_implications_conjoin(emb,sourceColor)));
  Theorem move=occurrence_patch_field(p,PATCH_DISK_BOUNDARY,q,g);
  Theorem rim=fol_object_congruence(move,unary(trace,term(boundary,b,ctx_lift(src))));
  Theorem sourceOrder=chain(rim,orientation);
  Symbol compatible=four_color_patch_require(s,PATCH_TRACE_COMPATIBLE);
  Theorem paired=apply(fact(s,"embedding-occurs-contract-patch-trace",X,Y,g),input);
  Theorem seam=fol_rewrite(paired,opened(compatible,p->patch,pair(src,rem)));
  Theorem equal=occurrence_contract_seam_match(p,word,rem,seam,sourceOrder,remainder);
  Theorem geometry=decoded_exterior_geometry(p);
  Theorem color=exterior_color_mirror(p,rem,remainder,true);
  Theorem member=exterior_trace_member(p,true,rem,source,geometry,color,logic_eq_symmetry(equal));
  Theorem valid=logic_and_left(logic_and_left(geometry)),perimeter=logic_and_left(logic_and_right(geometry));
  Theorem guard=bool_implications_conjoin(valid,bool_implications_conjoin(perimeter,color));
  Theorem space=apply(fact(s,"map-boundary-trace-valid",pair(p->mirror,p->mirrored),rem,g),guard);
  Symbol n=unary(p->len,p->mirrored),spaceOp=require_trace_space(s);
  Theorem named=rewrite(space,fol_object_congruence(equal,set_in(b,ctx_lift(unary(spaceOp,n)))));
  Theorem size=fol_object_congruence(exterior_length(p,true),set_in(ctx_lift(source),unary(spaceOp,b)));
  return bool_implications_conjoin(member,rewrite(named,size));
}
