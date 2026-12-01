typedef struct {
  const EmbeddingPerimeter *p;
  EmbeddingEdgeWord w;
  Symbol k,Q,clamp,face,edge;
  Theorem sourceColor,sourceRows,carrier,diskRows,cycleRows;
  Theorem diskDefinition,rimDefinition,area,cutGuard;
} SourceDiskColor;

static Theorem disk_color_rows_at(Theorem all,Symbol x,Theorem member){
  return apply(fol_all_eliminate(logic_weaken(get_thm(member)->x,all),x),member);
}

static Symbol disk_color_body(const SourceDiskColor *c){
  return unary(c->clamp,term(c->p->at,ctx_lift(c->k),context.Bvar0));
}

static Theorem disk_color_following_face(const SourceDiskColor *c,EdgeWordEntry a,EdgeWordEntry d){
  const EmbeddingPerimeter *p=c->p;Symbol b=context.Bvar0;
  Theorem next=disk_color_rows_at(c->w.oldRows,a.i,a.index);
  Theorem cyclic=logic_and_left(logic_and_right(perimeter_products(p,a.old,a.live)));
  Theorem shift=fol_object_congruence(next,term(p->at,ctx_lift(p->face),term(p->at,ctx_lift(p->edge),b)));
  Theorem same=chain(logic_eq_symmetry(shift),cyclic);
  Theorem source=disk_color_rows_at(c->sourceRows,d.edge,d.edgeLive);
  Theorem equal=fol_object_congruence(same,disk_color_body(c));
  Theorem colorAt=chain(logic_eq_symmetry(equal),logic_and_left(source));
  Theorem after=fol_object_congruence(logic_eq_symmetry(d.value),disk_color_body(c));
  return logic_eq_symmetry(chain(colorAt,after));
}

static Theorem source_disk_color_edge(const SourceDiskColor *c,Symbol x,Theorem live,Theorem local){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,test=set_in(x,c->Q),h=both(g,test),k=both(g,neg(test)),j;
  Theorem split=truth(g,proof_symm(bool_or_complement(test)));
  Theorem off=logic_and_right(logic_assume(k)),on=logic_and_right(logic_assume(h));
  Theorem old=logic_and_right(disk_color_rows_at(c->sourceRows,x,live));
  Theorem row=disk_color_rows_at(c->diskRows,x,logic_weaken(k,local));
  Theorem law=apply(logic_and_right(row),off);
  Symbol color=disk_color_body(c),value=term(p->at,c->edge,x);
  Symbol testColor=neg(eq_value(color,ctx_lift(unary(c->clamp,term(p->at,c->k,x)))));
  Theorem offEdge=rewrite(logic_weaken(k,old),fol_object_congruence(logic_eq_symmetry(law),testColor));
  Theorem notFolded=fol_object_congruence(logic_weaken(h,c->rimDefinition),unary(require_function_image(s),unary(require_to_list(s),b)));
  Theorem onRaw=edge_word_bound(x,on,notFolded);
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem index=list_range_witness(s,c->w.word,x,onRaw,&j);
  fol_fold_end(&raw);
  Theorem i=logic_and_left(index),xEq=logic_and_right(index);
  Theorem bounded=edge_word_bound(j,i,logic_eq_symmetry(perimeter_list(s,"list-length-normalized",c->w.word,Y,h)));
  Theorem oldBound=edge_word_bound(j,bounded,logic_weaken(h,c->w.normalLength));
  Symbol next=edge_word_next(s,c->w.n,j);
  Theorem nextBound=apply(perimeter_list(s,"list-cyclic-index",c->w.old,j,h),oldBound);
  EdgeWordEntry a=edge_word_entry(&c->w,j,oldBound),d=edge_word_entry(&c->w,next,nextBound);
  Theorem cycle=disk_color_rows_at(c->cycleRows,j,bounded);
  Symbol succ=unary(require_natural_successor(s),j);
  Theorem shift=fol_object_congruence(logic_weaken(h,c->w.normalLength),ite(eq_value(ctx_lift(succ),b),boolean.False,ctx_lift(succ)));
  Theorem step=chain(cycle,fol_object_congruence(shift,term(p->at,ctx_lift(c->w.normal),b)));
  Theorem first=fol_object_congruence(xEq,term(p->at,ctx_lift(c->edge),b));
  Theorem actual=chain(first,step);
  Theorem colored=chain(fol_object_congruence(actual,color),disk_color_following_face(c,a,d));
  Theorem mate=chain(fol_object_congruence(chain(xEq,a.value),term(p->at,ctx_lift(p->edge),b)),perimeter_edge_returns(p,a.old,a.live));
  Theorem compare=chain(colored,fol_object_congruence(logic_eq_symmetry(mate),color));
  Symbol output=neg(eq_value(unary(c->clamp,term(p->at,c->k,value)),unary(c->clamp,term(p->at,c->k,x))));
  Symbol colorTest=neg(eq_value(b,ctx_lift(unary(c->clamp,term(p->at,c->k,x)))));
  Theorem onEdge=rewrite(logic_weaken(h,old),fol_object_congruence(logic_eq_symmetry(compare),colorTest));
  return logic_or_cases(split,fol_align_conclusion(onEdge,output),fol_align_conclusion(offEdge,output));
}

static Theorem source_disk_color_rows(const SourceDiskColor *c,Symbol all){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(c->cutGuard)->x,b=context.Bvar0,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem live=logic_and_right(logic_assume(h));
  Theorem member=edge_word_bound(x,live,logic_weaken(h,c->carrier));
  Theorem source=logic_and_left(fol_rewrite(member,perimeter_selection_member(s,opened(require_map_embedding_disk_carrier(s),p->m,p->r),x)));
  Theorem inRegion=edge_word_bound(x,member,logic_eq_symmetry(logic_weaken(h,c->area)));
  Theorem base=logic_weaken(h,c->cutGuard),rest=logic_and_right(base);
  Theorem input=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_right(rest),inRegion)));
  Theorem face=logic_and_left(apply(fact(s,"map-snip-disk-face-transport",pair(p->m,c->w.word),x,h),
    input));
  Symbol faceOp=require_map_face(s),orbit=term(require_map_face_orbit(s),p->m,x);
  Theorem atF=fol_object_congruence(logic_weaken(h,c->diskDefinition),term(p->at,unary(faceOp,b),ctx_lift(x)));
  Theorem toDisk=rewrite(face,logic_eq_argument(sets.In,logic_eq_symmetry(atF),orbit,false));
  Theorem colored=apply(fact(s,"map-coloring-face-orbit",pair(p->m,c->k),pair(x,term(p->at,c->face,x)),h),
    bool_implications_conjoin(logic_weaken(h,c->sourceColor),bool_implications_conjoin(source,toDisk)));
  Theorem edge=source_disk_color_edge(c,x,source,member);
  Theorem fields=bool_implications_conjoin(colored,edge);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(fields,row.y)));
}

static Theorem source_disk_color_proof(const EmbeddingPerimeter *p,Symbol k,Theorem sourceColor,Theorem branch){
  DefinitionState *s=p->s;Symbol g=get_thm(branch)->x,b=context.Bvar0,m=p->m,r=p->r;
  Symbol d=term(require_map_embedding_disk_map(s),m,r),q=term(require_map_embedding_disk_rim(s),m,r),color=require_map_coloring(s);
  Symbol C=require_map_simple_edge_cycle(s),cut=require_map_snip_disk(s),image=require_function_image(s),norm=require_to_list(s);
  EmbeddingEdgeWord w=embedding_edge_word(p);
  Theorem rim=exact(g,opened(require_map_embedding_disk_rim(s),m,r));
  Theorem eq=source_disk_branch(p,branch,true);
  Theorem disk=chain(eq,fol_object_congruence(rim,term(cut,ctx_lift(m),b)));
  Theorem emb=logic_weaken(g,p->patch);
  Theorem shape=apply(fact(s,"embedding-patch-disk-data",pair(m,r),Y,g),emb);
  Theorem fields=logic_and_right(logic_and_right(logic_and_right(shape))),rimDetails=logic_and_right(fields);
  Theorem cycle=rewrite(logic_and_left(rimDetails),fol_object_congruence(rim,term(C,ctx_lift(d),b)));
  Theorem main=apply(fact(s,"embedding-patch-perimeter-edge-disk",pair(m,r),Y,g),bool_implications_conjoin(emb,branch));
  Theorem area=logic_and_left(logic_and_right(logic_and_right(main)));
  Theorem align=exact(g,proof_symm(opened(require_map_embedding_disk_carrier(s),m,r)));
  Theorem raw=apply(fact(s,"embedding-patch-perimeter-edge-ring",pair(m,r),Y,g),emb);
  Theorem simple=logic_and_left(logic_and_right(logic_and_right(raw)));
  Theorem cutGuard=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->planar),simple));
  Theorem actualColor=logic_weaken(g,sourceColor);
  SourceDiskColor c={.p=p,.w=w,.k=k,
    .Q=unary(image,unary(norm,q)),.face=unary(require_map_face(s),d),.edge=unary(require_map_edge(s),d),.clamp=require_to_four_color(s),
    .sourceColor=actualColor,.sourceRows=fol_rewrite(actualColor,opened(color,m,k)),.carrier=logic_and_left(fields),
    .diskRows=logic_and_right(logic_and_right(rimDetails)),.rimDefinition=rim,.diskDefinition=disk,.area=chain(area,align),.cutGuard=cutGuard,
    .cycleRows=logic_and_right(logic_and_right(fol_rewrite(cycle,opened(C,d,w.word))))};
  Theorem def=opened(color,d,k);
  return fol_rewrite_reverse(source_disk_color_rows(&c,get_thm(def)->f),def);
}

static Theorem source_disk_coloring(const EmbeddingPerimeter *p,Symbol k,Theorem coloring,Symbol goal){
  DefinitionState *s=p->s;Symbol g=get_thm(coloring)->x,b=context.Bvar0;
  Symbol test=set_in(boolean.False,unary(require_list_length(s),p->r)),h=both(g,test),j=both(g,neg(test));
  Theorem cases=truth(g,proof_symm(bool_or_complement(test)));
  Theorem positive=source_disk_color_proof(p,k,coloring,logic_and_right(logic_assume(h)));
  Theorem empty=source_disk_branch(p,logic_and_right(logic_assume(j)),false);
  Theorem use=fol_object_congruence(logic_eq_symmetry(empty),term(require_map_coloring(s),b,ctx_lift(k)));
  Theorem unchanged=rewrite(logic_weaken(j,coloring),use);
  return logic_or_cases(cases,fol_align_conclusion(positive,goal),fol_align_conclusion(unchanged,goal));
}
