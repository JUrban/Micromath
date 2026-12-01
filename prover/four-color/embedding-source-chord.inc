typedef struct {
  const EmbeddingPerimeter *p;
  EmbeddingEdgeWord edgeWord;
  Symbol kernel,off,band,word;
  Symbol cons,cat,len,normal,face;
  Theorem validWord,simple,proper,bandSame,diskSame,kernelSame;
} SourceChord;

typedef struct {
  Symbol head;
  Theorem on,face;
} SourceChordEnd;

typedef struct {
  Symbol word,left,right,arguments;
  Theorem bounds,simple;
} SourceChordCut;

typedef struct {
  Symbol word,area,point;
  Theorem simple,inArea,inStrict,inKernel;
} SourceChordSide;

static Theorem source_chord_not(Symbol test,Theorem impossible){
  return fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem source_chord_kernel_fields(const SourceChord *c,Symbol x,Theorem in){
  const EmbeddingPerimeter *p=c->p;
  return fol_rewrite(in,perimeter_selection_member(p->s,opened(require_map_ring_kernel(p->s),p->m,p->r),x));
}

static Theorem source_perimeter_band_member(const EmbeddingPerimeter *p,Symbol x,Theorem live,Theorem nonKernel){
  DefinitionState *s=p->s;
  Symbol band=term(require_map_face_band(s),p->m,p->r),g=get_thm(live)->x;
  Symbol test=set_in(x,band),yes=both(g,test),no=both(g,neg(test));
  Theorem back=bool_implications_conjoin(logic_weaken(no,live),logic_and_right(logic_assume(no)));
  Theorem in=fol_rewrite_reverse(back,perimeter_selection_member(s,opened(require_map_ring_kernel(s),p->m,p->r),x));
  Theorem impossible=logic_contradiction(in,fol_align_conclusion(logic_weaken(no,nonKernel),neg(get_thm(in)->y)),test);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),logic_and_right(logic_assume(yes)),impossible);
}

static Theorem source_chord_perimeter_active(const SourceChord *c,Symbol x,Theorem inBand){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(inBand)->x,n=unary(c->len,p->r),i;
  Theorem hit=fol_rewrite(inBand,perimeter_band_member(p,p->r,x));
  Symbol on=fol_witness(get_thm(hit)->y,true);
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem index=list_range_witness(s,p->r,on,logic_and_left(fol_exists_eliminate(hit)),&i);
  fol_fold_end(&raw);
  Theorem nonempty=set_member_nonempty(n,i,logic_and_left(index));
  Symbol natural=require_natural(s);
  Theorem nat=perimeter_list(s,"list-length-natural",p->r,Y,g);
  Theorem ord=logic_and_left(fol_rewrite(nat,opened(natural,n,n)));
  Theorem law=apply(perimeter_set(s,"ordinal-zero-order",n,Y,g),ord);
  return rewrite(nonempty,logic_eq_symmetry(law));
}

static SourceChordEnd source_chord_end(const SourceChord *c,Symbol x,Theorem inBand){
  const EmbeddingPerimeter *p=c->p;
  Symbol g=get_thm(inBand)->x;
  Theorem newBand=edge_word_bound(x,inBand,logic_eq_symmetry(logic_weaken(g,c->bandSame)));
  Theorem hit=fol_rewrite(newBand,perimeter_band_member(p,c->word,x));
  Symbol a=fol_witness(get_thm(hit)->y,true);
  Theorem data=fol_exists_eliminate(hit);
  RadiusPath v={.p=p,.faceOrbit=c->face,.faceSpace=pair(p->darts,p->face)};
  Theorem same=radius_same_face(&v,a,x,logic_and_right(data));
  return (SourceChordEnd){.head=a,.on=logic_and_left(data),.face=logic_eq_symmetry(same)};
}

static SourceChordCut source_chord_cut_view(const SourceChord *c,Symbol z,SourceChordEnd a,SourceChordEnd b,Theorem live){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,m=p->m,bind=context.Bvar0;
  Theorem geom=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->bridgeless),live));
  Theorem apart=apply(fact(s,"map-edge-face-distinct",m,z,g),geom);
  Symbol equal=eq_value(b.head,a.head),h=both(g,equal);
  Theorem equalFaces=fol_object_congruence(logic_and_right(logic_assume(h)),term(c->face,ctx_lift(m),bind));
  Theorem falseEq=chain(chain(logic_weaken(h,b.face),equalFaces),logic_eq_symmetry(logic_weaken(h,a.face)));
  Theorem flipped=logic_eq_symmetry(falseEq);
  Theorem impossible=logic_contradiction(flipped,fol_align_conclusion(logic_weaken(h,apart),neg(get_thm(flipped)->y)),boolean.False);
  Theorem distinct=source_chord_not(equal,impossible);

  Theorem source=bool_implications_conjoin(c->validWord,bool_implications_conjoin(c->simple,a.on));
  Theorem reroot=apply(fact(s,"map-rlink-ring-reroot-at",pair(m,c->word),a.head,g),source);
  Symbol q=fol_witness(get_thm(reroot)->y,true);
  Theorem data=fol_exists_eliminate(reroot),more=logic_and_right(data),shape=logic_and_right(more);
  Theorem newRange=logic_and_left(shape);
  Theorem included=edge_word_bound(b.head,b.on,logic_eq_symmetry(newRange));
  Theorem inTail=perimeter_cons_tail_member(s,a.head,q,b.head,included,distinct);
  Symbol test=eq_value(bind,ctx_lift(b.head)),range=perimeter_word_range(s,q);
  Symbol hit=quant_exists_and(set_in(bind,ctx_lift(range)),test);
  Theorem chosen=fol_exists_intro(hit,b.head,bool_implications_conjoin(inTail,truth(g,eq_reflexive(b.head))));
  Theorem rule=perimeter_list_open(s,"list-first-matching-split",q,test,g);
  Theorem split=apply(apply(rule,logic_and_left(data)),chosen);
  Symbol point=fol_witness(get_thm(split)->y,true),prefix=p0(point),found=p0(p1(point)),tail=p1(p1(point));
  Theorem pieces=logic_and_right(logic_and_right(fol_exists_eliminate(split)));
  Theorem identity=apply(perimeter_list(s,"to-list-identity",q,Y,g),logic_and_left(data));
  Theorem foundB=fol_align_conclusion(logic_and_left(logic_and_right(pieces)),eq_value(found,b.head));
  Theorem rightEq=fol_object_congruence(foundB,term(c->cons,bind,ctx_lift(tail)));
  Theorem show=fol_object_congruence(rightEq,term(c->cat,ctx_lift(prefix),bind));
  Theorem tailShape=chain(chain(logic_eq_symmetry(identity),logic_and_left(pieces)),show);
  Theorem consShape=fol_object_congruence(tailShape,term(c->cons,ctx_lift(a.head),bind));
  Symbol left=term(c->cons,a.head,prefix),right=term(c->cons,b.head,tail),parent=term(c->cat,left,right);
  Theorem joining=perimeter_list(s,"list-cons-concat",pair(a.head,prefix),right,g);
  Theorem same=chain(consShape,logic_eq_symmetry(joining));
  Theorem simpleEq=fol_object_congruence(same,term(require_map_simple_rlink_ring(s),ctx_lift(m),bind));
  Theorem simple=rewrite(logic_and_left(more),simpleEq);
  Theorem rangeEq=fol_object_congruence(same,unary(require_function_image(s),unary(c->normal,bind)));
  Theorem allRange=chain(logic_eq_symmetry(newRange),rangeEq);
  Theorem lengths=chain(logic_eq_symmetry(logic_and_right(shape)),fol_object_congruence(same,unary(c->len,bind)));
  Theorem before=perimeter_list(s,"list-length-normalized",c->word,Y,g),after=perimeter_list(s,"list-length-normalized",parent,Y,g);
  Theorem lengthEq=chain(chain(before,lengths),logic_eq_symmetry(after));
  Theorem bounds=bool_implications_conjoin(allRange,lengthEq);
  Symbol arguments=pair(z,pair(pair(a.head,prefix),pair(b.head,tail)));
  return (SourceChordCut){.word=parent,.left=left,.right=right,.arguments=arguments,.bounds=bounds,.simple=simple};
}

static Theorem source_chord_edge_point(const SourceChord *c,Symbol z,Theorem off,Theorem mateOff){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(off)->x,test=set_in(z,c->edgeWord.range),h=both(g,test);
  Theorem mateOn=edge_word_mate_on_original(&c->edgeWord,z,logic_and_right(logic_assume(h)));
  Theorem absent=logic_and_right(fol_rewrite(logic_weaken(h,mateOff),set_difference_membership(perimeter_edge(p,z),p->darts,p->rim)));
  Theorem no=source_chord_not(test,logic_contradiction(mateOn,fol_align_conclusion(absent,neg(get_thm(mateOn)->y)),boolean.False));
  Theorem inside=edge_word_bound(z,off,logic_eq_symmetry(c->diskSame));
  Theorem read=perimeter_selection_member(s,opened(require_map_disk_edge_interior(s),p->m,c->word),z);
  return fol_rewrite_reverse(bool_implications_conjoin(inside,no),read);
}

static SourceChordSide source_chord_side(const SourceChord *c,const SourceChordCut *cut,Symbol z,
    Theorem detail,Theorem partition,Theorem strictEq,Theorem diskEq,bool first){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(detail)->x,b=context.Bvar0,tail=first?cut->right:cut->left,head=first?z:perimeter_edge(p,z);
  Symbol w=term(c->cons,head,tail),area=term(require_map_disk_node_region(s),p->m,w),inner=require_map_disk_face_interior(s);
  Symbol r=perimeter_word_range(s,tail),a=perimeter_word_range(s,cut->left),d=perimeter_word_range(s,cut->right);
  Theorem read=perimeter_concat_range(s,cut->left,cut->right,g);
  Theorem toParent=chain(logic_and_left(cut->bounds),read);
  Theorem unioned=truth(g,set_union_inclusion(a,d,first));
  Theorem support=rewrite(unioned,fol_object_congruence(logic_eq_symmetry(toParent),set_subset(ctx_lift(r),b)));
  Theorem covered=truth(g,set_subset_reflexive(c->off));
  Theorem inside=source_disk_child_contains_only(p,c->off,c->off,w,partition,chain(logic_eq_symmetry(c->diskSame),diskEq),covered,first);
  ThmBody arc=view(tail,c->cons);
  Theorem typed=perimeter_list(s,"list-cons-valid",arc.x,arc.y,g);
  Theorem disk=bool_implications_conjoin(typed,bool_implications_conjoin(logic_and_left(detail),bool_implications_conjoin(logic_and_right(detail),
    bool_implications_conjoin(support,inside))));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,p->patch),disk);
  Theorem exists=apply(fact(s,"embedding-patch-source-disk-nonempty",pair(p->m,p->r),pair(head,tail),g),guard);
  Symbol strict=term(inner,p->m,w),point=set_nonempty_witness(strict);
  Theorem in=apply(truth(g,set_nonempty_member(strict)),fol_align_conclusion(exists,neg(eq_value(strict,boolean.False))));
  Symbol parent=term(inner,p->m,cut->word);
  Theorem and=fol_rewrite(edge_word_bound(point,in,strictEq),set_intersection_membership(point,parent,area));
  return (SourceChordSide){.word=w,.area=area,.point=point,.simple=logic_and_left(detail),
    .inArea=logic_and_right(and),.inStrict=in,.inKernel=logic_and_left(and)};
}

static Theorem source_chord_away_from_band(const SourceChord *c,Symbol w,Symbol x,Theorem point,Theorem subband){
  Symbol g=get_thm(point)->x,band=term(require_map_face_band(c->p->s),c->p->m,w);
  Symbol test=set_in(x,band),h=both(g,test);
  Theorem wrong=radius_subset_member(band,c->band,x,subband,logic_and_right(logic_assume(h)));
  Theorem outside=logic_and_right(source_chord_kernel_fields(c,x,logic_weaken(h,point)));
  return source_chord_not(test,logic_contradiction(wrong,fol_align_conclusion(outside,neg(get_thm(wrong)->y)),boolean.False));
}

static Theorem source_chord_tail_apart(const SourceChord *c,Symbol w,Symbol x,Theorem on,Theorem subband){
  const EmbeddingPerimeter *p=c->p;
  Symbol g=get_thm(on)->x;
  return rewrite(source_chord_away_from_band(c,w,x,on,subband),fact(p->s,"map-face-band-complement",pair(p->m,w),x,g));
}

static Theorem source_chord_seed(const SourceChord *c,const SourceChordSide *side,Symbol x,Theorem live){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,w=side->word,rim=perimeter_word_range(s,w),here=set_in(x,rim),h=both(g,here);
  Symbol band=term(require_map_face_band(s),p->m,w),area=term(require_map_disk_edge_interior(s),p->m,w);
  Theorem self=apply(fact(s,"orbit-self",pair(p->darts,p->face),x,h),logic_weaken(h,live));
  Theorem named=fol_rewrite_reverse(self,proof_congruence(sets.In,proof_refl(x),opened(c->face,p->m,x)));
  Theorem bandRule=perimeter_band_member(p,w,x);
  Theorem on=fol_exists_intro(get_thm(bandRule)->f,x,bool_implications_conjoin(logic_and_right(logic_assume(h)),named));
  Theorem present=fol_rewrite_reverse(on,bandRule);
  Theorem strict=perimeter_selection_member(s,opened(require_map_disk_face_interior(s),p->m,w),x);
  Theorem absent=logic_and_right(fol_rewrite(logic_weaken(h,side->inStrict),strict));
  Theorem offRim=source_chord_not(here,logic_contradiction(present,fol_align_conclusion(absent,neg(set_in(x,band))),boolean.False));
  Theorem view=perimeter_selection_member(s,opened(require_map_disk_edge_interior(s),p->m,w),x);
  Theorem inside=fol_rewrite_reverse(bool_implications_conjoin(side->inArea,offRim),view);
  Theorem geom=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->planar),side->simple));
  Theorem closed=apply(fact(s,"map-disk-edge-closed",pair(p->m,w),Y,g),geom);
  return perimeter_closed_value(p,area,p->edge,x,closed,inside);
}

static Theorem source_chord_path_disjoint(const SourceChord *c,Symbol w,Symbol head,Symbol tail,Theorem tailSupport,
    Theorem headOff,Theorem subband){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(tailSupport)->x,rim=perimeter_word_range(s,w),range=perimeter_word_range(s,tail);
  Symbol arc=term(c->cons,head,tail),points=perimeter_word_range(s,arc),b=context.Bvar0;
  Theorem definition=set_disjoint_definition(points,rim);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),one=set_singleton(head);
  Theorem display=edge_word_bound(x,logic_and_right(logic_assume(h)),perimeter_cons_range(s,head,tail,h));
  Theorem cases=fol_rewrite(display,set_union2_membership(x,one,range));
  ThmBody arms=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,arms.x),d=both(h,arms.y);
  Theorem eq=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(x,head));
  Theorem off=rewrite(logic_weaken(a,headOff),fol_object_congruence(logic_eq_symmetry(eq),neg(set_in(b,ctx_lift(rim)))));

  Theorem core=radius_subset_member(range,c->kernel,x,tailSupport,logic_and_right(logic_assume(d)));
  Theorem apart=source_chord_tail_apart(c,w,x,core,subband);
  Symbol liveFace=term(c->face,p->m,x);
  Theorem separated=fol_rewrite(apart,set_disjoint_definition(liveFace,rim));
  Theorem live=logic_and_left(source_chord_kernel_fields(c,x,core));
  Theorem self=apply(fact(s,"orbit-self",pair(p->darts,p->face),x,d),live);
  Theorem onFace=fol_rewrite_reverse(self,proof_congruence(sets.In,proof_refl(x),opened(c->face,p->m,x)));
  Theorem other=apply(fol_all_eliminate(separated,x),onFace);
  Theorem each=logic_or_cases(cases,fol_align_conclusion(off,row.y),fol_align_conclusion(other,row.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(each)),definition);
}

static Theorem source_chord_path_faces(const SourceChord *c,Symbol all,Symbol w,Symbol head,Symbol tail,Theorem contained,Theorem subband){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(contained)->x,i=fol_witness(all,false),arc=term(c->cons,head,tail);
  Symbol x=term(p->at,unary(c->normal,arc),i);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem member=apply(perimeter_list(s,"list-cons-positive-in-tail",pair(head,tail),i,h),logic_and_right(logic_assume(h)));
  Theorem core=radius_subset_member(perimeter_word_range(s,tail),c->kernel,x,contained,member);
  Theorem away=source_chord_tail_apart(c,w,x,core,subband);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(away,row.y)));
}

static Theorem source_chord_crossing(const SourceChord *c,const SourceChordSide *a,const SourceChordSide *b,Theorem subband){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(subband)->x,x=a->point,y=b->point,head=perimeter_edge(p,x),w=a->word,zero=boolean.False;
  Theorem xLive=logic_and_left(source_chord_kernel_fields(c,x,a->inKernel));
  Theorem seed=source_chord_seed(c,a,x,xLive);
  Theorem seedParts=fol_rewrite(seed,perimeter_selection_member(s,opened(require_map_disk_edge_interior(s),p->m,w),head));
  Theorem args=bool_implications_conjoin(logic_weaken(g,p->patch),bool_implications_conjoin(a->inKernel,b->inKernel));
  Theorem exists=apply(fact(s,"embedding-patch-kernel-radius-path",pair(p->m,p->r),pair(x,y),g),args);
  Symbol tail=fol_witness(get_thm(exists)->y,true),arc=term(c->cons,head,tail);
  Theorem rows=fol_exists_eliminate(exists),next=logic_and_right(rows),cover=logic_and_right(next),path=logic_and_right(cover);
  Theorem tailSupport=logic_and_left(cover),pathLaw=logic_and_left(path),last=logic_and_right(path);
  Symbol op=require_natural_successor(s),four=zero;
  for(unsigned i=0;i<4;++i)four=unary(op,four);
  Theorem positive=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,four))),set_in(zero,unary(op,four)));
  Theorem active=edge_word_bound(zero,positive,logic_eq_symmetry(logic_and_left(next)));
  Theorem nonempty=set_member_nonempty(unary(c->len,tail),zero,active);
  Theorem lastIn=apply(perimeter_list(s,"list-last-or-member",tail,head,g),nonempty);
  Symbol range=perimeter_word_range(s,tail),points=perimeter_word_range(s,arc),binder=context.Bvar0;
  Theorem end=rewrite(lastIn,logic_eq_argument(sets.In,last,range,false));
  Theorem show=perimeter_cons_range(s,head,tail,g),unioned=truth(g,set_union_inclusion(set_singleton(head),range,true));
  Theorem subset=rewrite(unioned,fol_object_congruence(logic_eq_symmetry(show),set_subset(ctx_lift(range),binder)));
  Theorem endOfPath=radius_subset_member(range,points,y,subset,end);
  Theorem headOfPath=fol_rewrite_reverse(truth(g,eq_reflexive(head)),set_singleton_membership(head,head));
  headOfPath=fol_rewrite_reverse(logic_or_intro(headOfPath,set_in(head,range),false),set_union2_membership(head,set_singleton(head),range));
  headOfPath=edge_word_bound(head,headOfPath,logic_eq_symmetry(show));
  Theorem law=fact(s,"map-disk-rlink-arc-inside",pair(p->m,pair(w,arc)),head,g);
  ThmBody statement=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And),first=view(statement.y,boolean.And);
  ThmBody faces=view(view(first.y,boolean.And).y,boolean.And);
  Theorem all=source_chord_path_faces(c,faces.x,w,head,tail,tailSupport,subband);
  Theorem separated=source_chord_path_disjoint(c,w,head,tail,tailSupport,logic_and_right(seedParts),subband);
  Theorem geometry=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->planar),
    bool_implications_conjoin(logic_weaken(g,p->plain),a->simple)));
  Theorem witness=bool_implications_conjoin(headOfPath,logic_and_left(seedParts));
  Theorem data=bool_implications_conjoin(pathLaw,bool_implications_conjoin(separated,bool_implications_conjoin(all,witness)));
  Theorem included=apply(law,bool_implications_conjoin(geometry,data));
  return radius_subset_member(points,a->area,y,included,endOfPath);
}

static Theorem source_chord_impossible(SourceChord *c,Symbol z,Theorem off,Theorem mateOff,Theorem nonKernel,Theorem mateNonKernel){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(nonKernel)->x,m=p->m,e=perimeter_edge(p,z),patch=pair(m,p->r),b=context.Bvar0;
  Theorem live=logic_and_left(fol_rewrite(off,set_difference_membership(z,p->darts,p->rim)));
  Theorem mateLive=logic_and_left(fol_rewrite(mateOff,set_difference_membership(e,p->darts,p->rim)));
  Theorem aBand=source_perimeter_band_member(p,z,live,nonKernel),bBand=source_perimeter_band_member(p,e,mateLive,mateNonKernel);
  Theorem active=source_chord_perimeter_active(c,z,aBand);
  Theorem law=apply(fact(s,"embedding-patch-perimeter-edge-ring",patch,Y,g),p->patch);
  Theorem ring=logic_and_right(logic_and_right(law));
  c->validWord=logic_and_left(law);c->simple=logic_and_left(ring);c->bandSame=logic_and_right(ring);
  Theorem disk=apply(fact(s,"embedding-patch-perimeter-edge-disk",patch,Y,g),bool_implications_conjoin(p->patch,active));
  Theorem diskFields=logic_and_right(logic_and_right(disk));
  c->proper=logic_and_left(disk);c->diskSame=logic_and_left(diskFields);c->kernelSame=logic_and_right(diskFields);
  SourceChordEnd a=source_chord_end(c,z,aBand),d=source_chord_end(c,e,bBand);
  SourceChordCut cut=source_chord_cut_view(c,z,a,d,live);
  Theorem edge=source_chord_edge_point(c,z,off,mateOff);
  Symbol pairWords=pair(m,pair(c->word,cut.word));
  Theorem rim=logic_and_left(cut.bounds),length=logic_and_right(cut.bounds);
  Theorem carrier=edge_word_range(&c->edgeWord);
  Theorem rigid=apply(fact(s,"map-disk-rim-invariance",pairWords,Y,g),bool_implications_conjoin(p->valid,bool_implications_conjoin(carrier,rim)));
  Theorem more=logic_and_right(rigid),faces=logic_and_right(more);
  Theorem proper=apply(fact(s,"map-rlink-ring-proper-rim-length",pairWords,Y,g),bool_implications_conjoin(rim,bool_implications_conjoin(length,c->proper)));
  Theorem interior=edge_word_bound(z,edge,logic_and_left(more));
  Theorem geometry=bool_implications_conjoin(p->valid,bool_implications_conjoin(p->planar,bool_implications_conjoin(p->plain,
    bool_implications_conjoin(p->bridgeless,p->connected))));
  Theorem side=bool_implications_conjoin(interior,bool_implications_conjoin(a.face,d.face));
  Theorem chord=bool_implications_conjoin(cut.simple,bool_implications_conjoin(proper,side));
  Theorem data=bool_implications_conjoin(geometry,chord);
  Theorem bothSides=apply(fact(s,"map-snip-chord-cut",m,cut.arguments,g),data);
  Theorem strict=apply(fact(s,"map-snip-chord-cut-strict",m,cut.arguments,g),data);
  Theorem bands=apply(fact(s,"map-snip-chord-cut-bands",m,cut.arguments,g),data);
  Theorem partition=logic_and_right(bothSides),children=logic_and_left(bothSides),diskEq=logic_and_left(rigid);
  SourceChordSide first=source_chord_side(c,&cut,z,logic_and_left(children),partition,logic_and_left(strict),diskEq,true);
  SourceChordSide second=source_chord_side(c,&cut,z,logic_and_right(children),partition,logic_and_right(strict),diskEq,false);
  Theorem core=chain(logic_eq_symmetry(logic_and_right(faces)),c->kernelSame);
  first.inKernel=edge_word_bound(first.point,first.inKernel,core);
  second.inKernel=edge_word_bound(second.point,second.inKernel,core);
  Theorem original=chain(logic_eq_symmetry(logic_and_left(faces)),c->bandSame);
  Symbol band=term(require_map_face_band(s),m,first.word);
  Theorem childBand=rewrite(logic_and_left(bands),fol_object_congruence(original,set_subset(ctx_lift(band),b)));
  Theorem crossed=source_chord_crossing(c,&first,&second,childBand);
  Theorem yLive=logic_and_left(source_chord_kernel_fields(c,second.point,second.inKernel));
  Theorem apart=logic_and_right(apply(fol_all_eliminate(partition,second.point),yLive));
  Theorem clash=bool_implications_conjoin(crossed,second.inArea);
  return logic_contradiction(clash,fol_align_conclusion(apart,neg(get_thm(clash)->y)),boolean.False);
}

static Theorem source_perimeter_chordless(DefinitionState *s,Symbol target){
  const char *const names[]={"embedding-patch-valid","embedding-patch-geometry","map-permutations","orbit-self","orbit-equal",
    "embedding-patch-perimeter-edge-ring","embedding-patch-perimeter-edge-disk","embedding-patch-source-disk-nonempty",
    "embedding-patch-kernel-radius-path","map-edge-face-distinct","map-rlink-ring-reroot-at","map-disk-rim-invariance",
    "map-rlink-ring-proper-rim-length","map-snip-chord-cut","map-snip-chord-cut-strict","map-snip-chord-cut-bands",
    "map-disk-edge-closed","map-face-band-complement","map-disk-rlink-arc-inside","permutation-closed-carrier"};
  for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  const char *const lists[]={"list-map-valid","list-map-image","list-map-length","to-list-identity","to-list-valid","list-length-normalized",
    "list-length-natural","list-cons-valid","list-concat-valid","list-concat-image","list-first-matching-split","list-cons-concat",
    "list-last-or-member","list-cons-positive-in-tail"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-zero-order"));
  (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);
  Symbol natural=require_natural(s),ord=require_ordinal(s),op=require_map_ring_kernel(s),band=require_map_face_band(s);
  Symbol simple=require_map_simple_rlink_ring(s),cons=require_list_cons(s),cat=require_list_concat(s),len=require_list_length(s);
  Symbol norm=require_to_list(s),face=require_map_face_orbit(s),nodeArea=require_map_disk_node_region(s),edgeArea=require_map_disk_edge_interior(s);
  Symbol strict=require_map_disk_face_interior(s),m=p0(X),r=p1(X);
  FolOperator ops[]={{require_map_embeddable(s),0,2},{require_map_patch_geometry(s),0,2},{require_map_simple_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_bridgeless(s),0,1},{require_map_connected(s),0,1},
    {require_graph_apply(s),0,2},{require_finite(s),0,1},{require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},
    {require_function_image(s),0,1},{require_list_map(s),2,2},{require_is_list(s),0,1},
    {require_list_last_or(s),0,2},{require_map_rlink(s),0,2},{require_list_path(s),2,2},{require_natural_successor(s),0,1},
    {require_map_proper_ring(s),0,2},{require_closed_under(s),0,2},{require_select(s),2,2},{require_intersection(s),0,2},
    {natural,0,1},{ord,0,1},{op,0,2},{band,0,2},{simple,0,2},{cons,0,2},{cat,0,2},{len,0,1},{norm,0,1},
    {face,0,2},{nodeArea,0,2},{edgeArea,0,2},{strict,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl),arms=view(law.y,boolean.Or);
  Symbol g=both(both(law.x,neg(arms.x)),neg(arms.y)),yes=both(law.x,arms.x),no=both(law.x,neg(arms.x)),other=both(no,arms.y);
  Theorem all=logic_assume(g),premises=logic_extract(g,law.x),points=logic_and_right(premises);
  EmbeddingPerimeter p=embedding_perimeter(s,m,r,logic_and_left(premises));
  EmbeddingEdgeWord word=embedding_edge_word(&p);
  SourceChord c={.p=&p,.edgeWord=word,.kernel=term(op,m,r),.off=set_difference(p.darts,p.rim),.band=term(band,m,r),
    .word=word.word,
    .cons=cons,.cat=cat,.len=len,.normal=norm,.face=face};
  Theorem first=logic_or_intro(logic_and_right(logic_assume(yes)),arms.y,false);
  Theorem second=logic_or_intro(logic_and_right(logic_assume(other)),arms.x,true);
  Theorem impossible=source_chord_impossible(&c,Y,logic_and_left(points),logic_and_right(points),logic_extract(g,neg(arms.x)),logic_and_right(all));
  Theorem fail=logic_contradiction(impossible,truth(g,proof_symm(boolean_equation(neg(boolean.False),boolean.True,0,NULL))),law.y);
  Theorem end=logic_or_cases(truth(no,proof_symm(bool_or_complement(arms.y))),second,fail);
  Theorem result=logic_or_cases(truth(law.x,proof_symm(bool_or_complement(arms.x))),first,end);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}
