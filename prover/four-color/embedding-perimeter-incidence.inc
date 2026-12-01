typedef struct {
  const EmbeddingPerimeter *p;
  RadiusPath faces;
  Symbol x,clazz,band,kernel,outer,inner;
  Theorem carrier;
} PerimeterIncidences;

typedef struct {
  Symbol y,next,mate,upair;
  Theorem rim,nextRim,clazz,mateClass,distinct;
} PerimeterFace;

static PerimeterIncidences perimeter_incidences(const EmbeddingPerimeter *p,Symbol x){
  DefinitionState *s=p->s;
  Symbol g=get_thm(p->patch)->x,b=context.Bvar0,face=require_map_face_orbit(s),space=pair(p->darts,p->face);
  Symbol clazz=term(face,p->m,x),band=term(require_map_face_band(s),p->m,p->r),kernel=term(require_map_ring_kernel(s),p->m,p->r);
  Symbol edgeBody=term(p->at,ctx_lift(p->edge),b),outerTest=set_in(edgeBody,ctx_lift(band)),innerTest=set_in(edgeBody,ctx_lift(kernel));
  RadiusPath faces={.p=p,.faceOrbit=face,.faceSpace=space};
  Theorem subset=fact(s,"orbit-subset",space,x,g);
  Theorem carrier=rewrite(subset,fol_object_congruence(logic_eq_symmetry(radius_named_face(&faces,x,g)),set_subset(b,ctx_lift(p->darts))));
  return (PerimeterIncidences){.p=p,.faces=faces,.x=x,.clazz=clazz,.band=band,.kernel=kernel,
    .outer=set_select(clazz,outerTest),.inner=set_select(clazz,innerTest),.carrier=carrier};
}

static Theorem perimeter_incidence_member(const PerimeterIncidences *c,Symbol z,bool inner){
  return perimeter_selection_member(c->p->s,proof_refl(inner?c->inner:c->outer),z);
}

static Theorem perimeter_incidence_live(const PerimeterIncidences *c,Symbol x,Theorem along){
  return radius_subset_member(c->clazz,c->p->darts,x,c->carrier,along);
}

static Theorem perimeter_incidence_self(const PerimeterIncidences *c,Symbol x,Theorem live){
  const EmbeddingPerimeter *p=c->p;
  Symbol g=get_thm(live)->x;
  Theorem raw=apply(fact(p->s,"orbit-self",c->faces.faceSpace,x,g),live);
  return edge_word_bound(x,raw,logic_eq_symmetry(radius_named_face(&c->faces,x,g)));
}

static PerimeterFace perimeter_incidence_face(const PerimeterIncidences *c,Theorem xLive,Theorem outside){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(xLive)->x,b=context.Bvar0,x=c->x;
  Theorem inBand=source_perimeter_band_member(p,x,xLive,outside);
  Theorem hit=fol_rewrite(inBand,perimeter_band_member(p,p->r,x));
  Symbol y=fol_witness(get_thm(hit)->y,true),n=term(p->at,p->node,y),t=perimeter_edge(p,n);
  Theorem fields=fol_exists_eliminate(hit),on=logic_and_left(fields),yLive=perimeter_dart(p,y,on);
  Theorem clazz=logic_eq_symmetry(radius_same_face(&c->faces,y,x,logic_and_right(fields)));
  Theorem closed=perimeter_node_closed(p,y,on);
  Theorem nOn=perimeter_closed_value(p,p->rim,p->node,y,closed,on);
  Theorem off=apply(fact(s,"embedding-patch-perimeter-edge-off",pair(p->m,p->r),n,g),bool_implications_conjoin(p->patch,nOn));
  Theorem tLive=perimeter_edge_live(p,n,perimeter_dart(p,n,nOn));
  Theorem Fy=fol_align_conclusion(logic_and_left(logic_and_right(perimeter_products(p,y,yLive))),eq_value(term(p->at,p->face,t),y));
  Theorem tStep=perimeter_face_step(p,t,tLive);
  Theorem moved=fol_object_congruence(Fy,term(c->faces.faceOrbit,ctx_lift(p->m),b));
  Theorem mateClass=chain(logic_eq_symmetry(tStep),moved);
  Symbol test=eq_value(y,t),h=both(g,test);
  Theorem bad=rewrite(logic_weaken(h,on),logic_eq_argument(sets.In,logic_and_right(logic_assume(h)),p->rim,false));
  Theorem distinct=source_chord_not(test,logic_contradiction(bad,fol_align_conclusion(logic_weaken(h,off),neg(get_thm(bad)->y)),boolean.False));
  return (PerimeterFace){.y=y,.next=n,.mate=t,.upair=set_upair(y,t),.rim=on,.nextRim=nOn,
    .clazz=clazz,.mateClass=mateClass,.distinct=distinct};
}

static Theorem perimeter_incidence_mate_band(const PerimeterIncidences *c,Symbol y,Theorem on){
  const EmbeddingPerimeter *p=c->p;
  Symbol e=perimeter_edge(p,y),f=term(p->at,p->face,e);
  Theorem live=perimeter_dart(p,y,on),inverse=perimeter_node_inverse(p,y,on);
  Theorem faceOn=edge_word_predecessor(p,y,live,on,inverse);
  Theorem orbit=perimeter_face_step(p,e,perimeter_edge_live(p,y,live));
  Theorem self=perimeter_incidence_self(c,e,perimeter_edge_live(p,y,live));
  Theorem actual=edge_word_bound(e,self,logic_eq_symmetry(orbit));
  Theorem rule=perimeter_band_member(p,p->r,e);
  Theorem exists=fol_exists_intro(get_thm(rule)->f,f,bool_implications_conjoin(faceOn,actual));
  return fol_rewrite_reverse(exists,rule);
}

static Theorem perimeter_incidence_contains_pair(const PerimeterIncidences *c,const PerimeterFace *f){
  const EmbeddingPerimeter *p=c->p;
  Symbol y=f->y,n=f->next,t=f->mate,g=get_thm(f->rim)->x;
  Theorem yLive=perimeter_dart(p,y,f->rim),nLive=perimeter_dart(p,n,f->nextRim),tLive=perimeter_edge_live(p,n,nLive);
  Theorem yMember=edge_word_bound(y,perimeter_incidence_self(c,y,yLive),logic_eq_symmetry(f->clazz));
  Theorem tMember=edge_word_bound(t,perimeter_incidence_self(c,t,tLive),chain(f->mateClass,logic_eq_symmetry(f->clazz)));
  Theorem first=bool_implications_conjoin(yMember,perimeter_incidence_mate_band(c,y,f->rim));
  Theorem backward=perimeter_edge_returns(p,n,nLive);
  Theorem mate=rewrite(source_disk_original_band(p,n,f->nextRim),logic_eq_argument(sets.In,logic_eq_symmetry(backward),c->band,false));
  Theorem second=bool_implications_conjoin(tMember,mate);
  Theorem a=fol_rewrite_reverse(first,perimeter_incidence_member(c,y,false));
  Theorem b=fol_rewrite_reverse(second,perimeter_incidence_member(c,t,false));
  return apply(truth(g,set_upair_subset(y,t,c->outer)),bool_implications_conjoin(a,b));
}

static Theorem perimeter_incidence_not_in_kernel(const PerimeterIncidences *c,Symbol x,Theorem inBand){
  const EmbeddingPerimeter *p=c->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(inBand)->x,test=set_in(x,c->kernel),h=both(g,test);
  Theorem read=perimeter_selection_member(s,opened(require_map_ring_kernel(s),p->m,p->r),x);
  Theorem absent=logic_and_right(fol_rewrite(logic_and_right(logic_assume(h)),read));
  Theorem contradiction=logic_contradiction(logic_weaken(h,inBand),fol_align_conclusion(absent,neg(set_in(x,c->band))),boolean.False);
  return source_chord_not(test,contradiction);
}

static Theorem perimeter_incidence_unique(const PerimeterIncidences *c,const PerimeterFace *f,Symbol w,Theorem input,Theorem rest){
  const EmbeddingPerimeter *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(rest)->x,m=p->m,e=perimeter_edge(p,w),r=p->r;
  Theorem separate=fol_rewrite(rest,boolean_equation(neg(term(boolean.Or,eq_value(w,f->y),eq_value(w,f->mate))),
    both(neg(eq_value(w,f->y)),neg(eq_value(w,f->mate))),2,(Symbol[]){eq_value(w,f->y),eq_value(w,f->mate)}));
  Theorem in=logic_and_left(input),eBand=logic_and_right(input),live=perimeter_incidence_live(c,w,in),eLive=perimeter_edge_live(p,w,live);
  Theorem match=radius_same_face(&c->faces,c->x,w,in);
  Theorem toY=chain(logic_eq_symmetry(match),logic_weaken(g,f->clazz));
  Theorem wOn=logic_and_right(logic_assume(both(g,set_in(w,p->rim))));
  Symbol h=get_thm(wOn)->x;
  Theorem nodeFields=bool_implications_conjoin(logic_weaken(h,p->simple),bool_implications_conjoin(wOn,
    bool_implications_conjoin(logic_weaken(h,f->rim),logic_weaken(h,toY))));
  Theorem sameRim=apply(fact(s,"map-simple-node-ring-face-unique",pair(m,r),pair(w,f->y),h),nodeFields);
  Theorem unequal=fol_align_conclusion(logic_weaken(h,logic_and_left(separate)),neg(get_thm(sameRim)->y));
  Theorem wOff=source_chord_not(set_in(w,p->rim),logic_contradiction(sameRim,unequal,boolean.False));

  Symbol test=set_in(e,p->rim);h=both(g,test);
  EmbeddingEdgeWord edgeWord=embedding_edge_word(p);
  Theorem edgeRing=apply(fact(s,"embedding-patch-perimeter-edge-ring",pair(m,r),Y,h),logic_weaken(h,p->patch));
  Theorem ring=logic_and_left(logic_and_right(logic_and_right(edgeRing)));
  Theorem onImage=edge_word_at_image(&edgeWord,e,logic_and_right(logic_assume(h)));
  Theorem wImage=rewrite(onImage,logic_eq_argument(sets.In,logic_weaken(h,perimeter_edge_returns(p,w,live)),edgeWord.range,false));
  Theorem firstImage=edge_word_at_image(&edgeWord,f->next,logic_weaken(h,f->nextRim));
  Theorem toMate=chain(logic_weaken(h,toY),logic_eq_symmetry(logic_weaken(h,f->mateClass)));
  Theorem ringFields=bool_implications_conjoin(ring,bool_implications_conjoin(wImage,bool_implications_conjoin(firstImage,toMate)));
  Theorem eq=apply(fact(s,"map-rlink-ring-face-unique",pair(m,edgeWord.word),pair(w,f->mate),h),ringFields);
  unequal=fol_align_conclusion(logic_weaken(h,logic_and_right(separate)),neg(get_thm(eq)->y));
  Theorem eOff=source_chord_not(test,logic_contradiction(eq,unequal,boolean.False));

  Theorem wSide=fol_rewrite_reverse(bool_implications_conjoin(live,wOff),set_difference_membership(w,p->darts,p->rim));
  Theorem eSide=fol_rewrite_reverse(bool_implications_conjoin(eLive,eOff),set_difference_membership(e,p->darts,p->rim));
  Theorem chord=apply(fact(s,"embedding-patch-source-chordless",pair(m,r),w,g),
    bool_implications_conjoin(logic_weaken(g,p->patch),bool_implications_conjoin(wSide,eSide)));
  Theorem bandDef=perimeter_band_member(p,r,w);
  Theorem yFace=edge_word_bound(w,in,logic_weaken(g,f->clazz));
  Theorem witnessed=fol_exists_intro(get_thm(bandDef)->f,f->y,bool_implications_conjoin(logic_weaken(g,f->rim),yFace));
  Theorem wBand=fol_rewrite_reverse(witnessed,bandDef);
  Theorem wNo=perimeter_incidence_not_in_kernel(c,w,wBand);
  Theorem eNo=perimeter_incidence_not_in_kernel(c,e,eBand);
  Symbol endpoints[]={set_in(w,c->kernel),set_in(e,c->kernel)};
  Theorem none=fol_rewrite(bool_implications_conjoin(wNo,eNo),boolean_equation(both(neg(endpoints[0]),neg(endpoints[1])),
    neg(term(boolean.Or,endpoints[0],endpoints[1])),2,endpoints));
  return logic_contradiction(chord,fol_align_conclusion(none,neg(get_thm(chord)->y)),boolean.False);
}

static Theorem perimeter_incidence_subset(const PerimeterIncidences *c,const PerimeterFace *f){
  Symbol g=get_thm(f->rim)->x,w=set_subset_witness(c->outer,f->upair),test=term(boolean.Or,eq_value(w,f->y),eq_value(w,f->mate));
  Symbol h=both(g,set_in(w,c->outer)),yes=both(h,test),no=both(h,neg(test));
  Theorem point=fol_rewrite(logic_and_right(logic_assume(h)),perimeter_incidence_member(c,w,false));
  Theorem impossible=perimeter_incidence_unique(c,f,w,logic_weaken(no,point),logic_and_right(logic_assume(no)));
  Theorem failed=logic_contradiction(impossible,truth(no,proof_symm(boolean_equation(neg(boolean.False),boolean.True,0,NULL))),test);
  Theorem cases=logic_or_cases(truth(h,proof_symm(bool_or_complement(test))),logic_and_right(logic_assume(yes)),failed);
  Theorem known=fol_rewrite_reverse(cases,set_upair_membership(w,f->y,f->mate));
  return set_subset_intro(c->outer,f->upair,logic_curry(known));
}

static Theorem perimeter_incidence_count(const PerimeterIncidences *c,Theorem live,Theorem outside,Symbol goal){
  DefinitionState *s=c->p->s;
  PerimeterFace f=perimeter_incidence_face(c,live,outside);
  Theorem below=perimeter_incidence_subset(c,&f),above=perimeter_incidence_contains_pair(c,&f);
  Theorem equal=fol_rewrite(bool_implications_conjoin(below,above),set_extensionality(c->outer,f.upair));
  Theorem card=fol_object_congruence(equal,unary(require_nat_cardinality(s),context.Bvar0));
  Theorem count=chain(card,cardinal_distinct_pair_size(s,f.y,f.mate,f.distinct));
  ThmBody shape=view(goal,boolean.And);
  Theorem witness=fol_exists_intro(shape.y,f.y,bool_implications_conjoin(f.rim,bool_implications_conjoin(f.clazz,equal)));
  return bool_implications_conjoin(count,witness);
}
