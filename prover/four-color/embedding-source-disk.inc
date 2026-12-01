static Theorem edge_word_mate_on_original(const EmbeddingEdgeWord *w,Symbol x,Theorem in){
  const EmbeddingPerimeter *p=w->p;
  Symbol b=context.Bvar0;
  Theorem exists=edge_word_has_image(w,x,in);
  Symbol a=fol_witness(get_thm(exists)->y,true),e=perimeter_edge(p,a);
  Theorem data=fol_exists_eliminate(exists),on=logic_and_left(data);
  Theorem same=fol_align_conclusion(logic_and_right(data),eq_value(x,e));
  Theorem move=fol_object_congruence(same,term(p->at,ctx_lift(p->edge),b));
  Theorem back=perimeter_edge_returns(p,a,perimeter_dart(p,a,on));
  return rewrite(on,logic_eq_argument(sets.In,logic_eq_symmetry(chain(move,back)),p->rim,false));
}

static Theorem edge_word_avoids_original(const EmbeddingEdgeWord *w,Symbol x,Theorem in){
  const EmbeddingPerimeter *p=w->p;
  Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem exists=edge_word_has_image(w,x,in);
  Symbol a=fol_witness(get_thm(exists)->y,true);
  Theorem data=fol_exists_eliminate(exists),on=logic_and_left(data);
  Theorem law=apply(fact(p->s,"embedding-patch-perimeter-edge-off",pair(p->m,p->r),a,g),
    bool_implications_conjoin(logic_weaken(g,p->patch),on));
  Theorem same=fol_align_conclusion(logic_and_right(data),eq_value(x,perimeter_edge(p,a)));
  return rewrite(law,fol_object_congruence(logic_eq_symmetry(same),neg(set_in(b,ctx_lift(p->rim)))));
}

static Theorem edge_word_proper(const EmbeddingEdgeWord *w,Theorem simple,Theorem active){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(active)->x,z=boolean.False,q=w->word;
  Theorem has=perimeter_list(s,"list-length-normalized",p->r,Y,g);
  Theorem original=edge_word_bound(z,active,logic_eq_symmetry(has));
  Theorem nonempty=edge_word_bound(z,original,logic_eq_symmetry(w->normalLength));
  Theorem count=bool_implications_conjoin(p->bridgeless,bool_implications_conjoin(simple,nonempty));
  Theorem lower=apply(fact(s,"map-rlink-ring-two-positions",pair(p->m,q),Y,g),count);
  Theorem def=opened(require_map_proper_ring(s),p->m,q);
  ThmBody shape=view(get_thm(def)->f,boolean.And);
  Symbol all=shape.y,x=fol_witness(all,false),e=perimeter_edge(p,x),pairSet=set_upair(x,e);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),test=eq_value(w->range,pairSet),k=both(h,test);
  Theorem on=fol_align_conclusion(logic_extract(k,row.x),set_in(x,w->range));
  Theorem mate=edge_word_mate_on_original(w,x,on);
  Theorem member=fol_rewrite_reverse(logic_or_intro(truth(k,eq_reflexive(e)),eq_value(e,x),true),set_upair_membership(e,x,e));
  Theorem included=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(k))),e,true));
  Theorem no=edge_word_avoids_original(w,e,included);
  Theorem bad=logic_contradiction(mate,fol_align_conclusion(no,neg(get_thm(mate)->y)),boolean.False);
  Theorem off=fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(off,row.y)));
  return fol_rewrite_reverse(bool_implications_conjoin(fol_align_conclusion(lower,shape.x),rows),def);
}

static Theorem source_disk_darts(const EmbeddingPerimeter *p,Symbol disk,Symbol r,Symbol g){
  DefinitionState *s=p->s;
  Theorem def=opened(require_map_disk_node_region(s),p->m,r);
  ThmBody selected=view(get_thm(def)->f,require_select(s));
  Theorem bound=truth(g,set_select_subset(selected.x,selected.y));
  Theorem equation=proof_congruence(sets.Subset,def,proof_refl(p->darts));
  return fol_align_conclusion(fol_rewrite_reverse(bound,equation),set_subset(disk,p->darts));
}

static Theorem source_disk_complement_of_rim(const EmbeddingPerimeter *p,Symbol q,Theorem rim){
  Symbol g=get_thm(rim)->x,D=p->darts,R=p->rim,m=p->m,disk=term(require_map_disk_node_region(p->s),m,q);
  Symbol off=set_difference(D,R),x=set_subset_witness(disk,off);
  Theorem bounded=source_disk_darts(p,disk,q,g);
  Symbol h=both(g,set_in(x,disk)),test=set_in(x,R),k=both(h,test);
  Theorem inside=logic_and_right(logic_assume(h)),live=radius_subset_member(disk,D,x,bounded,inside);
  Theorem in=logic_and_right(logic_assume(k));
  Theorem opposite=rewrite(in,logic_eq_argument(sets.In,logic_weaken(k,rim),x,true));
  Theorem notInside=logic_and_right(fol_rewrite(opposite,set_difference_membership(x,D,disk)));
  Theorem rejected=logic_contradiction(logic_weaken(k,inside),fol_align_conclusion(notInside,neg(get_thm(inside)->y)),boolean.False);
  Theorem without=fol_rewrite(logic_curry(rejected),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem covered=fol_rewrite_reverse(bool_implications_conjoin(live,without),set_difference_membership(x,D,R));
  Theorem first=set_subset_intro(disk,off,logic_curry(covered));

  x=set_subset_witness(off,disk);h=both(g,set_in(x,off));test=set_in(x,disk);k=both(h,neg(test));
  Symbol yes=both(h,test);
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(x,D,R));
  Theorem outside=bool_implications_conjoin(logic_weaken(k,logic_and_left(parts)),logic_and_right(logic_assume(k)));
  Theorem e=fol_rewrite_reverse(outside,set_difference_membership(x,D,disk));
  Theorem old=fol_align_conclusion(rewrite(e,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(k,rim)),x,true)),set_in(x,R));
  Theorem impossible=logic_contradiction(old,fol_align_conclusion(logic_weaken(k,logic_and_right(parts)),neg(get_thm(old)->y)),test);
  Theorem known=logic_or_cases(truth(h,proof_symm(bool_or_complement(test))),logic_and_right(logic_assume(yes)),impossible);
  Theorem second=set_subset_intro(off,disk,logic_curry(known));
  return fol_rewrite(bool_implications_conjoin(first,second),set_extensionality(disk,off));
}

static Theorem source_disk_original_band(const EmbeddingPerimeter *p,Symbol x,Theorem on){
  DefinitionState *s=p->s;
  Symbol g=get_thm(on)->x,op=require_map_face_orbit(s);
  Theorem self=apply(fact(s,"orbit-self",pair(p->darts,p->face),x,g),perimeter_dart(p,x,on));
  Theorem form=proof_congruence(sets.In,proof_refl(x),opened(op,p->m,x));
  Theorem same=fol_rewrite_reverse(self,form);
  Theorem band=perimeter_band_member(p,p->r,x);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(band)->f,x,bool_implications_conjoin(on,same)),band);
}

static Theorem source_disk_kernel_region(const EmbeddingPerimeter *p,Symbol q,Theorem diskIsOff,Theorem bandSame){
  DefinitionState *s=p->s;
  Symbol g=get_thm(diskIsOff)->x,b=context.Bvar0,m=p->m,D=p->darts,R=p->rim,r=p->r,off=set_difference(D,R);
  Symbol strictOp=require_map_disk_face_interior(s),area=term(strictOp,m,q),K=term(require_map_ring_kernel(s),m,r);
  Theorem strictDef=opened(strictOp,m,q),kernelDef=opened(require_map_ring_kernel(s),m,r);
  Symbol x=set_subset_witness(area,K),h=both(g,set_in(x,area));
  Theorem data=fol_rewrite(logic_and_right(logic_assume(h)),perimeter_selection_member(s,strictDef,x));
  Theorem on=rewrite(logic_and_left(data),logic_eq_argument(sets.In,logic_weaken(h,diskIsOff),x,true));
  Theorem offRim=fol_rewrite(on,set_difference_membership(x,D,R));
  Theorem cast=fol_object_congruence(logic_weaken(h,bandSame),neg(set_in(ctx_lift(x),b)));
  Theorem noBand=rewrite(logic_and_right(data),cast);
  Theorem kernel=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(offRim),noBand),perimeter_selection_member(s,kernelDef,x));
  Theorem first=set_subset_intro(area,K,logic_curry(kernel));

  x=set_subset_witness(K,area);h=both(g,set_in(x,K));
  Theorem fields=fol_rewrite(logic_and_right(logic_assume(h)),perimeter_selection_member(s,kernelDef,x));
  Symbol test=set_in(x,R),k=both(h,test);
  Theorem band=source_disk_original_band(p,x,logic_and_right(logic_assume(k)));
  Theorem bad=logic_contradiction(band,fol_align_conclusion(logic_weaken(k,logic_and_right(fields)),neg(get_thm(band)->y)),boolean.False);
  Theorem notRim=fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem raw=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(fields),notRim),set_difference_membership(x,D,R));
  Theorem member=fol_align_conclusion(raw,set_in(x,off));
  Theorem within=rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,diskIsOff)),x,true));
  Theorem erase=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,bandSame)),neg(set_in(ctx_lift(x),b)));
  Theorem out=fol_rewrite_reverse(bool_implications_conjoin(within,rewrite(logic_and_right(fields),erase)),perimeter_selection_member(s,strictDef,x));
  Theorem second=set_subset_intro(K,area,logic_curry(out));
  return fol_rewrite(bool_implications_conjoin(first,second),set_extensionality(area,K));
}

static Theorem edge_word_double_image(const EmbeddingEdgeWord *w){
  const EmbeddingPerimeter *p=w->p;
  Symbol g=get_thm(p->patch)->x,twice=set_image(w->range,w->body);
  Symbol x=set_subset_witness(twice,p->rim),h=both(g,set_in(x,twice));
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),set_image_membership(x,w->range,w->body));
  Symbol y=fol_witness(get_thm(exists)->y,true);
  Theorem data=fol_exists_eliminate(exists),same=fol_align_conclusion(logic_and_right(data),eq_value(x,perimeter_edge(p,y)));
  Theorem old=edge_word_mate_on_original(w,y,logic_and_left(data));
  Theorem earlier=rewrite(old,logic_eq_argument(sets.In,logic_eq_symmetry(same),p->rim,false));
  Theorem first=set_subset_intro(twice,p->rim,logic_curry(earlier));

  x=set_subset_witness(p->rim,twice);h=both(g,set_in(x,p->rim));
  Theorem on=logic_and_right(logic_assume(h)),mate=edge_word_at_image(w,x,on);
  y=perimeter_edge(p,x);
  Theorem back=perimeter_edge_returns(p,x,perimeter_dart(p,x,on));
  Theorem image=set_image_membership(x,w->range,w->body);
  Theorem chose=fol_exists_intro(get_thm(image)->f,y,bool_implications_conjoin(mate,logic_eq_symmetry(back)));
  Theorem second=set_subset_intro(p->rim,twice,logic_curry(fol_rewrite_reverse(chose,image)));
  return fol_rewrite(bool_implications_conjoin(first,second),set_extensionality(twice,p->rim));
}

static Theorem edge_word_mirror_range(const EmbeddingEdgeWord *w,Symbol mirror){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(p->patch)->x,norm=require_to_list(s),image=require_function_image(s),b=context.Bvar0;
  Theorem typed=logic_and_left(fact(s,"ring-mirror-shape",p->m,w->word,g));
  Theorem identity=apply(perimeter_list(s,"to-list-identity",mirror,Y,g),typed);
  Theorem current=fol_object_congruence(identity,unary(image,b));
  Theorem mirrorImage=fact(s,"ring-mirror-range",p->m,w->word,g);
  Symbol rim=unary(image,unary(norm,mirror));
  return fol_align_conclusion(chain(chain(current,mirrorImage),edge_word_double_image(w)),eq_value(rim,p->rim));
}

static Theorem source_disk_reverse_seeds(const EmbeddingEdgeWord *w,Symbol all,Symbol reverseRim,Theorem range){
  const EmbeddingPerimeter *p=w->p;
  Symbol g=get_thm(range)->x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,reverseRim));
  Theorem on=rewrite(in,logic_eq_argument(sets.In,logic_weaken(h,range),x,true));
  Symbol inv=unary(require_inverse(p->s),p->node);
  Theorem seed=perimeter_closed_value(p,p->rim,inv,x,perimeter_node_inverse(p,x,on),on);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(seed,row.y)));
}

static Theorem source_disk_reverse_steps(const EmbeddingEdgeWord *w,Symbol mirror,Symbol all,Theorem range){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(range)->x,z=fol_witness(all,false),x=p0(z),link=require_map_disk_link(s);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),step=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),step.x);
  Theorem edge=fol_rewrite(logic_and_right(logic_assume(h)),opened(link,pair(p->m,mirror),z));
  Theorem from=logic_and_left(logic_extract(h,row.x));
  Theorem rim=rewrite(from,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,range)),x,true));
  Theorem denied=fol_align_conclusion(logic_and_left(edge),neg(get_thm(rim)->y));
  Theorem result=logic_contradiction(rim,denied,step.y);
  return fol_all_intro(all,logic_curry(logic_curry(result)));
}

static Theorem source_disk_reverse_region(const EmbeddingEdgeWord *w,Symbol mirror,Theorem range){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(range)->x,m=p->m,data=pair(m,mirror),b=context.Bvar0;
  Symbol reverseRim=unary(require_function_image(s),unary(require_to_list(s),mirror));
  Symbol region=term(require_map_disk_node_region(s),m,mirror);
  Theorem least=fact(s,"map-disk-node-least",data,p->rim,g);
  ThmBody premises=view(view(get_thm(least)->y,boolean.Impl).x,boolean.And);
  Theorem seeds=source_disk_reverse_seeds(w,premises.x,reverseRim,range);
  Theorem steps=source_disk_reverse_steps(w,mirror,premises.y,range);
  Theorem covered=apply(least,bool_implications_conjoin(seeds,steps));
  Theorem carrier=rewrite(p->range,fol_object_congruence(logic_eq_symmetry(range),set_subset(b,ctx_lift(p->darts))));
  Theorem bounds=apply(fact(s,"map-disk-node-closed",data,Y,g),bool_implications_conjoin(p->valid,carrier));
  Theorem rimSubtype=rewrite(logic_and_left(bounds),fol_object_congruence(range,set_subset(b,ctx_lift(region))));
  return fol_rewrite(bool_implications_conjoin(covered,rimSubtype),set_extensionality(region,p->rim));
}

static Theorem source_perimeter_disk(const EmbeddingPerimeter *p,Theorem active){
  DefinitionState *s=p->s;
  Symbol g=get_thm(active)->x,m=p->m;
  EmbeddingEdgeWord w=embedding_edge_word(p);
  Theorem facts=apply(fact(s,"embedding-patch-perimeter-edge-ring",pair(m,p->r),Y,g),p->patch);
  Theorem rings=logic_and_right(logic_and_right(facts));
  Theorem simple=logic_and_left(rings),proper=edge_word_proper(&w,simple,active);
  Symbol mirror=term(require_map_mirror_ring(s),m,w.word),region=term(require_map_disk_node_region(s),m,w.word);
  Theorem range=edge_word_mirror_range(&w,mirror);
  Theorem outer=source_disk_reverse_region(&w,mirror,range);
  Theorem geometry=bool_implications_conjoin(p->valid,bool_implications_conjoin(p->planar,bool_implications_conjoin(p->plain,
    bool_implications_conjoin(p->connected,bool_implications_conjoin(simple,proper)))));
  Theorem reversed=apply(fact(s,"map-snip-reverse-cut",pair(m,w.word),Y,g),geometry);
  Theorem rim=fol_align_conclusion(chain(logic_eq_symmetry(outer),reversed),eq_value(p->rim,set_difference(p->darts,region)));
  Theorem disk=source_disk_complement_of_rim(p,w.word,rim);
  Theorem kernel=source_disk_kernel_region(p,w.word,disk,logic_and_right(rings));
  return bool_implications_conjoin(proper,bool_implications_conjoin(range,bool_implications_conjoin(disk,kernel)));
}
