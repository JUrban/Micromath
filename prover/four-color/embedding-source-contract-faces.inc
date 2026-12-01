static Theorem source_disk_face_membership(const EmbeddingPerimeter *p,Symbol x,Symbol y,Theorem input){
  DefinitionState *s=p->s;
  Symbol g=get_thm(input)->x,m=p->m,r=p->r,b=context.Bvar0,len=require_list_length(s);
  Symbol imageWord=require_map_embedding_disk_rim(s),q=term(imageWord,m,r),face=require_map_face_orbit(s);
  Symbol old=term(face,m,x),nodeRegion=require_map_disk_node_region(s),region=term(nodeRegion,m,q);
  Symbol atom=set_in(boolean.False,unary(len,r)),nonempty=both(g,atom),empty=both(g,neg(atom));
  Theorem other=logic_and_right(input),inX=logic_and_left(input),inY=logic_and_left(other),oldFace=logic_and_right(other);
  Theorem actual=source_disk_branch(p,logic_and_right(logic_assume(nonempty)),true);
  Theorem rim=exact(nonempty,opened(imageWord,m,r));
  Theorem geometry=apply(fact(s,"embedding-patch-perimeter-edge-disk",pair(m,r),Y,nonempty),
    bool_implications_conjoin(logic_weaken(nonempty,p->patch),logic_and_right(logic_assume(nonempty))));
  Theorem source=logic_and_left(logic_and_right(logic_and_right(geometry)));
  Theorem area=fol_object_congruence(rim,term(nodeRegion,ctx_lift(m),b));
  Theorem off=exact(nonempty,proof_symm(opened(require_map_embedding_disk_carrier(s),m,r)));
  Theorem disk=chain(chain(area,source),off);
  Theorem shownX=edge_word_bound(x,logic_weaken(nonempty,inX),logic_eq_symmetry(disk));
  Theorem shownY=edge_word_bound(y,logic_weaken(nonempty,inY),logic_eq_symmetry(disk));
  Theorem edgeRing=apply(fact(s,"embedding-patch-perimeter-edge-ring",pair(m,r),Y,nonempty),logic_weaken(nonempty,p->patch));
  Theorem edgeSimple=logic_and_left(logic_and_right(logic_and_right(edgeRing)));
  Theorem simple=rewrite(edgeSimple,fol_object_congruence(logic_eq_symmetry(rim),
    term(require_map_simple_rlink_ring(s),ctx_lift(m),b)));
  Theorem fields=bool_implications_conjoin(logic_weaken(nonempty,p->valid),bool_implications_conjoin(logic_weaken(nonempty,p->planar),
    bool_implications_conjoin(simple,shownX)));
  Theorem exactCut=apply(fact(s,"map-snip-disk-face-exact",pair(m,q),x,nonempty),fields);
  Theorem displayed=fol_object_congruence(actual,term(face,b,ctx_lift(x)));
  Theorem intersection=chain(displayed,exactCut);
  Theorem inside=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(nonempty,oldFace),shownY),
    set_intersection_membership(y,old,region));
  Theorem left=edge_word_bound(y,inside,logic_eq_symmetry(intersection));
  Theorem emptyDisk=source_disk_branch(p,logic_and_right(logic_assume(empty)),false);
  Theorem emptyFace=fol_object_congruence(emptyDisk,term(face,b,ctx_lift(x)));
  Theorem right=edge_word_bound(y,logic_weaken(empty,oldFace),logic_eq_symmetry(emptyFace));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(atom))),left,fol_align_conclusion(right,get_thm(left)->y));
}

static Theorem source_kernel_mate_off(const EmbeddingPerimeter *p,Symbol x,Theorem kernel){
  DefinitionState *s=p->s;
  Symbol g=get_thm(kernel)->x,m=p->m,r=p->r,e=perimeter_edge(p,x);
  Symbol k=require_map_ring_kernel(s),band=require_map_face_band(s),oldBand=term(band,m,r);
  Symbol in=set_in(e,p->rim),yes=both(g,in),no=both(g,neg(in));
  Theorem fields=fol_rewrite(kernel,perimeter_selection_member(s,opened(k,m,r),x));
  Theorem live=logic_and_left(fields),mateLive=perimeter_edge_live(p,x,live);
  EmbeddingEdgeWord w=embedding_edge_word(p);
  Theorem image=edge_word_at_image(&w,e,logic_and_right(logic_assume(yes)));
  Theorem back=perimeter_edge_returns(p,x,logic_weaken(yes,live));
  Theorem xOn=rewrite(image,logic_eq_argument(sets.In,back,w.range,false));
  Symbol space=pair(p->darts,p->face);
  Theorem self=apply(fact(s,"orbit-self",space,x,yes),logic_weaken(yes,live));
  Theorem named=exact(yes,opened(w.faceOrbit,m,x));
  Theorem inOwn=edge_word_bound(x,self,logic_eq_symmetry(named));
  Theorem seen=perimeter_band_member(p,w.word,x);
  Theorem inImage=fol_rewrite_reverse(fol_exists_intro(get_thm(seen)->f,x,bool_implications_conjoin(xOn,inOwn)),seen);
  Theorem ring=apply(fact(s,"embedding-patch-perimeter-edge-ring",pair(m,r),Y,yes),logic_weaken(yes,p->patch));
  Theorem sameBand=logic_and_right(logic_and_right(logic_and_right(ring)));
  Theorem inOld=edge_word_bound(x,inImage,sameBand);
  Theorem deny=fol_align_conclusion(logic_weaken(yes,logic_and_right(fields)),neg(set_in(x,oldBand)));
  Theorem wrong=logic_contradiction(fol_align_conclusion(inOld,set_in(x,oldBand)),deny,neg(in));
  Theorem away=logic_or_cases(truth(g,proof_symm(bool_or_complement(in))),wrong,logic_and_right(logic_assume(no)));
  Theorem carrier=opened(require_map_embedding_disk_carrier(s),m,r);
  Theorem displayed=perimeter_selection_member(s,carrier,e);
  Theorem actual=bool_implications_conjoin(mateLive,away);
  return fol_rewrite_reverse(fol_align_conclusion(actual,get_thm(displayed)->f),displayed);
}

static Theorem embedding_source_contract_face(DefinitionState *s,Symbol target,bool mate){
  const char *const common[]={"embedding-patch-valid","embedding-patch-geometry","map-permutations","embedding-patch-perimeter-edge-ring"};
  for(unsigned i=0;i<sizeof(common)/sizeof(*common);++i)(void)four_color_finitary_fact(s,common[i],X,Y);
  if(mate){
    const char *const laws[]={"permutation-closed-carrier","orbit-self"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-map-valid","list-map-length","list-map-image","list-length-normalized","to-list-identity","to-list-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  }else{
    (void)four_color_finitary_fact(s,"embedding-patch-perimeter-edge-disk",X,Y);
    (void)four_color_finitary_fact(s,"map-snip-disk-face-exact",X,Y);
  }
  FolOperator ops[]={{require_map_embeddable(s),0,2},{require_map_patch_geometry(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_embedding_disk_rim(s),0,2},{require_map_embedding_disk_carrier(s),0,2},{require_map_embedding_disk_map(s),0,2},
    {require_map_snip_disk(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_face_band(s),0,2},
    {require_map_ring_kernel(s),0,2},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_plain(s),0,1},
    {require_map_simple_ring(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_planar(s),0,1},{require_map_proper_ring(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_list_map(s),2,2},{require_is_list(s),0,1},
    {require_graph_apply(s),0,2},{require_function_image(s),0,1},{require_select(s),2,2},{sets.Image,2,2},
    {require_closed_under(s),0,2},{require_permutation_on(s),0,2},{require_intersection(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(rule.x);
  EmbeddingPerimeter p=embedding_perimeter(s,p0(X),p1(X),logic_and_left(input));
  Theorem result=mate?source_kernel_mate_off(&p,Y,logic_and_right(input)):
    source_disk_face_membership(&p,p0(Y),p1(Y),logic_and_right(input));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}
