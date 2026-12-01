typedef struct {
  const ReverseSides *side;
  const ReverseCut *seam;
  Symbol w,n,opposite,back,diskColor,remColor,word[2];
  Theorem oppositeTyped,backTyped,oppositeLength,backLength,positions,coloring;
  bool extended;
} ReverseTrace;

static Theorem reverse_trace_boundary_value(const DiskRegion *v,Symbol ring,Symbol k,Symbol i,Theorem in){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,clamp=require_to_four_color(s);
  Symbol colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),normal=unary(v->normal,ring);
  Symbol body=unary(clamp,term(v->at,ctx_lift(k),b)),mapped=term(require_list_map(s),ring,body);
  Theorem def=opened(colors,ring,k),shape=proof_trans(def,fol_equal(get_thm(def)->f,mapped));
  Theorem actual=exact(g,proof_congruence(v->at,shape,proof_refl(i)));
  Theorem value=apply(list(s,"list-map-value",pair(ring,i),body,g),in);
  Theorem at=exact(g,fol_value(term(v->at,normal,i),body));
  return chain(chain(actual,value),at);
}

static Theorem reverse_trace_boundary_shape(const DiskRegion *v,Symbol ring,Symbol k,Symbol g){
  DefinitionState *s=v->s;Symbol b=context.Bvar0,clamp=require_to_four_color(s);
  Symbol colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  Symbol body=unary(clamp,term(v->at,ctx_lift(k),b)),mapped=term(require_list_map(s),ring,body);
  Theorem def=opened(colors,ring,k),read=proof_trans(def,fol_equal(get_thm(def)->f,mapped));
  Theorem lengths=exact(g,proof_diagonal_congruence(v->len,read));
  Theorem length=chain(lengths,list(s,"list-map-length",ring,body,g));
  Theorem typed=list(s,"list-map-valid",ring,body,g);
  Theorem toWord=fol_object_congruence(exact(g,proof_symm(read)),unary(require_is_list(s),b));
  return bool_implications_conjoin(rewrite(typed,toWord),length);
}

static Theorem reverse_boundary_clamp(const ReverseTrace *c,const DiskRegion *v,Symbol x,Symbol p,Theorem xIn,Theorem pN,
                                      Theorem samePoint){
  const ReverseSides *u=c->side;DefinitionState *s=v->s;
  Symbol g=get_thm(xIn)->x,b=context.Bvar0,clamp=require_to_four_color(s);
  if(c->extended){
    Theorem read=reverse_extended_read(u,c->diskColor,x,xIn);
    return chain(read,fol_object_congruence(samePoint,unary(clamp,term(v->at,ctx_lift(c->diskColor),b))));
  }
  Symbol F=require_map_face_orbit(s),repP=term(u->representative,v->data,p);
  Theorem remP=disk_bounded_member(p,v->region,u->rem.darts,u->diskInRem,pN);
  Theorem diskP=move_set(p,pN,logic_eq_symmetry(logic_weaken(g,u->diskCarrier)));
  SnipFaceSpace space=snip_face_space(&u->disk,g);
  Theorem raw=apply(fact(s,"orbit-self",space.space,p,g),diskP);
  Theorem self=move_set(p,raw,exact(g,proof_symm(snip_face_view(&space,p))));
  Theorem fix=reverse_rep_fixed(u,p,pN);
  Theorem point=move_point(term(F,u->disk.m,p),self,logic_eq_symmetry(fix));
  Theorem classChange=fol_object_congruence(logic_eq_symmetry(samePoint),term(F,ctx_lift(u->disk.m),b));
  Theorem disk=move_set(repP,point,classChange);
  Theorem law=reverse_color_pull_law(u,x,p,xIn,remP);
  Theorem rem=rewrite(disk,logic_eq_symmetry(law));
  return logic_eq_symmetry(reverse_color_faces(&u->rem,c->remColor,x,p,c->coloring,xIn,rem));
}

static Theorem reverse_trace_alignment(Symbol i,Symbol g,void *payload){
  const ReverseTrace *c=payload;const ReverseSides *u=c->side;const DiskRegion *v=u->v;DefinitionState *s=v->s;
  Symbol b=context.Bvar0,w=c->w,n=c->n,rev=require_color_reverse_index(s),l=unary(v->len,c->opposite);
  Symbol oldP=term(rev,l,cut_cyclic_next(s,l,term(rev,l,i))),j=term(rev,n,cut_cyclic_next(s,n,term(rev,n,i)));
  Symbol x=term(v->at,w,j),p=term(v->at,w,i),ex=term(v->at,v->edge,x);
  Theorem position=logic_extract(g,set_in(i,unary(v->len,c->word[0])));
  Theorem diskShape=reverse_trace_boundary_shape(v,v->r,c->diskColor,g);
  Theorem iOld=move_set(i,position,logic_and_right(diskShape));
  Theorem iIn=move_set(i,iOld,logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)));
  Theorem predecessor=apply(fact(s,"ring-cyclic-inverse",w,i,g),iIn);
  Theorem jIn=logic_and_left(predecessor),advance=logic_and_left(logic_and_right(predecessor));
  Theorem iOpp=move_set(i,iIn,logic_eq_symmetry(logic_weaken(g,c->oppositeLength)));
  Theorem back=apply(fact(s,"ring-rotate-back-at",c->opposite,i,g),iOpp);
  Theorem normal=apply(list(s,"to-list-identity",c->opposite,Y,g),logic_weaken(g,c->oppositeTyped));
  Symbol prev=term(rev,b,cut_cyclic_next(s,b,term(rev,b,ctx_lift(i))));
  Theorem shift=fol_object_congruence(logic_weaken(g,c->oppositeLength),prev);
  Theorem edge=apply(fol_all_eliminate(logic_weaken(g,c->positions),j),jIn);
  Theorem rightPoint=chain(chain(chain(back,cut_graph_agreement(v,oldP,normal)),
    fol_object_congruence(shift,term(v->at,ctx_lift(c->opposite),b))),edge);

  Theorem validWord=list(s,"to-list-valid",v->r,Y,g);
  Theorem xR=list_index_range(s,w,j,validWord,jIn),pR=list_index_range(s,w,i,validWord,iIn);
  Theorem xPrime=reverse_cut_edge_rim(c->seam,0,x,xR);
  Symbol R=u->R,N=v->region,D=u->rem.darts;
  Theorem rSub=rewrite(truth(g,set_union_inclusion(N,R,true)),
    fol_object_congruence(logic_eq_symmetry(logic_weaken(g,u->cover)),set_subset(ctx_lift(R),b)));
  Theorem live=disk_bounded_member(ex,R,D,rSub,xPrime);
  Theorem info=reverse_side_representative(u,ex,live);
  Theorem same=apply(logic_and_right(logic_and_right(info)),xPrime);
  Theorem xD=disk_bounded_member(x,v->rim,v->darts,c->seam->rimBelow[0],xR);
  Theorem twice=reverse_cut_edge_twice(c->seam,x,xD);
  Symbol G=unary(require_ring_cyclic_successor(s),v->r);
  Theorem second=fol_object_congruence(twice,term(v->at,ctx_lift(G),b));
  ReverseGeometry geometry=reverse_geometry(logic_weaken(g,u->base));
  Theorem order=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),geometry.simple);
  Theorem step=apply(fol_all_eliminate(logic_and_right(logic_and_right(order)),j),jIn);
  Theorem lands=chain(step,fol_object_congruence(advance,term(v->at,ctx_lift(w),b)));
  Theorem point=chain(chain(same,second),lands);
  Theorem closed=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(geometry.valid,logic_weaken(g,c->seam->rimBelow[0])));
  Theorem pN=disk_bounded_member(p,v->rim,N,logic_and_left(closed),pR);
  Theorem color=reverse_boundary_clamp(c,v,ex,p,live,pN,point);

  Theorem left=reverse_trace_boundary_value(v,v->r,c->diskColor,i,iOld);
  Theorem iBack=move_set(i,iIn,logic_eq_symmetry(logic_weaken(g,c->backLength)));
  Theorem right=reverse_trace_boundary_value(v,c->back,c->remColor,i,iBack);
  Theorem backNormal=apply(list(s,"to-list-identity",c->back,Y,g),logic_weaken(g,c->backTyped));
  Theorem normalized=chain(cut_graph_agreement(v,i,backNormal),rightPoint);
  Symbol value=unary(require_to_four_color(s),term(v->at,ctx_lift(c->remColor),b));
  Theorem shifted=fol_object_congruence(normalized,value);
  return chain(left,logic_eq_symmetry(chain(chain(right,shifted),color)));
}

static Theorem reverse_trace_words(const ReverseSides *u,Symbol sourceColor,Theorem coloring,bool extension){
  const DiskRegion *v=u->v;DefinitionState *s=v->s;
  Symbol g=get_thm(coloring)->x,w=unary(v->normal,v->r),n=unary(v->len,w);
  Symbol colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol opposite=unary(rev,unary(v->normal,u->rem.r)),back=unary(require_ring_rotate_back(s),opposite);
  Symbol diskColor=sourceColor,remColor=extension?term(require_map_snip_reverse_extend_coloring(s),v->data,sourceColor):sourceColor;
  Theorem original=fact(s,"map-snip-reverse-boundary",v->data,Y,g);
  Theorem length=logic_and_left(logic_and_right(original));
  Theorem shape=fact(s,"ring-rotate-back-shape",opposite,Y,g),newLength=chain(logic_and_right(shape),length);
  Symbol diskWord=term(colors,v->r,diskColor),remWord=term(colors,back,remColor);
  Theorem left=reverse_trace_boundary_shape(v,v->r,diskColor,g),right=reverse_trace_boundary_shape(v,back,remColor,g);
  Theorem names=chain(logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)),logic_eq_symmetry(newLength));
  Theorem lengths=chain(chain(logic_and_right(left),names),logic_eq_symmetry(logic_and_right(right)));
  ReverseCut seam=reverse_seam_data(v,logic_weaken(g,u->base));
  ReverseTrace c={.side=u,.seam=&seam,.w=w,.n=n,.opposite=opposite,.back=back,.diskColor=diskColor,.remColor=remColor,
    .word={diskWord,remWord},.oppositeTyped=logic_and_left(original),.backTyped=logic_and_left(shape),
    .oppositeLength=length,.backLength=newLength,.positions=logic_and_right(logic_and_right(original)),.coloring=coloring,.extended=extension};
  Theorem eq=list_extensionality(s,diskWord,remWord,logic_and_left(left),logic_and_left(right),lengths,reverse_trace_alignment,&c);
  return eq;
}

static Theorem reverse_trace_realization(const ReverseSides *c,Symbol back,Symbol trace,Theorem source,bool extension){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(source)->x,b=context.Bvar0,op=require_map_trace_realized(s),colorTrace=require_color_trace(s);
  Symbol side[2]={pair(c->disk.m,v->r),pair(c->rem.m,back)};
  Theorem in=fol_rewrite(source,opened(op,side[!extension],trace));
  Symbol k=fol_witness(get_thm(in)->y,true);
  Theorem witness=fol_exists_eliminate(in),coloring=logic_and_left(witness),oldTrace=logic_and_right(witness);
  const char *law=extension?"map-snip-reverse-extend-coloring":"map-snip-reverse-restrict-coloring";
  Theorem proof=apply(fact(s,law,v->data,k,g),bool_implications_conjoin(logic_weaken(g,c->base),coloring));
  Theorem words=reverse_trace_words(c,k,coloring,extension);
  Theorem alignment=fol_object_congruence(extension?words:logic_eq_symmetry(words),unary(colorTrace,b));
  Theorem same=chain(oldTrace,alignment);
  Symbol k1=extension?term(require_map_snip_reverse_extend_coloring(s),v->data,k):k;
  Theorem def=opened(op,side[extension],trace);
  Theorem result=fol_exists_intro(get_thm(def)->f,k1,bool_implications_conjoin(proof,same));
  return fol_rewrite_reverse(result,def);
}

static Theorem snip_reverse_cotrace(const ReverseSides *c,Symbol trace){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->base)->x,rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol back=unary(require_ring_rotate_back(s),unary(rev,unary(v->normal,c->rem.r)));
  Symbol op=require_map_trace_realized(s),in=term(op,pair(c->disk.m,v->r),trace),out=term(op,pair(c->rem.m,back),trace);
  Symbol h=both(g,in),k=both(g,out);
  Theorem first=reverse_trace_realization(c,back,trace,logic_and_right(logic_assume(h)),true);
  Theorem second=reverse_trace_realization(c,back,trace,logic_and_right(logic_assume(k)),false);
  return logic_equivalence(logic_curry(first),logic_curry(second));
}

static Theorem snip_reverse_cotrace_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-snip-disk-valid","map-snip-remainder-valid","map-rlink-ring-reverse","map-snip-reverse-carrier",
    "map-snip-reverse-extend-coloring","map-snip-reverse-restrict-coloring","map-snip-reverse-boundary","map-snip-reverse-representative",
    "map-snip-reverse-face-pull","map-coloring-face-orbit","ring-rotate-back-shape","ring-rotate-back-at","ring-cyclic-inverse",
    "ring-mirror-shape","ring-mirror-range","map-rlink-ring-successor","map-disk-node-closed","orbit-self","map-permutations","permutation-closed-carrier"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","list-length-normalized","list-length-valid","list-map-valid","list-map-length","list-map-value"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_value(s,X,Y,X);
  (void)four_color_member(s,X);
  FolOperator ops[]={{require_map_mirror_ring(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_snip_disk(s),0,2},
    {require_map_snip_reverse_representative(s),0,2},{require_map_snip_reverse_extend_coloring(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_map_coloring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_to_four_color(s),0,1},{require_closed_under(s),0,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},{require_list_length(s),0,1},
    {require_list_map(s),2,2},{require_color_reverse_index(s),0,2},{require_natural_successor(s),0,1},{require_ring_cyclic_successor(s),0,1},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_ring_rotate_back(s),0,1},{four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},
    {require_map_trace_realized(s),0,2},{require_color_trace(s),0,1},{sets.Union2,0,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  ReverseSides u=reverse_sides(&v,logic_assume(rule.x));
  Theorem result=fol_align_conclusion(snip_reverse_cotrace(&u,Y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
