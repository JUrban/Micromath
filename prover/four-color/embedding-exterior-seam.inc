static Theorem seam_list(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){return truth(g,list_truth(s,name,a,b));}

static Theorem seam_move_bound(Symbol i,Theorem bound,Theorem equality){
  return rewrite(bound,logic_eq_argument(sets.In,equality,i,true));
}

static Symbol seam_next(DefinitionState *s,Symbol n,Symbol i){
  Symbol j=unary(require_natural_successor(s),i);
  return ite(eq_value(j,n),boolean.False,j);
}

static Symbol seam_back_index(DefinitionState *s,Symbol reverse,Symbol n,Symbol i){
  return term(reverse,n,seam_next(s,n,term(reverse,n,i)));
}

typedef struct {
  DefinitionState *s;
  Symbol m,r,k,w,mirror,boundary,mirrorBoundary,backBoundary,len,n,at,reverseIndex,clamp;
  Theorem validPlain,nodeRing,plainColor,cover,natural,wTyped,mirrorNorm,mirrorLength,boundaryNorm,boundaryLength,backLength;
} MirrorSeam;

static Theorem mirror_seam_index(const MirrorSeam *v,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x;
  Theorem law=fact(v->s,"color-reverse-index-bound",v->n,i,g);
  return logic_and_right(apply(law,bool_implications_conjoin(logic_weaken(g,v->natural),bound)));
}

static Theorem mirror_seam_old_colors(const MirrorSeam *v,Symbol i,Theorem available){
  DefinitionState *s=v->s;Symbol g=get_thm(available)->x,b=context.Bvar0,norm=require_to_list(s),n=v->n,rev=v->reverseIndex;
  Symbol color=v->boundary,C=v->backBoundary,k=term(rev,n,i),j=seam_next(s,n,i),z=term(rev,n,j);
  Theorem nC=logic_weaken(g,v->backLength);
  Theorem iC=seam_move_bound(i,available,logic_eq_symmetry(nC));
  Theorem first=apply(fact(s,"patch-reverse-value",C,i,g),iC);
  Theorem shape=fact(s,"ring-rotate-back-shape",color,Y,g);
  Theorem identity=apply(seam_list(s,"to-list-identity",C,Y,g),logic_and_left(shape));
  Theorem revs=fol_object_congruence(nC,term(rev,b,ctx_lift(i)));
  Symbol before=term(rev,unary(v->len,unary(norm,C)),i);
  Theorem erase=fol_object_congruence(identity,term(v->at,b,ctx_lift(before)));
  Theorem moving=fol_object_congruence(revs,term(v->at,ctx_lift(C),b));
  Theorem kLive=mirror_seam_index(v,i,available);
  Theorem kC=seam_move_bound(k,kLive,logic_eq_symmetry(logic_weaken(g,v->boundaryLength)));
  Theorem read=apply(fact(s,"ring-rotate-back-at",color,k,g),kC);
  Theorem index=fol_object_congruence(logic_weaken(g,v->boundaryLength),seam_back_index(s,rev,b,ctx_lift(k)));
  Theorem twice=apply(fact(s,"ring-reverse-index-involution",n,i,g),bool_implications_conjoin(logic_weaken(g,v->natural),available));
  Theorem cancel=fol_object_congruence(twice,term(rev,ctx_lift(n),seam_next(s,ctx_lift(n),b)));
  Theorem undo=fol_object_congruence(chain(index,cancel),term(v->at,ctx_lift(unary(norm,color)),b));
  Theorem clear=fol_object_congruence(logic_weaken(g,v->boundaryNorm),term(v->at,b,ctx_lift(z)));
  Theorem next=apply(seam_list(s,"list-cyclic-index",v->w,i,g),available);
  Theorem zLive=mirror_seam_index(v,j,next);
  Theorem readSource=apply(fact(s,"boundary-color-value",pair(v->r,v->k),z,g),zLive);
  return chain(chain(chain(chain(first,erase),moving),read),chain(chain(undo,clear),readSource));
}

static Theorem mirror_seam_word_row(Symbol i,Symbol g,void *payload){
  const MirrorSeam *v=payload;DefinitionState *s=v->s;
  Symbol n=v->n,b=context.Bvar0,D=unary(require_map_darts(s),v->m);
  Symbol a=term(v->reverseIndex,n,i),x=term(v->at,v->w,a),y=term(v->at,v->mirror,i);
  Symbol E=unary(require_map_edge(s),v->m);
  Symbol color=unary(v->clamp,term(v->at,ctx_lift(v->k),b));
  Theorem index=logic_extract(g,set_in(i,unary(v->len,v->mirrorBoundary)));
  Theorem in=seam_move_bound(i,index,logic_weaken(g,v->mirrorLength));
  Theorem k=mirror_seam_index(v,i,in);
  Theorem xOn=list_index_range(s,v->w,a,logic_weaken(g,v->wTyped),k);
  Symbol image=unary(require_function_image(s),v->w);
  Theorem below=apply(truth(g,set_subset_eliminate(x,image,D)),logic_weaken(g,v->cover));
  Theorem live=apply(below,xOn);
  Symbol closed=require_map_closed(s),under=require_closed_under(s);
  Theorem fields=fol_rewrite(fact(s,"map-closed-carrier",v->m,Y,g),opened(closed,v->m,D));
  Theorem edge=fol_rewrite(logic_and_left(fields),opened(under,D,E));
  Theorem eIn=apply(fol_all_eliminate(edge,x),live);
  Theorem equal=apply(fact(s,"ring-mirror-at",pair(v->m,v->r),i,g),in);
  Theorem yIn=rewrite(eIn,logic_eq_argument(sets.In,logic_eq_symmetry(equal),D,false));
  Theorem read=apply(fol_all_eliminate(logic_weaken(g,v->plainColor),y),yIn);
  Theorem cond=bool_implications_conjoin(logic_weaken(g,v->validPlain),bool_implications_conjoin(logic_weaken(g,v->nodeRing),in));
  Theorem face=logic_and_right(apply(fact(s,"ring-mirror-steps",pair(v->m,v->r),i,g),cond));
  Theorem moved=chain(logic_eq_symmetry(logic_and_left(read)),fol_object_congruence(face,color));
  Theorem length=fol_object_congruence(logic_weaken(g,v->mirrorNorm),unary(v->len,b));
  Theorem mLen=chain(length,logic_and_right(fact(s,"ring-mirror-shape",v->m,v->r,g)));
  Theorem j=seam_move_bound(i,in,logic_eq_symmetry(mLen));
  Theorem colorAt=apply(fact(s,"boundary-color-value",pair(v->mirror,v->k),i,g),j);
  Theorem transport=fol_object_congruence(logic_weaken(g,v->mirrorNorm),term(v->at,b,ctx_lift(i)));
  Theorem value=chain(chain(colorAt,fol_object_congruence(transport,color)),moved);
  return chain(value,logic_eq_symmetry(mirror_seam_old_colors(v,i,in)));
}

static Theorem seam_boundary_typed(DefinitionState *s,Symbol word,Theorem colorWord){
  Symbol color=require_is_color_word(s);
  return logic_and_left(fol_rewrite(colorWord,opened(color,word,word)));
}

static Theorem mirror_seam_words(DefinitionState *s,Symbol m,Symbol r,Symbol k,Theorem given){
  Symbol b=context.Bvar0,g=get_thm(given)->x,colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),normal=require_to_list(s),
    len=require_list_length(s),reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),back=require_ring_rotate_back(s),
    at=require_graph_apply(s),nodeRing=require_map_node_ring(s),perimeter=require_map_node_perimeter(s),color=require_map_coloring(s);
  Symbol w=unary(normal,r),before=term(colors,r,k),right=unary(back,before),mirror=term(require_map_mirror_ring(s),m,r);
  Symbol word=term(colors,mirror,k),rev=unary(reverse,right);
  Theorem inputs=logic_and_right(given),properties=logic_and_left(given),colorsAndType=logic_and_right(inputs);
  Theorem mapColor=logic_and_left(colorsAndType),rimTyped=logic_and_right(colorsAndType);
  Theorem parsed=fol_rewrite(logic_and_left(inputs),opened(perimeter,m,r));
  Theorem cover=logic_and_left(parsed),cycle=logic_and_right(logic_and_right(parsed));
  Theorem node=fol_rewrite_reverse(bool_implications_conjoin(cover,cycle),opened(nodeRing,m,r));
  Theorem shape=fact(s,"boundary-color-word",r,k,g),mirrorShape=fact(s,"boundary-color-word",mirror,k,g);
  Theorem rightShape=fact(s,"ring-rotate-back-shape",before,Y,g),revShape=fact(s,"patch-reverse-shape",right,Y,g);
  Theorem length=seam_list(s,"list-length-normalized",r,Y,g);
  Theorem leftLen=chain(logic_and_right(mirrorShape),logic_and_right(fact(s,"ring-mirror-shape",m,r,g)));
  Theorem baseLen=chain(logic_and_right(shape),logic_eq_symmetry(length));
  Theorem backLen=chain(chain(seam_list(s,"list-length-normalized",right,Y,g),logic_and_right(rightShape)),baseLen);
  Theorem same=chain(leftLen,logic_eq_symmetry(chain(logic_and_right(revShape),backLen)));
  Theorem normalM=apply(seam_list(s,"to-list-identity",mirror,Y,g),logic_and_left(fact(s,"ring-mirror-shape",m,r,g)));
  Theorem baseTyped=seam_boundary_typed(s,before,logic_and_left(shape));
  MirrorSeam c={.s=s,.m=m,.r=r,.k=k,.w=w,.mirror=mirror,.boundary=before,.mirrorBoundary=word,.backBoundary=right,
    .len=len,.n=unary(len,w),.at=at,.reverseIndex=require_color_reverse_index(s),.clamp=require_to_four_color(s),
    .validPlain=properties,.nodeRing=node,.plainColor=fol_rewrite(mapColor,opened(color,m,k)),.cover=cover,
    .natural=seam_list(s,"list-length-natural",w,Y,g),.wTyped=seam_list(s,"to-list-valid",r,Y,g),.mirrorNorm=normalM,
    .mirrorLength=leftLen,.boundaryNorm=apply(seam_list(s,"to-list-identity",before,Y,g),baseTyped),.boundaryLength=baseLen,.backLength=backLen};
  Theorem words=list_extensionality(s,word,rev,seam_boundary_typed(s,word,logic_and_left(mirrorShape)),
    logic_and_left(revShape),same,mirror_seam_word_row,&c);
  Symbol rotated=unary(back,r),rc=term(colors,rotated,k),trace=require_color_trace(s);
  Theorem rForward=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",r,Y,g),rimTyped));
  Theorem upto=fol_object_congruence(rForward,term(colors,b,ctx_lift(k)));
  Theorem forward=chain(logic_eq_symmetry(fact(s,"boundary-colors-rotate",rotated,k,g)),upto);
  Theorem traceC=logic_and_left(fact(s,"boundary-color-word",rotated,k,g));
  Theorem rcTyped=seam_boundary_typed(s,rc,traceC);
  Theorem backRC=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",rc,Y,g),rcTyped));
  Theorem backColors=chain(logic_eq_symmetry(backRC),fol_object_congruence(forward,unary(back,b)));
  Theorem traceMove=apply(fact(s,"ring-rotate-trace",rc,Y,g),traceC);
  Theorem traceForward=chain(logic_eq_symmetry(traceMove),fol_object_congruence(forward,unary(trace,b)));
  Symbol trRC=unary(trace,rc);
  Theorem traceList=fact(s,"color-trace-list",rc,Y,g);
  Theorem backTrace=logic_and_right(apply(fact(s,"ring-rotate-back-inverses",trRC,Y,g),traceList));
  Theorem traceShift=chain(logic_eq_symmetry(backTrace),fol_object_congruence(traceForward,unary(back,b)));
  Theorem allWords=chain(words,fol_object_congruence(logic_eq_symmetry(backColors),unary(reverse,b)));
  Theorem traced=chain(fol_object_congruence(allWords,unary(trace,b)),apply(fact(s,"color-reverse-trace",rc,Y,g),traceC));
  return bool_implications_conjoin(traceShift,traced);
}
