typedef struct {
  const OccurrenceHomRing *c;
  Symbol y,z,arcTail[2],arc[2],terminalArc,snoc,cat,body,goal;
  Theorem hom,minimal,no,empty,valid,simple,proper,cover;
  Theorem geometry,nodeClosed,edgeClosed;
  Theorem xOn,yOn,zOn,xIn,yIn,zIn,xNotLast,zNotLast,zFace;
  Theorem sourceShape,fullSupport,arcSupport[2],arcPath[2],arcExit[2];
  Theorem yLive,cornerOn[2],cornerLive[2];
  Symbol corner[2];
  OccurrenceNodes nodes;
  CentralEdge edges;
} EmptyHomDescent;

static Theorem hom_empty_list_rule(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *challenge=list_challenge(name);
  Symbol op=definition_require(s,&challenge->recipe);
  return fol_rewrite(kernel_path_list(s,name,x,y,g),opened(op,x,y));
}

static Theorem hom_empty_snoc_concat(const EmptyHomDescent *d,Symbol a,Symbol w,Symbol x,Symbol g){
  DefinitionState *s=d->c->v->s;
  Symbol b=context.Bvar0,single=unary(require_list_singleton(s),x);
  Theorem head=exact(g,opened(d->snoc,term(d->cat,a,w),x));
  Theorem assoc=kernel_path_list(s,"list-concat-assoc",pair(a,w),single,g);
  Theorem tail=fol_object_congruence(exact(g,proof_symm(opened(d->snoc,w,x))),term(d->cat,ctx_lift(a),b));
  return chain(chain(head,assoc),tail);
}

static Theorem hom_empty_snoc_range(const EmptyHomDescent *d,Symbol w,Symbol x,Symbol g){
  const OccurrenceHomRing *c=d->c;DefinitionState *s=c->v->s;
  Theorem typed=kernel_path_list(s,"list-snoc-valid",w,x,g);
  Theorem normalized=apply(kernel_path_list(s,"to-list-identity",term(d->snoc,w,x),Y,g),typed);
  return chain(fol_object_congruence(normalized,unary(c->range,context.Bvar0)),kernel_path_list(s,"list-snoc-image",w,x,g));
}

static Theorem hom_empty_remove_single(Symbol x,Symbol y,Symbol rest,Theorem united,Theorem distinct,bool head){
  Symbol g=get_thm(united)->x,one=set_singleton(y),goal=set_in(x,rest);
  Theorem cases=fol_rewrite(united,set_union2_membership(x,head?one:rest,head?rest:one));
  ThmBody options=view(get_thm(cases)->y,boolean.Or);
  Symbol equal=both(g,head?options.x:options.y),outside=both(g,head?options.y:options.x);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(equal)),set_singleton_membership(x,y));
  Theorem refused=fol_align_conclusion(logic_weaken(equal,distinct),neg(get_thm(same)->y));
  Theorem impossible=logic_contradiction(same,refused,goal),keep=fol_align_conclusion(logic_and_right(logic_assume(outside)),goal);
  return head?logic_or_cases(cases,impossible,keep):logic_or_cases(cases,keep,impossible);
}

static Theorem hom_empty_take_prefix(const OccurrenceHomRing *c,Symbol w,Theorem nonempty){
  DefinitionState *s=c->v->s;Symbol g=get_thm(nonempty)->x,n=unary(c->len,w),p=set_bigunion(n),nat=require_natural(s);
  Theorem natural=kernel_path_list(s,"list-length-natural",w,Y,g);
  Theorem before=apply(hom_set_law(s,"nat-predecessor",n,Y,g),bool_implications_conjoin(natural,nonempty));
  Theorem size=logic_and_right(before),pNat=logic_and_left(before);
  Theorem nOrd=logic_and_left(fol_rewrite(natural,opened(nat,n,n)));
  Theorem pOrd=logic_and_left(fol_rewrite(pNat,opened(nat,p,p)));
  Theorem successor=hom_set_law(s,"successor-membership",p,p,g);
  ThmBody disj=view(view(get_thm(successor)->y,equality_axioms.Eq).y,boolean.Or);
  Theorem inSuccessor=rewrite(logic_or_intro(truth(g,eq_reflexive(p)),disj.x,true),logic_eq_symmetry(successor));
  Theorem in=move_set(p,inSuccessor,size);
  Theorem order=apply(hom_set_law(s,"ordinal-subset-order",p,n,g),bool_implications_conjoin(pOrd,nOrd));
  ThmBody options=view(view(get_thm(order)->y,equality_axioms.Eq).y,boolean.Or);
  Theorem subset=rewrite(logic_or_intro(in,options.y,false),logic_eq_symmetry(order));
  Theorem prefix=apply(kernel_path_list(s,"list-prefix-take",w,p,g),bool_implications_conjoin(pNat,subset));
  return logic_and_left(prefix);
}

static Theorem hom_empty_mapped_labels_member(const OccurrenceHomRing *c,Symbol x,Theorem in){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,set=hom_word_range(c,c->imageTail),f=term(require_map_face_orbit(s),v->target,x);
  Symbol labels=term(c->map,c->imageTail,c->faceMapper);
  Theorem mappedTyped=kernel_path_list(s,"list-map-valid",c->imageTail,c->faceMapper,g);
  Theorem norm=apply(kernel_path_list(s,"to-list-identity",labels,Y,g),mappedTyped);
  Theorem range=chain(fol_object_congruence(norm,unary(c->range,b)),kernel_path_list(s,"list-map-image",c->imageTail,c->faceMapper,g));
  Theorem openedImage=set_image_membership(f,set,c->faceMapper);
  Theorem where=fol_exists_intro(get_thm(openedImage)->f,x,bool_implications_conjoin(in,exact(g,proof_symm(fol_value(x,c->faceMapper)))));
  return move_set(f,fol_rewrite_reverse(where,openedImage),logic_eq_symmetry(range));
}

static Theorem hom_empty_head_before_last(const EmptyHomDescent *d,Theorem lastInTail){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(lastInTail)->x,b=context.Bvar0,face=require_map_face_orbit(s),x=c->head,y=d->y,hy=hom_image(c,y);
  Symbol test=eq_value(x,y),h=both(g,test),r=hom_word_range(c,c->tail),rim=hom_word_range(c,c->imageTail);
  Theorem mapTyped=kernel_path_list(s,"list-map-valid",c->tail,c->mapper,g);
  Theorem fixed=apply(kernel_path_list(s,"to-list-identity",c->imageTail,Y,g),mapTyped);
  Theorem range=chain(fol_object_congruence(fixed,unary(c->range,b)),kernel_path_list(s,"list-map-image",c->tail,c->mapper,g));
  Theorem shape=set_image_membership(hy,r,c->mapper);
  Theorem value=exact(g,proof_symm(fol_value(y,c->mapper)));
  Theorem chosen=fol_exists_intro(get_thm(shape)->f,y,bool_implications_conjoin(lastInTail,value));
  Theorem onImage=fol_align_conclusion(move_set(hy,fol_rewrite_reverse(chosen,shape),logic_eq_symmetry(range)),set_in(hy,rim));
  Theorem onLabel=hom_empty_mapped_labels_member(c,hy,onImage);
  Theorem cycle=apply(fact(s,"map-rlink-ring-list-cycle",v->target,c->image,g),d->simple);
  Theorem injective=logic_and_left(logic_and_right(cycle));
  Theorem parts=hom_face_label_parts(c,injective),avoid=logic_and_right(parts);
  Symbol labelBody=term(face,ctx_lift(v->target),term(v->at,ctx_lift(v->graph),b));
  Theorem equality=fol_object_congruence(logic_and_right(logic_assume(h)),labelBody);
  Symbol labelRange=hom_word_range(c,term(c->map,c->imageTail,c->faceMapper));
  Theorem impossible=rewrite(logic_weaken(h,onLabel),logic_eq_argument(sets.In,logic_eq_symmetry(equality),labelRange,false));
  Theorem no=fol_align_conclusion(logic_weaken(h,avoid),neg(get_thm(impossible)->y));
  return hom_negated(test,logic_contradiction(impossible,no,boolean.False));
}

static void hom_empty_split(EmptyHomDescent *d,Theorem typed,Theorem sourcePath){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,x=c->head,y=d->y,zero=boolean.False,z=d->z,K=v->kernel,w=c->word;
  Theorem nonempty=hom_nonempty_tail(c,d->proper);
  Theorem yTail=apply(kernel_path_list(s,"list-last-or-member",c->tail,x,g),nonempty);
  d->xOn=hom_head_member(c,g);d->yOn=hom_tail_member(c,y,yTail);
  d->xNotLast=hom_empty_head_before_last(d,yTail);
  Symbol r=hom_word_range(c,w);
  d->xIn=occurrence_subset_member(r,K,x,d->fullSupport,d->xOn);
  d->yIn=occurrence_subset_member(r,K,y,d->fullSupport,d->yOn);
  d->zIn=occurrence_subset_member(r,K,z,d->fullSupport,d->zOn);

  HomWordEnd end=hom_word_end(c,c->tail,typed,nonempty);
  Theorem printed=apply(kernel_path_list(s,"list-last-or-fallback",c->tail,pair(zero,x),g),nonempty);
  Theorem asY=chain(end.shape,fol_object_congruence(printed,term(d->snoc,ctx_lift(end.prefix),b)));
  Theorem all=fol_object_congruence(asY,unary(c->range,unary(c->norm,b)));
  Theorem tail=hom_cons_range(c,x,c->tail,g);
  Theorem throughTail=fol_object_congruence(all,set_union2(ctx_lift(set_singleton(x)),b));
  Theorem allRim=chain(chain(tail,throughTail),fol_object_congruence(hom_empty_snoc_range(d,end.prefix,y,g),set_union2(ctx_lift(set_singleton(x)),b)));
  Symbol preRange=hom_word_range(c,end.prefix),after=set_union2(preRange,set_singleton(y));
  Theorem from=move_set(z,d->zOn,allRim);
  Theorem differentHead=logic_and_left(d->zNotLast);
  Theorem afterHead=hom_empty_remove_single(z,x,after,from,differentHead,true);
  d->zNotLast=logic_and_right(d->zNotLast);
  Theorem present=hom_empty_remove_single(z,y,preRange,afterHead,d->zNotLast,false);
  Symbol test=eq_value(b,ctx_lift(z)),hit=quant_exists_and(set_in(b,ctx_lift(preRange)),test);
  Theorem chosen=fol_exists_intro(hit,z,bool_implications_conjoin(present,truth(g,eq_reflexive(z))));
  Theorem prefixTyped=hom_empty_take_prefix(c,c->tail,nonempty);
  Theorem split=apply(apply(hom_empty_list_rule(s,"list-first-matching-split",end.prefix,test,g),prefixTyped),chosen);
  Symbol selected=fol_witness(get_thm(split)->y,true),p=p0(selected),found=p0(p1(selected)),q=p1(p1(selected));
  Theorem result=logic_and_right(logic_and_right(fol_exists_eliminate(split)));
  Theorem fixed=apply(kernel_path_list(s,"to-list-identity",end.prefix,Y,g),prefixTyped);
  Theorem value=fol_align_conclusion(logic_and_left(logic_and_right(result)),eq_value(found,z));
  Theorem moved=fol_object_congruence(value,term(d->cat,ctx_lift(p),term(c->cons,b,ctx_lift(q))));
  Theorem factors=chain(chain(logic_eq_symmetry(fixed),logic_and_left(result)),moved);
  Symbol B=term(c->cons,z,q),afterZ=term(d->snoc,q,y),endBlock=term(c->cons,z,afterZ);
  Theorem snoc=fol_object_congruence(factors,term(d->snoc,b,ctx_lift(y)));
  Theorem assoc=hom_empty_snoc_concat(d,p,B,y,g);
  Theorem toBlock=kernel_path_list(s,"list-snoc-cons",pair(z,q),y,g);
  Theorem endWord=fol_object_congruence(toBlock,term(d->cat,ctx_lift(p),b));
  Theorem append=chain(chain(chain(asY,snoc),assoc),endWord);
  Theorem attach=fol_object_congruence(append,term(c->cons,ctx_lift(x),b));
  Theorem group=kernel_path_list(s,"list-cons-concat",pair(x,p),endBlock,g);
  d->sourceShape=chain(attach,logic_eq_symmetry(group));
  d->arcTail[0]=q;d->arcTail[1]=p;d->arc[0]=B;d->arc[1]=term(c->cons,x,p);d->terminalArc=endBlock;
  Theorem shapeRange=fol_object_congruence(d->sourceShape,unary(c->range,unary(c->norm,b)));
  Theorem support=rewrite(d->fullSupport,fol_object_congruence(shapeRange,set_subset(b,ctx_lift(K))));
  Theorem blocks=hom_concat_support(c,d->arc[1],endBlock,K,support);
  d->arcSupport[1]=logic_and_left(blocks);
  Theorem toSnoc=fol_object_congruence(logic_eq_symmetry(toBlock),unary(c->range,unary(c->norm,b)));
  Theorem snocRange=chain(toSnoc,hom_empty_snoc_range(d,B,y,g));
  Theorem second=rewrite(logic_and_right(blocks),fol_object_congruence(snocRange,set_subset(b,ctx_lift(K))));
  Symbol a=hom_word_range(c,B),one=set_singleton(y),u=set_union2(a,one);
  d->arcSupport[0]=apply(truth(g,set_subset_transitive(a,u,K)),bool_implications_conjoin(truth(g,set_union_inclusion(a,one,false)),second));

  HomPathFactor path={.c=c,.body=d->body,.path=require_list_path(s)};
  Theorem full=hom_prune_shape(&path,sourcePath,d->sourceShape);
  HomPathSplit halves=hom_prune_split(&path,d->arc[1],z,afterZ,full,hom_nonempty_head(c,x,p,g));
  Theorem lastX=kernel_path_list(s,"list-last-or-cons",pair(x,p),zero,g);
  Theorem lastB=kernel_path_list(s,"list-last-or-cons",pair(z,q),zero,g);
  d->arcPath[1]=halves.left;
  d->arcExit[1]=rewrite(halves.link,fol_object_congruence(lastX,term(c->link,ctx_lift(v->source),term(boolean.Pair,b,ctx_lift(z)))));
  Theorem right=hom_prune_shape(&path,halves.right,logic_eq_symmetry(toBlock));
  Theorem rows=apply(kernel_path_list(s,"list-path-snoc-split",term(boolean.Pair,B,y),d->body,g),right);
  Theorem next=apply(logic_and_right(rows),hom_nonempty_head(c,z,q,g));
  Theorem source=hom_read_link(s,v->source,term(c->last,B,zero),y,next);
  d->arcPath[0]=logic_and_left(rows);
  d->arcExit[0]=rewrite(source,fol_object_congruence(lastB,term(c->link,ctx_lift(v->source),term(boolean.Pair,b,ctx_lift(y)))));
}

typedef struct {
  Symbol head[2],tail[2],word;
  Theorem simple,rim,length;
} EmptyHomCut;

static EmptyHomCut hom_empty_cut_view(const EmptyHomDescent *d,unsigned side,Symbol g){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol b=context.Bvar0,a=v->target,x=c->head,z=d->z,y=d->y,hy=hom_image(c,y),hz=hom_image(c,z);
  Symbol mappedA=term(c->map,d->arc[1],c->mapper),mappedB=term(c->map,d->arc[0],c->mapper);
  Symbol mapBody=term(c->map,b,ctx_comp(c->mapper,ctx_keep(context.Tail))),length=unary(c->len,b),r=term(d->snoc,d->arcTail[0],y);
  Symbol simpleBody=term(require_map_simple_rlink_ring(s),ctx_lift(a),b);
  Theorem blocks=chain(fol_object_congruence(logic_weaken(g,d->sourceShape),mapBody),
    kernel_path_list(s,"list-map-concat",pair(d->arc[1],d->terminalArc),c->mapper,g));
  Theorem right=kernel_path_list(s,"list-map-cons",pair(z,r),c->mapper,g);
  Theorem left=kernel_path_list(s,"list-map-cons",pair(x,d->arcTail[1]),c->mapper,g);
  Symbol ml=term(c->map,d->arcTail[1],c->mapper),mr=term(c->map,r,c->mapper);
  if(side==1){
    Theorem shape=chain(blocks,chain(fol_object_congruence(left,term(d->cat,b,ctx_lift(term(c->map,d->terminalArc,c->mapper)))),
      fol_object_congruence(right,term(d->cat,ctx_lift(term(c->cons,c->imageHead,ml)),b))));
    Symbol word=term(d->cat,term(c->cons,c->imageHead,ml),term(c->cons,hz,mr));
    return (EmptyHomCut){.head={c->imageHead,hz},.tail={ml,mr},.word=word,.simple=rewrite(logic_weaken(g,d->simple),fol_object_congruence(shape,simpleBody)),
      .rim=fol_object_congruence(shape,unary(c->range,unary(c->norm,b))),.length=fol_object_congruence(shape,length)};
  }
  Symbol t=term(c->map,d->arcTail[0],c->mapper),rootB=term(c->cons,hz,t),joined=term(d->cat,mappedA,mappedB);
  Symbol word=term(d->cat,term(c->cons,hy,mappedA),rootB),rotate=require_list_rotate_once(s);
  Theorem bEq=kernel_path_list(s,"list-map-cons",pair(z,d->arcTail[0]),c->mapper,g);
  Theorem leftRoot=fol_object_congruence(logic_eq_symmetry(bEq),term(d->cat,ctx_lift(term(c->cons,hy,mappedA)),b));
  Theorem cons=kernel_path_list(s,"list-cons-concat",pair(hy,mappedA),mappedB,g);
  Theorem front=fol_object_congruence(chain(leftRoot,cons),unary(rotate,b));
  Theorem after=chain(front,fact(s,"ring-rotate-cons",hy,joined,g));
  Theorem append=hom_empty_snoc_concat(d,mappedA,mappedB,hy,g);
  Theorem sourceSnoc=kernel_path_list(s,"list-snoc-cons",pair(z,d->arcTail[0]),y,g);
  Theorem outro=chain(fol_object_congruence(logic_eq_symmetry(sourceSnoc),mapBody),
    kernel_path_list(s,"list-map-snoc",pair(d->arc[0],y),c->mapper,g));
  Theorem sourceImage=chain(blocks,fol_object_congruence(outro,term(d->cat,ctx_lift(mappedA),b)));
  Theorem rotated=chain(chain(after,append),logic_eq_symmetry(sourceImage));
  Theorem simple=rewrite(logic_weaken(g,d->simple),fol_object_congruence(logic_eq_symmetry(rotated),simpleBody));
  simple=rewrite(simple,fact(s,"ring-rotate-rlink",a,word,g));
  Theorem range=chain(fol_object_congruence(logic_eq_symmetry(rotated),unary(c->range,unary(c->norm,b))),fact(s,"ring-rotate-range",word,Y,g));
  Theorem size=chain(fol_object_congruence(logic_eq_symmetry(rotated),length),logic_and_right(fact(s,"ring-rotate-shape",word,Y,g)));
  return (EmptyHomCut){.head={hy,hz},.tail={mappedA,t},.word=word,.simple=simple,.rim=range,.length=size};
}

static Theorem hom_empty_intersection_member(Symbol point,void *data){
  Symbol area=*(Symbol *)data,atom=set_in(point,area),zero=boolean.False;
  Theorem select=set_intersection_membership(point,zero,area);
  Theorem erase=proof_congruence(boolean.And,set_empty(point),proof_refl(atom));
  Theorem truth=boolean_equation(both(zero,atom),zero,1,&atom);
  return proof_trans(proof_trans(proof_trans(select,erase),truth),proof_symm(set_empty(point)));
}

static Theorem hom_empty_cut_child(const EmptyHomDescent *d,unsigned side,Symbol u,Symbol hu,Symbol chord,
                                   Theorem cutAt,Theorem labels,Theorem chordValue){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(cutAt)->x,b=context.Bvar0,a=v->target,op=require_map_disk_face_interior(s);
  EmptyHomCut p=hom_empty_cut_view(d,side,g);
  Symbol left=pair(p.head[0],p.tail[0]),right=pair(p.head[1],p.tail[1]),args=pair(chord,pair(left,right));
  Symbol words=pair(a,pair(c->image,p.word));
  Theorem same=apply(fact(s,"map-disk-rim-invariance",words,Y,g),bool_implications_conjoin(logic_weaken(g,d->valid),bool_implications_conjoin(logic_weaken(g,d->cover),p.rim)));
  Theorem feet=logic_and_right(same),oldStrict=logic_and_right(logic_and_right(feet));
  Theorem interior=move_set(chord,cutAt,logic_and_left(feet));
  Theorem normalized=chain(chain(kernel_path_list(s,"list-length-normalized",c->image,Y,g),p.length),
    logic_eq_symmetry(kernel_path_list(s,"list-length-normalized",p.word,Y,g)));
  Theorem proper=apply(fact(s,"map-rlink-ring-proper-rim-length",words,Y,g),
    bool_implications_conjoin(p.rim,bool_implications_conjoin(normalized,logic_weaken(g,d->proper))));
  Theorem data=bool_implications_conjoin(interior,labels);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,d->geometry),bool_implications_conjoin(p.simple,bool_implications_conjoin(proper,data)));
  Theorem cut=logic_and_left(apply(fact(s,"map-snip-chord-cut",a,args,g),guard));
  Theorem strict=apply(fact(s,"map-snip-chord-cut-strict",a,args,g),guard);
  Theorem rawRing=logic_and_left(side?logic_and_right(cut):logic_and_left(cut));
  Theorem rawEmpty=side?logic_and_right(strict):logic_and_left(strict);
  Symbol keep=side?term(c->cons,p.head[0],p.tail[0]):term(c->cons,p.head[1],p.tail[1]);
  Symbol chordHead=view(get_thm(chordValue)->y,equality_axioms.Eq).x,child=term(c->cons,chordHead,keep);
  Symbol area=term(require_map_disk_node_region(s),a,child);
  Theorem parentEmpty=chain(logic_eq_symmetry(oldStrict),logic_weaken(g,d->empty));
  Theorem emptyPart=fol_object_congruence(parentEmpty,set_intersect2(b,ctx_lift(area)));
  Theorem none=exact(g,set_equal_membership(set_intersect2(boolean.False,area),boolean.False,hom_empty_intersection_member,&area));
  Theorem noStrict=chain(chain(rawEmpty,emptyPart),none);
  Theorem corrected=fol_object_congruence(chordValue,term(c->cons,b,ctx_lift(keep)));
  Theorem simple=term(require_map_simple_rlink_ring(s),ctx_lift(a),b);
  Theorem childRing=rewrite(rawRing,fol_object_congruence(corrected,simple));
  Theorem childEmpty=chain(fol_object_congruence(logic_eq_symmetry(corrected),term(op,ctx_lift(a),b)),noStrict);

  Symbol head=side?c->head:d->z,tail=d->arcTail[side],arc=d->arc[side];
  Symbol mArc=term(c->map,arc,c->mapper);
  Theorem asMap=kernel_path_list(s,"list-map-cons",pair(head,tail),c->mapper,g);
  Theorem change=fol_object_congruence(logic_eq_symmetry(asMap),term(c->cons,ctx_lift(hu),b));
  Symbol rotate=require_list_rotate_once(s);
  Theorem rotateChild=chain(fol_object_congruence(change,unary(rotate,b)),fact(s,"ring-rotate-cons",hu,mArc,g));
  Theorem mapSnoc=kernel_path_list(s,"list-map-snoc",pair(arc,u),c->mapper,g);
  Theorem root=kernel_path_list(s,"list-snoc-cons",pair(head,tail),u,g);
  Theorem joined=fol_object_congruence(root,term(c->map,b,ctx_comp(c->mapper,ctx_keep(context.Tail))));
  Theorem target=chain(chain(rotateChild,logic_eq_symmetry(mapSnoc)),joined);
  Symbol raw=term(c->cons,hu,keep),rooted=term(c->cons,head,term(d->snoc,tail,u)),mapped=term(c->map,rooted,c->mapper);
  Theorem rotation=fact(s,"ring-rotate-rlink",a,raw,g);
  Theorem ring=rewrite(rewrite(childRing,logic_eq_symmetry(rotation)),fol_object_congruence(target,simple));
  Theorem range=chain(fol_object_congruence(logic_eq_symmetry(target),unary(c->range,unary(c->norm,b))),fact(s,"ring-rotate-range",raw,Y,g));
  Theorem bounded=hom_ambient_rim_subset(&(OccurrenceHomRing){.v=v,.image=mapped},ring);
  Theorem transport=apply(fact(s,"map-disk-rim-invariance",pair(a,pair(mapped,raw)),Y,g),bool_implications_conjoin(logic_weaken(g,d->valid),bool_implications_conjoin(bounded,range)));
  Theorem empty=chain(logic_and_right(logic_and_right(logic_and_right(transport))),childEmpty);
  return bool_implications_conjoin(ring,empty);
}

typedef struct {
  Symbol anchor,head,corner,point,mapped;
  Theorem in,same,value,cornerFace,pointFace;
} EmptyHomAttachment;

static Theorem hom_empty_live(const EmptyHomDescent *d,Symbol x,Theorem in){
  const OccurrenceFaces *v=d->c->v;
  return occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,in);
}

static Theorem hom_empty_place(const EmptyHomDescent *d,Symbol x,Theorem xLive,Theorem faceEq){
  const OccurrenceFaces *v=d->c->v;DefinitionState *s=v->s;Symbol g=get_thm(faceEq)->x;
  Theorem self=apply(fact(s,"orbit-self",v->old.space,x,g),xLive);
  Theorem named=move_set(x,self,exact(g,proof_symm(occurrence_face_view(&v->old,x))));
  return move_set(x,named,faceEq);
}

static Theorem hom_empty_source_shorter(const EmptyHomDescent *d,unsigned side,Symbol u,Symbol g){
  const OccurrenceHomRing *c=d->c;DefinitionState *s=c->v->s;
  Symbol b=context.Bvar0,x=c->head,z=d->z,y=d->y,A=d->arc[1],B=d->arc[0],len=unary(c->len,b),zero=boolean.False;
  Symbol removed=side?z:y,removedTail=side?term(d->snoc,d->arcTail[0],y):A,kept=d->arc[side];
  Theorem active;
  if(side){
    Symbol n=unary(c->len,d->arcTail[0]);
    Theorem positive=truth(g,proof_symm(four_color_zero_successor_member(s,n)));
    Theorem size=kernel_path_list(s,"list-snoc-length",d->arcTail[0],y,g);
    active=move_set(zero,positive,logic_eq_symmetry(size));
  }else active=hom_cons_positive(c,x,d->arcTail[1],g);
  Theorem smaller=apply(kernel_path_list(s,"list-concat-cons-shorter",pair(kept,pair(removed,removedTail)),u,g),active);
  Theorem bound=side?logic_and_left(smaller):logic_and_right(smaller);
  Theorem parent;
  if(side)parent=fol_object_congruence(logic_weaken(g,d->sourceShape),len);
  else{
    Theorem rooted=kernel_path_list(s,"list-snoc-cons",pair(z,d->arcTail[0]),y,g);
    Theorem snoc=fol_object_congruence(logic_eq_symmetry(rooted),term(d->cat,ctx_lift(A),b));
    Theorem assoc=hom_empty_snoc_concat(d,A,B,y,g);
    Theorem before=chain(chain(logic_weaken(g,d->sourceShape),snoc),logic_eq_symmetry(assoc));
    Symbol join=term(d->cat,A,B);
    Theorem sizes=chain(kernel_path_list(s,"list-snoc-length",join,y,g),logic_eq_symmetry(kernel_path_list(s,"list-cons-length",y,join,g)));
    Theorem after=kernel_path_list(s,"list-cons-concat",pair(y,A),B,g);
    parent=chain(chain(fol_object_congruence(before,len),sizes),fol_object_congruence(logic_eq_symmetry(after),len));
  }
  Symbol newLength=unary(c->len,term(c->cons,u,kept));
  Theorem old=move_set(newLength,bound,logic_eq_symmetry(parent));
  Theorem sizes=chain(kernel_path_list(s,"list-cons-length",u,kept,g),logic_eq_symmetry(kernel_path_list(s,"list-snoc-length",kept,u,g)));
  Symbol head=side?x:z;
  Theorem final=chain(sizes,fol_object_congruence(kernel_path_list(s,"list-snoc-cons",pair(head,d->arcTail[side]),u,g),len));
  return rewrite(old,logic_eq_argument(sets.In,final,unary(c->len,c->word),false));
}

static Theorem hom_empty_attached_chord(const EmptyHomDescent *d,unsigned side,const EmptyHomAttachment *p,Theorem off,Symbol outcome){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(off)->x,b=context.Bvar0,a=v->target,m=v->source,u=p->point,hu=p->mapped,corner=p->corner;
  Symbol edge=d->edges.edge[1],mate=term(v->at,edge,corner),intOp=require_map_disk_edge_interior(s),interior=term(intOp,a,c->image);
  Symbol origin=side?corner:mate,tail=d->arcTail[side],t=term(d->snoc,tail,u),head=p->head;
  Theorem def=opened(intOp,a,c->image);
  Theorem cornerIn=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(g,d->cornerOn[side]),off),occurrence_select_member(s,def,corner));
  Theorem at=side?cornerIn:occurrence_closed_value(s,interior,edge,corner,logic_weaken(g,d->edgeClosed),cornerIn);
  Theorem twice=occurrence_edge_returns(&d->edges,1,corner,logic_weaken(g,d->cornerLive[side]));
  Theorem value=logic_eq_symmetry(logic_weaken(g,p->value));
  Theorem labels;
  if(side)labels=bool_implications_conjoin(logic_weaken(g,p->cornerFace),logic_weaken(g,p->pointFace));
  else{
    Symbol face=require_map_face_orbit(s);
    Theorem second=chain(fol_object_congruence(twice,term(face,ctx_lift(a),b)),logic_weaken(g,p->cornerFace));
    labels=bool_implications_conjoin(logic_weaken(g,p->pointFace),second);
  }
  Theorem child=hom_empty_cut_child(d,side,u,hu,origin,at,labels,value);
  Theorem live=hom_empty_live(d,u,logic_weaken(g,p->in));
  Symbol last=term(c->last,tail,head);
  Theorem retarget=apply(fact(s,"map-rlink-retarget-end",pair(m,last),pair(p->anchor,u),g),
    bool_implications_conjoin(logic_weaken(g,d->arcExit[side]),bool_implications_conjoin(live,logic_eq_symmetry(logic_weaken(g,p->same)))));
  Theorem path=apply(fact(s,"map-rlink-list-path-snoc",pair(m,head),pair(tail,u),g),bool_implications_conjoin(logic_weaken(g,d->arcPath[side]),retarget));
  Theorem typed=kernel_path_list(s,"list-snoc-valid",tail,u,g);
  Symbol arc=d->arc[side],oldRim=hom_word_range(c,arc),one=set_singleton(u),root=pair(head,t);
  Theorem singleton=apply(truth(g,set_singleton_subset_member(u,v->kernel)),logic_weaken(g,p->in));
  Theorem included=apply(truth(g,set_union_subset(oldRim,one,v->kernel)),bool_implications_conjoin(logic_weaken(g,d->arcSupport[side]),singleton));
  Theorem rooted=kernel_path_list(s,"list-snoc-cons",pair(head,tail),u,g);
  Theorem range=chain(fol_object_congruence(logic_eq_symmetry(rooted),unary(c->range,unary(c->norm,b))),hom_empty_snoc_range(d,arc,u,g));
  Theorem support=rewrite(included,fol_object_congruence(logic_eq_symmetry(range),set_subset(b,ctx_lift(v->kernel))));
  Theorem fields=bool_implications_conjoin(typed,bool_implications_conjoin(support,bool_implications_conjoin(path,logic_and_left(child))));
  Theorem hom=fol_rewrite_reverse(fields,opened(require_map_occurrence_hom_ring(s),X,root));
  ThmBody ways=view(outcome,boolean.Or);
  Symbol done=both(g,ways.x),failed=both(g,neg(ways.x));
  Theorem cases=truth(g,boolean_tautology(term(boolean.Or,ways.x,neg(ways.x)),1,&ways.x));
  Theorem yes=logic_or_intro(logic_and_right(logic_assume(done)),ways.y,false);
  Theorem lastEq=kernel_path_list(s,"list-last-or-snoc",pair(tail,u),head,failed);
  Theorem closing=fol_object_congruence(lastEq,term(c->link,ctx_lift(m),pair(b,ctx_lift(head))));
  Theorem no=rewrite(logic_and_right(logic_assume(failed)),fol_object_congruence(logic_eq_symmetry(closing),neg(b)));
  Theorem smaller=hom_empty_source_shorter(d,side,u,failed);
  Theorem data=bool_implications_conjoin(logic_weaken(failed,hom),bool_implications_conjoin(no,bool_implications_conjoin(logic_weaken(failed,logic_and_right(child)),smaller)));
  Theorem exists=fol_exists_intro(ways.y,root,data);
  return logic_or_cases(cases,yes,logic_or_intro(exists,ways.x,true));
}

static Theorem hom_empty_attached_rim(const EmptyHomDescent *d,unsigned side,const EmptyHomAttachment *p,Theorem on){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,b=context.Bvar0,a=v->target,m=v->source,head=p->head,x=p->anchor,hx=hom_image(c,x),hh=hom_image(c,head),u=p->point;
  Symbol E=d->edges.edge[0],e=d->edges.edge[1],eh=term(v->at,E,head),rim=hom_word_range(c,c->image);
  Theorem headOn=logic_weaken(g,side?d->xOn:d->zOn),xOn=logic_weaken(g,side?d->zOn:d->yOn);
  Theorem hOn=hom_mapped_member(c,head,headOn),hxOn=hom_mapped_member(c,x,xOn);
  Theorem simple=logic_weaken(g,d->simple);
  Theorem input=bool_implications_conjoin(simple,bool_implications_conjoin(on,bool_implications_conjoin(hOn,logic_weaken(g,p->cornerFace))));
  Theorem same=apply(fact(s,"map-rlink-ring-face-unique",pair(a,c->image),pair(p->corner,hh),g),input);
  Theorem replace=fol_object_congruence(same,term(v->at,ctx_lift(e),b));
  Theorem labels=chain(fol_object_congruence(logic_eq_symmetry(replace),term(require_map_face_orbit(s),ctx_lift(a),b)),logic_weaken(g,p->pointFace));
  Theorem live=occurrence_subset_member(rim,v->next.darts,hh,d->cover,hOn),xLive=occurrence_subset_member(rim,v->next.darts,hx,d->cover,hxOn);
  Theorem ambient=hom_along_link(c,1,hh,hx,live,xLive,labels);
  Theorem before=logic_weaken(g,side?d->xNotLast:d->zNotLast);
  Theorem points=bool_implications_conjoin(headOn,bool_implications_conjoin(xOn,bool_implications_conjoin(before,ambient)));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,d->minimal),bool_implications_conjoin(logic_weaken(g,d->hom),points)));
  Theorem source=apply(fact(s,"embedding-occurs-hom-ring-reflect-link",pair(X,Y),pair(head,x),g),guard);

  Theorem hIn=logic_weaken(g,side?d->xIn:d->zIn),xIn=logic_weaken(g,side?d->zIn:d->yIn);
  Theorem data=bool_implications_conjoin(hIn,bool_implications_conjoin(xIn,source));
  Theorem preserves=apply(fact(s,"embedding-occurs-kernel-rlink",X,pair(head,x),g),
    bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,d->minimal),data)));
  Theorem ehIn=logic_and_left(preserves);
  Theorem read=fol_rewrite(source,opened(c->link,m,pair(head,x)));
  Theorem sourceFace=hom_same_face(&v->old,eh,x,logic_and_right(read));
  Theorem uIn=logic_weaken(g,p->in),uLive=hom_empty_live(d,u,uIn);
  Theorem uOn=hom_empty_place(d,u,uLive,chain(logic_weaken(g,p->same),logic_eq_symmetry(sourceFace)));
  Theorem mapEdge=apply(fact(s,"embedding-occurs-kernel-edge-preserving",X,head,g),
    bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,d->minimal),bool_implications_conjoin(hIn,ehIn))));
  Theorem value=chain(chain(mapEdge,logic_eq_symmetry(replace)),logic_eq_symmetry(logic_weaken(g,p->value)));
  Theorem equal=apply(fact(s,"embedding-occurs-face-injective",X,pair(eh,u),g),
    bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(ehIn,bool_implications_conjoin(uOn,value))));
  Theorem returned=chain(fol_object_congruence(logic_eq_symmetry(equal),term(v->at,ctx_lift(E),b)),occurrence_edge_returns(&d->edges,0,head,logic_and_left(read)));
  Symbol label=require_map_face_orbit(s);
  Theorem byFace=fol_object_congruence(returned,term(label,ctx_lift(m),b));
  return hom_along_link(c,0,u,head,uLive,hom_empty_live(d,head,hIn),byFace);
}

static Theorem hom_empty_attach(const EmptyHomDescent *d,unsigned side,const EmptyHomAttachment *p){
  const OccurrenceHomRing *c=d->c;Symbol g=get_thm(p->in)->x;
  Symbol atom=set_in(p->corner,hom_word_range(c,c->image)),h=both(g,atom),nr=both(g,neg(atom));
  Symbol closed=term(c->link,c->v->source,pair(p->point,p->head)),goal=term(boolean.Or,closed,d->goal);
  Theorem cases=truth(g,boolean_tautology(term(boolean.Or,atom,neg(atom)),1,&atom));
  Theorem rim=hom_empty_attached_rim(d,side,p,logic_and_right(logic_assume(h)));
  Theorem chord=hom_empty_attached_chord(d,side,p,logic_and_right(logic_assume(nr)),goal);
  return logic_or_cases(cases,fol_align_conclusion(logic_or_intro(rim,d->goal,false),goal),chord);
}

static Theorem hom_empty_predecessor_class(const EmptyHomDescent *d,Symbol x,Symbol u,Theorem xLive){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(xLive)->x,b=context.Bvar0,N=unary(require_map_node(s),v->target),nx=term(v->at,N,x);
  Theorem live=occurrence_field_live(&v->next,0,nx,occurrence_field_live(&v->next,1,x,xLive));
  Theorem next=occurrence_face_predecessor(&v->next,x,logic_weaken(g,d->valid),xLive);
  Theorem face=occurrence_face_step(&v->next,u,live);
  Theorem shown=fol_object_congruence(next,term(v->next.orbit,ctx_lift(v->next.space),b));
  return chain(chain(exact(g,occurrence_face_view(&v->next,u)),chain(face,shown)),exact(g,proof_symm(occurrence_face_view(&v->next,x))));
}

static EmptyHomAttachment hom_empty_predecessor(const EmptyHomDescent *d,unsigned side,Symbol x,Theorem xIn,
                                               Theorem image,Theorem original,Theorem endpoint){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(xIn)->x,b=context.Bvar0,at=v->at,N=unary(require_map_node(s),v->target);
  Symbol a=side?d->corner[0]:hom_image(c,d->y),E=d->edges.edge[1],corner=d->corner[side],t=term(at,E,corner);
  Symbol u=term(at,d->edges.edge[0],term(at,d->nodes.node,x));
  Theorem fields=apply(fact(s,"embedding-occurs-kernel-face-predecessor",X,x,g),bool_implications_conjoin(logic_weaken(g,v->occurs),xIn));
  Theorem known=logic_and_right(fields);
  Theorem same=chain(logic_and_left(known),original);
  Theorem change=fol_object_congruence(image,term(at,ctx_lift(E),term(at,ctx_lift(N),b)));
  Theorem value=chain(logic_and_right(known),change);
  Theorem aLive=logic_weaken(g,side?d->cornerLive[0]:d->yLive);
  Theorem near=hom_empty_predecessor_class(d,a,t,aLive);
  Theorem pointFace=side?chain(near,logic_eq_symmetry(logic_weaken(g,d->zFace))):near;
  return (EmptyHomAttachment){.anchor=side?d->z:d->y,.head=side?c->head:d->z,.corner=corner,.point=u,.mapped=hom_image(c,u),
    .in=logic_and_left(fields),.same=same,.value=value,.cornerFace=endpoint,.pointFace=pointFace};
}

static Theorem hom_empty_second_face(const EmptyHomDescent *d,Symbol g){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol b=context.Bvar0,y=d->y,hy=hom_image(c,y),a=v->target,ey=term(v->at,d->edges.edge[1],hy),op=require_map_spoke(s);
  Theorem close=hom_target_close_faces(c,y,logic_weaken(g,d->hom));
  Theorem lead=apply(fact(s,"map-minimal-spoke-node",a,hy,g),bool_implications_conjoin(logic_weaken(g,d->valid),
    bool_implications_conjoin(logic_weaken(g,d->minimal),logic_weaken(g,d->yLive))));
  Theorem next=chain(exact(g,proof_symm(opened(op,a,hy))),logic_and_left(lead));
  Theorem live=occurrence_field_live(&v->next,0,hy,logic_weaken(g,d->yLive));
  Theorem same=occurrence_face_step(&v->next,ey,live);
  Theorem field=fol_object_congruence(next,term(v->next.orbit,ctx_lift(v->next.space),b));
  Theorem move=chain(chain(exact(g,occurrence_face_view(&v->next,ey)),chain(same,field)),
    exact(g,proof_symm(occurrence_face_view(&v->next,d->corner[1]))));
  return chain(logic_eq_symmetry(move),close);
}

static Theorem hom_empty_close_original(const EmptyHomDescent *d,const EmptyHomAttachment *p,Theorem link){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(link)->x,b=context.Bvar0,at=v->at,x=c->head,y=d->y,m=v->source,face=require_map_face_orbit(s);
  Symbol E=d->edges.edge[0],N=d->nodes.node,ny=term(at,N,y),nny=term(at,N,ny),ey=term(at,E,y),u=p->point;
  Theorem yIn=logic_weaken(g,d->yIn),yLive=hom_empty_live(d,y,yIn),nyLive=occurrence_field_live(&v->old,1,y,yLive);
  Theorem nnyLive=occurrence_field_live(&v->old,1,ny,nyLive),eyLive=occurrence_field_live(&v->old,0,y,yLive);
  Theorem returning=occurrence_edge_returns(&d->edges,0,nny,nnyLive);
  Theorem row=fol_rewrite(link,opened(c->link,m,pair(u,x)));
  Theorem label=hom_same_face(&v->old,term(at,E,u),x,logic_and_right(row));
  Theorem toX=chain(fol_object_congruence(logic_eq_symmetry(returning),term(face,ctx_lift(m),b)),label);
  Theorem cube=occurrence_node_cubic(&d->nodes,y,yIn);
  Theorem pre=occurrence_face_predecessor(&v->old,nny,logic_weaken(g,d->nodes.valid[0]),nnyLive);
  Symbol value=term(at,ctx_lift(v->old.face),term(at,ctx_lift(E),b));
  Theorem next=chain(fol_object_congruence(logic_eq_symmetry(cube),value),pre);
  Theorem same=occurrence_face_step(&v->old,ey,eyLive);
  Theorem step=fol_object_congruence(next,term(v->old.orbit,ctx_lift(v->old.space),b));
  Theorem change=chain(chain(exact(g,occurrence_face_view(&v->old,ey)),chain(same,step)),exact(g,proof_symm(occurrence_face_view(&v->old,nny))));
  Theorem closed=hom_along_link(c,0,y,x,yLive,hom_empty_live(d,x,logic_weaken(g,d->xIn)),chain(change,toX));
  return logic_contradiction(closed,fol_align_conclusion(logic_weaken(g,d->no),neg(get_thm(closed)->y)),d->goal);
}

static Theorem hom_empty_second_attachment(const EmptyHomDescent *d,const EmptyHomAttachment *first,Theorem link){
  const OccurrenceHomRing *c=d->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(link)->x,b=context.Bvar0,m=v->source,at=v->at,z=d->z,u=first->point,E=d->edges.edge[0],e=d->edges.edge[1];
  Symbol hu=first->mapped,eu=term(at,E,u),ny=term(at,d->nodes.node,d->y),face=require_map_face_orbit(s);
  Theorem fields=bool_implications_conjoin(logic_weaken(g,first->in),bool_implications_conjoin(logic_weaken(g,d->zIn),link));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,d->minimal),fields));
  Theorem ends=apply(fact(s,"embedding-occurs-kernel-rlink",X,pair(u,z),g),guard);
  Theorem euIn=logic_and_left(ends),yLive=hom_empty_live(d,d->y,logic_weaken(g,d->yIn));
  Theorem nyLive=occurrence_field_live(&v->old,1,d->y,yLive);
  Theorem involution=occurrence_edge_returns(&d->edges,0,ny,nyLive);
  Theorem nyIn=rewrite(euIn,logic_eq_argument(sets.In,involution,v->kernel,false));
  Theorem raw=fol_rewrite(link,opened(c->link,m,pair(u,z)));
  Theorem same=chain(fol_object_congruence(logic_eq_symmetry(involution),term(face,ctx_lift(m),b)),hom_same_face(&v->old,eu,z,logic_and_right(raw)));
  Theorem edge=apply(fact(s,"embedding-occurs-kernel-edge-preserving",X,u,g),
    bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,d->minimal),bool_implications_conjoin(logic_weaken(g,first->in),euIn))));
  Theorem undo=occurrence_edge_returns(&d->edges,1,d->corner[0],logic_weaken(g,d->cornerLive[0]));
  Theorem transport=chain(fol_object_congruence(logic_eq_symmetry(involution),term(at,ctx_lift(v->graph),b)),edge);
  Theorem map=chain(chain(transport,fol_object_congruence(logic_weaken(g,first->value),term(at,ctx_lift(e),b))),undo);
  EmptyHomAttachment next=hom_empty_predecessor(d,1,ny,nyIn,map,same,hom_empty_second_face(d,g));
  Theorem cases=hom_empty_attach(d,1,&next);
  ThmBody ways=view(get_thm(cases)->y,boolean.Or);
  Theorem closed=hom_empty_close_original(d,&next,logic_and_right(logic_assume(both(g,ways.x))));
  Theorem child=logic_and_right(logic_assume(both(g,ways.y)));
  return logic_or_cases(cases,closed,child);
}

static Theorem occurrence_empty_hom_child(const OccurrenceHomRing *c,Theorem hom,Theorem minimal,Theorem no,Theorem empty,Symbol goal){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,a=v->target,body=term(c->link,ctx_lift(v->source),b);
  Theorem guard=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(hom,no)));
  Theorem proper=apply(fact(s,"embedding-occurs-hom-ring-proper",X,Y,g),guard);
  Theorem raw=fol_rewrite(hom,opened(require_map_occurrence_hom_ring(s),X,Y));
  Theorem core=logic_and_right(raw),simple=logic_and_right(logic_and_right(core)),seen=logic_and_left(core);
  Theorem contact=apply(fact(s,"embedding-occurs-empty-hom-ring-contact",X,Y,g),bool_implications_conjoin(v->occurs,
    bool_implications_conjoin(minimal,bool_implications_conjoin(hom,bool_implications_conjoin(no,empty)))));
  Symbol z=fol_witness(get_thm(contact)->y,true);
  Theorem witness=fol_exists_eliminate(contact),data=logic_and_right(witness);
  EmptyHomDescent d={.c=c,.y=term(c->last,c->tail,c->head),.z=z,.snoc=require_list_snoc(s),.cat=require_list_concat(s),.body=body,.goal=goal,
    .hom=hom,.minimal=minimal,.no=no,.empty=empty,.simple=simple,.proper=proper,.fullSupport=seen,.zOn=logic_and_left(witness),
    .zFace=logic_and_left(data),.zNotLast=logic_and_right(data),.nodes=occurrence_nodes(v,minimal),.edges=occurrence_central_edges(v,minimal)};
  d.valid=d.nodes.valid[1];d.cover=hom_ambient_rim_subset(c,simple);
  hom_empty_split(&d,logic_and_left(raw),logic_and_left(logic_and_right(core)));
  Theorem eligible=apply(fact(s,"minimal-map-eligible",a,Y,g),minimal);
  Theorem opts=fol_rewrite(eligible,opened(require_map_eligible(s),a,a));
  Theorem planar=logic_and_left(opts),bridge=logic_and_left(logic_and_right(opts)),plain=logic_and_left(logic_and_right(logic_and_right(opts)));
  Theorem conn=logic_and_right(apply(fact(s,"map-minimal-connected",a,Y,g),minimal));
  d.geometry=bool_implications_conjoin(d.valid,bool_implications_conjoin(planar,bool_implications_conjoin(plain,bool_implications_conjoin(bridge,conn))));
  Symbol disk=term(require_map_disk_node_region(s),a,c->image),rim=hom_word_range(c,c->image),N=unary(require_map_node(s),a),hy=hom_image(c,d.y);
  Theorem on=hom_mapped_member(c,d.y,d.yOn);
  d.yLive=occurrence_subset_member(rim,v->next.darts,hy,d.cover,on);
  d.corner[0]=term(v->at,N,hy);d.corner[1]=term(v->at,N,d.corner[0]);
  d.cornerLive[0]=occurrence_field_live(&v->next,1,hy,d.yLive);
  d.cornerLive[1]=occurrence_field_live(&v->next,1,d.corner[0],d.cornerLive[0]);
  Theorem node=apply(fact(s,"map-disk-node-closed",pair(a,c->image),Y,g),bool_implications_conjoin(d.valid,d.cover));
  d.nodeClosed=logic_and_left(logic_and_right(node));
  Theorem base=occurrence_subset_member(rim,disk,hy,logic_and_left(node),on);
  d.cornerOn[0]=occurrence_closed_value(s,disk,N,hy,d.nodeClosed,base);
  d.cornerOn[1]=occurrence_closed_value(s,disk,N,d.corner[0],d.nodeClosed,d.cornerOn[0]);
  d.edgeClosed=apply(fact(s,"map-disk-edge-closed",pair(a,c->image),Y,g),bool_implications_conjoin(d.valid,bool_implications_conjoin(planar,simple)));
  Theorem face=truth(g,eq_reflexive(term(require_map_face_orbit(s),v->source,d.y)));
  EmptyHomAttachment first=hom_empty_predecessor(&d,0,d.y,d.yIn,truth(g,eq_reflexive(hy)),face,logic_eq_symmetry(d.zFace));
  Theorem cases=hom_empty_attach(&d,0,&first);
  ThmBody ways=view(get_thm(cases)->y,boolean.Or);
  Theorem next=hom_empty_second_attachment(&d,&first,logic_and_right(logic_assume(both(g,ways.x))));
  Theorem child=logic_and_right(logic_assume(both(g,ways.y)));
  return logic_or_cases(cases,next,child);
}
