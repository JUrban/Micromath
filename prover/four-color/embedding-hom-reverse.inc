typedef struct {
  Symbol prefix,last;
  Theorem shape;
} HomWordEnd;

static HomWordEnd hom_word_end(const OccurrenceHomRing *c,Symbol word,Theorem typed,Theorem nonempty){
  DefinitionState *s=c->v->s;
  Symbol g=get_thm(nonempty)->x,last=term(c->last,word,boolean.False),n=unary(c->len,word);
  Symbol prefix=term(require_list_prefix(s),word,set_bigunion(n));
  Theorem normal=apply(kernel_path_list(s,"to-list-identity",word,Y,g),typed);
  Theorem split=apply(kernel_path_list(s,"list-nonempty-snoc-decomposition",word,Y,g),nonempty);
  return (HomWordEnd){.prefix=prefix,.last=last,.shape=chain(logic_eq_symmetry(normal),logic_and_right(split))};
}

static Theorem hom_same_face(const OccurrenceFaceSpace *v,Symbol x,Symbol y,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem face=exact(g,occurrence_face_view(v,x));
  Theorem raw=move_set(y,in,face);
  Theorem same=occurrence_face_equal(v,x,y,raw);
  return chain(chain(face,same),exact(g,proof_symm(occurrence_face_view(v,y))));
}

static Theorem hom_face_back(const OccurrenceFaceSpace *v,Symbol x,Symbol y,Theorem xLive,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem same=hom_same_face(v,x,y,in);
  Theorem self=apply(fact(v->s,"orbit-self",v->space,x,g),xLive);
  Theorem name=move_set(x,self,exact(g,proof_symm(occurrence_face_view(v,x))));
  return move_set(x,name,same);
}

static Theorem hom_nonempty_tail(const OccurrenceHomRing *c,Theorem proper){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(proper)->x,one=boolean.True,z=boolean.False,n=unary(c->len,c->tail),b=context.Bvar0;
  Symbol test=eq_value(n,z),h=both(g,test),ns=require_natural_successor(s),succ=require_successor(s);
  Theorem read=fol_rewrite(logic_weaken(h,proper),opened(require_map_proper_ring(s),v->target,c->image));
  Theorem nEq=fol_object_congruence(logic_and_right(logic_assume(h)),unary(ns,b));
  Theorem zeroNat=hom_set_law(s,"nat-zero",X,Y,h),fixed=apply(hom_arithmetic_law(s,"to-nat-identity",z,Y,h),zeroNat);
  Theorem ordinary=fol_object_congruence(fixed,unary(succ,b));
  Theorem oneEq=chain(chain(exact(h,opened(ns,z,z)),ordinary),exact(h,arithmetic_successor_zero(s)));
  Theorem length=chain(kernel_path_list(s,"list-length-normalized",c->image,Y,h),kernel_path_list(s,"list-map-length",c->word,c->mapper,h));
  length=chain(length,kernel_path_list(s,"list-cons-length",c->head,c->tail,h));
  Theorem impossible=move_set(one,logic_and_left(read),chain(chain(length,nEq),oneEq));
  Theorem deny=hom_set_law(s,"membership-irreflexive",one,Y,h);
  return hom_negated(test,logic_contradiction(impossible,fol_align_conclusion(deny,neg(get_thm(impossible)->y)),boolean.False));
}

typedef struct {
  const OccurrenceHomRing *c;
  Symbol prefix,terminal,lastPrefix,mirrorPrefix,first,tail,word,rooted;
  Symbol lifted;
  Theorem minimal,plain,valid,oldSupport,proper,notClose;
  Theorem complete,fallback,prefixTyped,prefixPositive,prefixCover,mirrorCover,prefixPath,linkAtEnd;
  Theorem firstIn,terminalIn,liftFace,liftIn,liftValue;
  Theorem mirrorShape,rootShape;
  CentralEdge edge;
} HomReversal;

static Theorem hom_along_link(const OccurrenceHomRing *c,unsigned side,Symbol x,Symbol y,Theorem onX,Theorem onY,Theorem faces){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(faces)->x,m=side?v->target:v->source;
  return apply(fact(v->s,"map-rlink-ring-from-face-match",m,pair(x,y),g),bool_implications_conjoin(onX,bool_implications_conjoin(onY,faces)));
}

static void hom_reversal_split(HomReversal *q,Theorem hom){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,x=c->head,p=c->tail,m=v->source,z=boolean.False;
  Theorem display=fol_rewrite(hom,opened(require_map_occurrence_hom_ring(s),X,Y));
  Theorem facts=logic_and_right(display),path=logic_and_left(logic_and_right(facts));
  q->oldSupport=logic_and_left(facts);
  Theorem active=hom_nonempty_tail(c,q->proper);
  HomWordEnd end=hom_word_end(c,p,logic_and_left(display),active);
  q->terminal=end.last;q->prefix=term(c->cons,x,end.prefix);
  q->fallback=apply(kernel_path_list(s,"list-last-or-fallback",p,pair(x,z),g),active);
  Theorem change=fol_object_congruence(end.shape,term(c->cons,ctx_lift(x),b));
  Theorem same=kernel_path_list(s,"list-snoc-cons",pair(x,end.prefix),end.last,g);
  q->complete=chain(change,logic_eq_symmetry(same));
  Symbol pathOp=require_list_path(s),body=term(c->link,ctx_lift(m),b);
  Theorem mapRange=fol_object_congruence(q->complete,unary(c->range,unary(c->norm,b)));
  Theorem bounds=rewrite(q->oldSupport,fol_object_congruence(mapRange,set_subset(b,ctx_lift(v->kernel))));
  Theorem inPath=rewrite(path,fol_object_congruence(q->complete,term(pathOp,b,ctx_comp(body,ctx_keep(context.Tail)))));
  Theorem premises=bool_implications_conjoin(v->occurs,bool_implications_conjoin(q->minimal,bool_implications_conjoin(bounds,inPath)));
  Theorem supported=apply(fact(s,"embedding-occurs-kernel-path-prefix-mates",X,pair(q->prefix,end.last),g),premises);
  q->prefixCover=logic_and_left(supported);q->mirrorCover=logic_and_right(supported);
  Theorem proof=apply(kernel_path_list(s,"list-path-snoc-split",pair(q->prefix,end.last),body,g),inPath);
  q->prefixPath=logic_and_left(proof);
  Theorem positive=hom_cons_positive(c,x,end.prefix,g),nonempty=set_member_nonempty(unary(c->len,q->prefix),z,positive);
  q->prefixPositive=positive;q->lastPrefix=term(c->last,q->prefix,z);
  q->linkAtEnd=hom_read_link(s,m,q->lastPrefix,end.last,apply(logic_and_right(proof),nonempty));
  q->prefixTyped=kernel_path_list(s,"list-cons-valid",x,end.prefix,g);
  Theorem sides=hom_cons_bounds(c,x,p,v->kernel,q->oldSupport);
  q->firstIn=logic_and_left(sides);
  Theorem endMember=apply(kernel_path_list(s,"list-last-or-member",p,z,g),active);
  q->terminalIn=occurrence_subset_member(hom_word_range(c,p),v->kernel,end.last,logic_and_right(sides),endMember);
}

static void hom_reversal_point(HomReversal *q,Theorem hom){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,a=v->target,x=c->head,y=q->terminal,hx=c->imageHead,hy=hom_image(c,y);
  Symbol ey=term(v->at,q->edge.edge[1],hy);
  Theorem close=apply(fact(s,"embedding-occurs-hom-ring-closing-image",X,Y,g),hom);
  Theorem shift=fol_object_congruence(q->fallback,term(v->at,ctx_lift(v->graph),b));
  close=rewrite(close,fol_object_congruence(shift,term(c->link,ctx_lift(a),pair(b,ctx_lift(hx)))));
  Theorem ambient=fol_rewrite(close,opened(c->link,a,pair(hy,hx)));
  Theorem eyLive=occurrence_field_live(&v->next,0,hy,logic_and_left(ambient));
  Theorem where=hom_face_back(&v->next,ey,hx,eyLive,logic_and_right(ambient));
  Theorem inputs=bool_implications_conjoin(v->occurs,bool_implications_conjoin(q->firstIn,where));
  Theorem exists=apply(fact(s,"embedding-occurs-lift-face-dart",X,pair(x,ey),g),inputs);
  q->lifted=fol_witness(get_thm(exists)->y,true);
  Theorem data=fol_exists_eliminate(exists);
  q->liftFace=logic_and_left(data);q->liftIn=logic_and_left(logic_and_right(data));q->liftValue=logic_and_right(logic_and_right(data));
}

static void hom_reversal_word(HomReversal *q){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,m=v->source,z=boolean.False,snoc=require_list_snoc(s),mirror=require_map_mirror_ring(s);
  Theorem nonempty=set_member_nonempty(unary(c->len,q->prefix),z,q->prefixPositive);
  HomWordEnd end=hom_word_end(c,q->prefix,q->prefixTyped,nonempty);
  q->first=term(v->at,q->edge.edge[0],end.last);q->tail=term(mirror,m,end.prefix);
  q->word=term(snoc,term(mirror,m,q->prefix),q->lifted);q->rooted=term(c->cons,q->first,term(snoc,q->tail,q->lifted));
  q->mirrorPrefix=term(mirror,m,q->prefix);
  Theorem same=fol_object_congruence(end.shape,term(mirror,ctx_lift(m),b));
  Theorem flipped=fact(s,"ring-mirror-snoc",pair(m,end.prefix),end.last,g);
  q->mirrorShape=chain(same,flipped);
  Theorem append=fol_object_congruence(q->mirrorShape,term(snoc,b,ctx_lift(q->lifted)));
  Theorem root=kernel_path_list(s,"list-snoc-cons",pair(q->first,q->tail),q->lifted,g);
  q->rootShape=chain(append,root);
}

static Theorem hom_reversal_image(const HomReversal *q){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,a=v->target,x=q->lifted,y=q->terminal,snoc=require_list_snoc(s),mirror=require_map_mirror_ring(s);
  Symbol w=term(c->map,q->prefix,c->mapper),hy=hom_image(c,y),ey=term(v->at,q->edge.edge[1],hy),body=ctx_comp(c->mapper,ctx_keep(context.Tail));
  Theorem reverse=apply(fact(s,"embedding-occurs-mirror-kernel-word-image",X,q->prefix,g),
    bool_implications_conjoin(v->occurs,bool_implications_conjoin(q->minimal,bool_implications_conjoin(q->prefixCover,q->mirrorCover))));
  Theorem commuted=kernel_path_list(s,"list-map-snoc",pair(q->mirrorPrefix,x),c->mapper,g);
  Theorem first=fol_object_congruence(reverse,term(snoc,b,ctx_lift(hom_image(c,x))));
  Theorem second=fol_object_congruence(q->liftValue,term(snoc,ctx_lift(term(mirror,a,w)),b));
  Theorem newImage=chain(chain(commuted,first),second);
  Theorem mapped=fol_object_congruence(q->complete,term(c->map,b,body));
  Theorem old=chain(mapped,kernel_path_list(s,"list-map-snoc",pair(q->prefix,y),c->mapper,g));
  Theorem reverseOld=fol_object_congruence(old,term(mirror,ctx_lift(a),b));
  Theorem shaped=chain(reverseOld,fact(s,"ring-mirror-snoc",pair(a,w),hy,g));
  Theorem rotated=fol_object_congruence(shaped,unary(require_list_rotate_once(s),b));
  Theorem snocEq=fact(s,"ring-rotate-cons",ey,term(mirror,a,w),g);
  Theorem opposite=chain(rotated,snocEq);
  Theorem headTail=fol_object_congruence(logic_eq_symmetry(q->rootShape),term(c->map,b,body));
  return chain(chain(headTail,newImage),logic_eq_symmetry(opposite));
}

static Theorem hom_reversal_path(const HomReversal *q){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,m=v->source,x=c->head,z=q->lifted,e=q->edge.edge[0],ex=term(v->at,e,x),path=require_list_path(s);
  Symbol prefixRange=hom_word_range(c,q->prefix),body=term(c->link,ctx_lift(m),b),zero=boolean.False;
  Theorem covered=apply(truth(g,set_subset_transitive(prefixRange,v->kernel,v->old.darts)),bool_implications_conjoin(q->prefixCover,v->kernelSubset));
  Theorem guard=bool_implications_conjoin(q->valid,bool_implications_conjoin(q->plain,bool_implications_conjoin(covered,q->prefixPath)));
  Theorem reversed=apply(fact(s,"map-rlink-mirror-path",pair(m,q->prefix),Y,g),guard);
  Theorem oldPath=rewrite(logic_and_right(reversed),fol_object_congruence(q->mirrorShape,term(path,b,ctx_comp(body,ctx_keep(context.Tail)))));
  Theorem normQ=apply(kernel_path_list(s,"to-list-identity",q->prefix,Y,g),q->prefixTyped);
  Theorem normLen=kernel_path_list(s,"list-length-normalized",q->prefix,Y,g);
  Theorem active=move_set(zero,q->prefixPositive,logic_eq_symmetry(normLen));
  Theorem last=apply(fact(s,"ring-mirror-last",m,q->prefix,g),active);
  Theorem addressed=fol_object_congruence(normQ,term(v->at,b,ctx_lift(zero)));
  Symbol cut=view(q->prefix,c->cons).y;
  Theorem head=chain(addressed,kernel_path_list(s,"list-cons-head",x,cut,g));
  Theorem lasts=chain(last,fol_object_congruence(head,term(v->at,ctx_lift(e),b)));
  Theorem toCons=fol_object_congruence(q->mirrorShape,term(c->last,b,ctx_lift(zero)));
  Theorem toTail=kernel_path_list(s,"list-last-or-cons",pair(q->first,q->tail),zero,g);
  Theorem final=chain(logic_eq_symmetry(chain(toCons,toTail)),lasts);

  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,q->firstIn);
  Theorem eLive=occurrence_field_live(&v->old,0,x,xLive);
  Theorem zLive=occurrence_subset_member(v->kernel,v->old.darts,z,v->kernelSubset,q->liftIn);
  Symbol face=require_map_face_orbit(s);
  Theorem same=fol_object_congruence(occurrence_edge_returns(&q->edge,0,x,xLive),term(face,ctx_lift(m),b));
  Theorem close=hom_along_link(c,0,ex,z,eLive,zLive,chain(same,hom_same_face(&v->old,x,z,q->liftFace)));
  Theorem advance=fol_object_congruence(logic_eq_symmetry(final),term(c->link,ctx_lift(m),pair(b,ctx_lift(z))));
  Theorem fresh=rewrite(close,advance);
  return apply(fact(s,"map-rlink-list-path-snoc",pair(m,q->first),pair(q->tail,z),g),bool_implications_conjoin(oldPath,fresh));
}

static Theorem hom_reversal_support(const HomReversal *q){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,u=q->lifted,old=q->mirrorPrefix,R=hom_word_range(c,old);
  Theorem point=apply(truth(g,set_singleton_subset_member(u,v->kernel)),q->liftIn);
  Theorem cover=apply(truth(g,set_union_subset(R,set_singleton(u),v->kernel)),bool_implications_conjoin(q->mirrorCover,point));
  Theorem typed=kernel_path_list(s,"list-snoc-valid",old,u,g);
  Theorem fixed=apply(kernel_path_list(s,"to-list-identity",q->word,Y,g),typed);
  Theorem display=chain(fol_object_congruence(fixed,unary(c->range,b)),kernel_path_list(s,"list-snoc-image",old,u,g));
  Theorem range=fol_object_congruence(q->rootShape,unary(c->range,unary(c->norm,b)));
  Theorem same=chain(logic_eq_symmetry(range),display);
  return rewrite(cover,fol_object_congruence(logic_eq_symmetry(same),set_subset(b,ctx_lift(v->kernel))));
}

static Theorem hom_reversal_defective(const HomReversal *q,Theorem support){
  const OccurrenceHomRing *c=q->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,m=v->source,x=c->head,z=q->lifted,y=q->terminal,head=q->first;
  Symbol E=q->edge.edge[0],e=q->edge.edge[1],ez=term(v->at,E,z),hy=hom_image(c,y),tail=term(require_list_snoc(s),q->tail,z);
  Symbol last=term(c->last,tail,head),test=term(c->link,m,pair(last,head)),h=both(g,test);
  Theorem lastEq=kernel_path_list(s,"list-last-or-snoc",pair(q->tail,z),head,h);
  Theorem align=fol_object_congruence(lastEq,term(c->link,ctx_lift(m),pair(b,ctx_lift(head))));
  Theorem ready=rewrite(logic_and_right(logic_assume(h)),align);
  Theorem headIn=logic_and_left(hom_cons_bounds(c,head,tail,v->kernel,logic_weaken(h,support)));
  Theorem source=bool_implications_conjoin(logic_weaken(h,q->liftIn),bool_implications_conjoin(headIn,ready));
  Theorem guards=bool_implications_conjoin(logic_weaken(h,v->occurs),bool_implications_conjoin(logic_weaken(h,q->minimal),source));
  Theorem ezIn=logic_and_left(apply(fact(s,"embedding-occurs-kernel-rlink",X,pair(z,head),h),guards));
  Theorem headFace=logic_and_right(fol_rewrite(ready,opened(c->link,m,pair(z,head))));
  Theorem end=logic_and_right(fol_rewrite(logic_weaken(h,q->linkAtEnd),opened(c->link,m,pair(q->lastPrefix,y))));
  Theorem face=hom_same_face(&v->old,ez,head,headFace),on=move_set(y,end,logic_eq_symmetry(face));
  Theorem internal=bool_implications_conjoin(logic_weaken(h,v->occurs),bool_implications_conjoin(logic_weaken(h,q->minimal),bool_implications_conjoin(logic_weaken(h,q->liftIn),ezIn)));
  Theorem edge=apply(fact(s,"embedding-occurs-kernel-edge-preserving",X,z,h),internal);
  Theorem lift=fol_object_congruence(logic_weaken(h,q->liftValue),term(v->at,ctx_lift(e),b));
  Theorem typed=apply(fact(s,"embedding-occurs-kernel-face-step",X,y,h),bool_implications_conjoin(logic_weaken(h,v->occurs),logic_weaken(h,q->terminalIn)));
  Theorem equality=chain(chain(edge,lift),occurrence_edge_returns(&q->edge,1,hy,logic_and_left(typed)));
  Theorem same=apply(fact(s,"embedding-occurs-face-injective",X,pair(ez,y),h),
    bool_implications_conjoin(logic_weaken(h,v->occurs),bool_implications_conjoin(ezIn,bool_implications_conjoin(on,equality))));
  Theorem zLive=occurrence_subset_member(v->kernel,v->old.darts,z,v->kernelSubset,logic_weaken(h,q->liftIn));
  Theorem eq=fol_object_congruence(logic_eq_symmetry(same),term(v->at,ctx_lift(E),b));
  Theorem ey=chain(eq,occurrence_edge_returns(&q->edge,0,z,zLive));
  Symbol faceOp=require_map_face_orbit(s);
  Theorem eyFace=fol_object_congruence(ey,term(faceOp,ctx_lift(m),b));
  Theorem sameClass=chain(eyFace,logic_eq_symmetry(hom_same_face(&v->old,x,z,logic_weaken(h,q->liftFace))));
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,logic_weaken(h,q->firstIn));
  Theorem yLive=occurrence_subset_member(v->kernel,v->old.darts,y,v->kernelSubset,logic_weaken(h,q->terminalIn));
  Theorem old=hom_along_link(c,0,y,x,yLive,xLive,sameClass);
  Theorem retarget=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,q->fallback)),term(c->link,ctx_lift(m),pair(b,ctx_lift(x))));
  Theorem obtained=rewrite(old,retarget);
  Theorem denied=fol_align_conclusion(logic_weaken(h,q->notClose),neg(get_thm(obtained)->y));
  return hom_negated(test,logic_contradiction(obtained,denied,boolean.False));
}

static Theorem occurrence_hom_reverse(const OccurrenceHomRing *c,Theorem minimal,Theorem hom,Theorem no,Symbol goal){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,m=v->source,a=v->target,op=require_map_simple_rlink_ring(s);
  Theorem emb=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),v->occurs);
  Symbol r=p1(p0(X));
  Theorem source=apply(fact(s,"embedding-patch-valid",m,r,g),emb),geo=apply(fact(s,"embedding-patch-geometry",m,r,g),emb);
  Theorem actual=fol_rewrite(geo,opened(require_map_patch_geometry(s),m,r));
  Theorem sourcePlain=logic_and_left(logic_and_right(logic_and_right(actual)));
  Theorem eligible=apply(fact(s,"minimal-map-eligible",a,Y,g),minimal);
  Theorem fields=fol_rewrite(eligible,opened(require_map_eligible(s),a,a));
  Theorem ambientPlain=logic_and_left(logic_and_right(logic_and_right(fields)));
  Theorem guard=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(hom,no)));
  Theorem proper=apply(fact(s,"embedding-occurs-hom-ring-proper",X,Y,g),guard);
  HomReversal q={.c=c,.minimal=minimal,.plain=sourcePlain,.valid=source,.proper=proper,.notClose=no,
    .edge=occurrence_central_edges(v,minimal)};
  hom_reversal_split(&q,hom);
  hom_reversal_point(&q,hom);
  hom_reversal_word(&q);
  Theorem support=hom_reversal_support(&q),path=hom_reversal_path(&q),imageEq=hom_reversal_image(&q);
  Theorem data=fol_rewrite(hom,opened(require_map_occurrence_hom_ring(s),X,Y));
  Theorem simple=logic_and_right(logic_and_right(logic_and_right(data)));
  Theorem opposite=apply(fact(s,"map-rlink-ring-reverse",pair(a,c->image),Y,g),bool_implications_conjoin(ambientPlain,simple));
  Symbol mirror=term(require_map_mirror_ring(s),a,c->image),rotated=unary(require_list_rotate_once(s),mirror);
  Theorem rotation=fact(s,"ring-rotate-rlink",a,mirror,g);
  Theorem fresh=rewrite(opposite,logic_eq_symmetry(rotation));
  Theorem use=fol_object_congruence(logic_eq_symmetry(imageEq),term(op,ctx_lift(a),b));
  Theorem ring=rewrite(fol_align_conclusion(fresh,term(op,a,rotated)),use);
  Symbol tail=term(require_list_snoc(s),q.tail,q.lifted),root=pair(q.first,tail);
  Theorem typed=kernel_path_list(s,"list-snoc-valid",q.tail,q.lifted,g);
  Theorem shown=bool_implications_conjoin(typed,bool_implications_conjoin(support,bool_implications_conjoin(path,ring)));
  Theorem newHom=fol_rewrite_reverse(shown,opened(require_map_occurrence_hom_ring(s),X,root));
  Theorem defective=hom_reversal_defective(&q,support);

  Theorem mapped=kernel_path_list(s,"list-map-length",q.rooted,c->mapper,g);
  Theorem lenImage=fol_object_congruence(imageEq,unary(c->len,b));
  Theorem lenRot=logic_and_right(fact(s,"ring-rotate-shape",mirror,Y,g));
  Theorem lenMirror=logic_and_right(fact(s,"ring-mirror-shape",a,c->image,g));
  Theorem before=kernel_path_list(s,"list-length-normalized",c->image,Y,g);
  Theorem lenOld=kernel_path_list(s,"list-map-length",c->word,c->mapper,g);
  Theorem size=chain(chain(chain(chain(chain(logic_eq_symmetry(mapped),lenImage),lenRot),lenMirror),before),lenOld);
  Theorem result=bool_implications_conjoin(newHom,bool_implications_conjoin(defective,bool_implications_conjoin(imageEq,size)));
  return fol_exists_intro(goal,root,result);
}
