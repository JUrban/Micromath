static Theorem occurrence_kernel_face_contained(DefinitionState *s,Theorem in){
  Symbol g=get_thm(in)->x,m=p0(X),r=p1(X),K=term(require_map_ring_kernel(s),m,r),b=context.Bvar0;
  OccurrenceFaceSpace f=occurrence_face_space(s,m,g);
  Theorem closed=fact(s,"map-ring-kernel-face-closed",m,r,g);
  Theorem inputs=bool_implications_conjoin(logic_and_left(closed),bool_implications_conjoin(in,logic_and_right(closed)));
  Theorem raw=apply(fact(s,"orbit-least",f.space,pair(Y,K),g),inputs);
  Theorem face=exact(g,proof_symm(occurrence_face_view(&f,Y)));
  return rewrite(raw,fol_object_congruence(face,set_subset(b,ctx_lift(K))));
}

static Theorem occurrence_kernel_face_step(const OccurrenceFaces *v){
  DefinitionState *s=v->s;
  Symbol x=v->anchor;
  Theorem source=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,v->anchorIn);
  Theorem at=occurrence_region_member(v,x,v->anchorIn);
  Theorem typed=fol_rewrite(v->typed,opened(require_map_preembedding_typed(s),v->pre,v->graph));
  Theorem faces=fol_rewrite(v->faces,opened(require_map_preembedding_faces(s),v->pre,v->graph));
  return bool_implications_conjoin(apply(fol_all_eliminate(typed,x),source),apply(fol_all_eliminate(faces,x),at));
}

static Theorem occurrence_face_predecessor(const OccurrenceFaceSpace *v,Symbol x,Theorem valid,Theorem live){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x;
  Theorem products=apply(fact(s,"map-rotation-products",v->map,x,g),bool_implications_conjoin(valid,live));
  return logic_and_left(logic_and_right(products));
}

static Theorem occurrence_predecessor_step(const OccurrenceFaces *v,Symbol x,Theorem inside){
  if(v->faces){
    OccurrenceFaces point=*v;point.anchor=x;point.anchorIn=inside;
    return occurrence_kernel_face_step(&point);
  }
  Theorem rule=fact(v->s,"embedding-occurs-kernel-face-step",X,x,v->g);
  return apply(rule,bool_implications_conjoin(v->occurs,inside));
}

static Theorem kernel_face_predecessor(const OccurrenceFaces *v,Symbol sourceRing,Theorem sourceValid,Theorem targetValid){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,x=v->anchor,at=v->at;
  Symbol node=require_map_node(s),edge=require_map_edge(s),face=require_map_face_orbit(s);
  Symbol nx=term(at,unary(node,v->source),x),u=term(at,unary(edge,v->source),nx),hx=term(at,v->graph,x);
  Symbol nhx=term(at,unary(node,v->target),hx),z=term(at,unary(edge,v->target),nhx),hu=term(at,v->graph,u);
  Theorem live=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,v->anchorIn);
  Theorem uLive=occurrence_field_live(&v->old,0,nx,occurrence_field_live(&v->old,1,x,live));
  Theorem fu=occurrence_face_predecessor(&v->old,x,sourceValid,live);
  Theorem rawEqual=chain(occurrence_face_step(&v->old,u,uLive),fol_object_congruence(fu,term(v->old.orbit,ctx_lift(v->old.space),b)));
  Theorem same=chain(chain(exact(g,occurrence_face_view(&v->old,u)),rawEqual),exact(g,proof_symm(occurrence_face_view(&v->old,x))));
  Theorem self=apply(fact(s,"orbit-self",v->old.space,u,g),uLive);
  Theorem onX=move_set(u,self,chain(rawEqual,exact(g,proof_symm(occurrence_face_view(&v->old,x)))));
  Theorem cover=apply(fact(s,"map-ring-kernel-face-contained",sourceRing,x,g),v->anchorIn);
  Theorem inside=occurrence_subset_member(term(face,v->source,x),v->kernel,u,cover,onX);
  Theorem sourceStep=occurrence_predecessor_step(v,u,inside);
  Theorem hxLive=logic_and_left(occurrence_predecessor_step(v,x,v->anchorIn));
  Theorem zLive=occurrence_field_live(&v->next,0,nhx,occurrence_field_live(&v->next,1,hx,hxLive));
  Theorem fz=occurrence_face_predecessor(&v->next,hx,targetValid,hxLive);
  Theorem mapped=fol_object_congruence(fu,term(at,ctx_lift(v->graph),b));
  Theorem equal=chain(chain(logic_eq_symmetry(logic_and_right(sourceStep)),mapped),logic_eq_symmetry(fz));
  OccurrenceNodes nodes={.faces=v};
  Theorem value=occurrence_target_face_cancel(&nodes,hu,z,logic_and_left(sourceStep),zLive,equal);
  return bool_implications_conjoin(inside,bool_implications_conjoin(same,value));
}

static Theorem occurrence_kernel_face_predecessor(const OccurrenceFaces *v){
  DefinitionState *s=v->s;Symbol g=v->g,source=p0(X),target=p1(X);
  Theorem patch=apply(fact(s,"embedding-occurs-patch",source,target,g),v->occurs);
  Theorem sourceValid=apply(fact(s,"embedding-patch-valid",v->source,p1(source),g),patch);
  Theorem targetValid=apply(fact(s,"embedding-occurs-ambient-valid",source,target,g),v->occurs);
  return kernel_face_predecessor(v,source,sourceValid,targetValid);
}

static Theorem occurrence_kernel_lift_face(const OccurrenceFaces *v,Symbol y,Theorem on,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=v->g,x=v->anchor,b=context.Bvar0,op=require_map_face_orbit(s),face=term(op,v->source,x);
  Symbol body=term(v->at,ctx_lift(v->graph),b);
  Theorem base=bool_implications_conjoin(v->occurs,v->anchorIn);
  Theorem range=apply(fact(s,"embedding-occurs-face-image",X,x,g),base);
  Theorem in=move_set(y,on,logic_eq_symmetry(range));
  Theorem exists=fol_rewrite(in,set_image_membership(y,face,body));
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem lifted=fol_exists_eliminate(exists),along=logic_and_left(lifted);
  Theorem contained=apply(fact(s,"map-ring-kernel-face-contained",p0(X),x,g),v->anchorIn);
  Theorem member=occurrence_subset_member(face,v->kernel,z,contained,along);
  Theorem found=logic_eq_symmetry(logic_and_right(lifted));
  return fol_exists_intro(goal,z,bool_implications_conjoin(along,bool_implications_conjoin(member,found)));
}

static Theorem occurrence_kernel_rlink(const OccurrenceFaces *v,Symbol y,Theorem minimal,Theorem yIn,Theorem link){
  DefinitionState *s=v->s;
  Symbol g=v->g,x=v->anchor,m=v->source,a=v->target,H=v->graph,b=context.Bvar0,op=require_map_face_orbit(s);
  Symbol e=unary(require_map_edge(s),m),eNext=unary(require_map_edge(s),a),ex=term(v->at,e,x);
  Symbol hx=term(v->at,H,x),hy=term(v->at,H,y),hex=term(v->at,H,ex),targetMate=term(v->at,eNext,hx);
  Symbol rlink=require_map_rlink(s),sourceFace=term(op,m,ex),yFace=term(op,m,y),targetFace=term(op,a,hex);
  Theorem read=fol_rewrite(link,opened(rlink,m,pair(x,y)));
  Theorem live=logic_and_left(read),same=logic_and_right(read);
  Theorem perm=logic_and_left(logic_and_right(fact(s,"map-permutations",m,Y,g)));
  Theorem edgeClosed=apply(fact(s,"permutation-closed-carrier",v->old.darts,e,g),perm);
  Theorem exLive=occurrence_closed_value(s,v->old.darts,e,x,edgeClosed,live);
  Theorem exFace=exact(g,occurrence_face_view(&v->old,ex)),nameY=exact(g,occurrence_face_view(&v->old,y));
  Theorem sameRaw=move_set(y,same,exFace);
  Theorem equal=occurrence_face_equal(&v->old,ex,y,sameRaw);
  Theorem self=apply(fact(s,"orbit-self",v->old.space,ex,g),exLive);
  Theorem onY=move_set(ex,self,chain(equal,logic_eq_symmetry(nameY)));
  Theorem cover=apply(fact(s,"map-ring-kernel-face-contained",p0(X),y,g),yIn);
  Theorem exIn=occurrence_subset_member(yFace,v->kernel,ex,cover,onY);
  Theorem bounds=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(v->anchorIn,exIn)));
  Theorem edge=apply(fact(s,"embedding-occurs-kernel-edge-preserving",X,x,g),bounds);

  Symbol mapper=term(v->at,ctx_lift(H),b);
  Theorem image=set_image_membership(hy,sourceFace,mapper);
  Theorem at=exact(g,proof_symm(fol_value(y,mapper)));
  Theorem chosen=fol_exists_intro(get_thm(image)->f,y,bool_implications_conjoin(same,at));
  Theorem along=fol_rewrite_reverse(chosen,image);
  Theorem orbit=apply(fact(s,"embedding-occurs-face-image",X,ex,g),bool_implications_conjoin(v->occurs,exIn));
  Theorem moved=move_set(hy,along,orbit);
  Theorem next=fol_object_congruence(edge,term(op,ctx_lift(a),b));
  Theorem onMate=move_set(hy,fol_align_conclusion(moved,set_in(hy,targetFace)),next);
  Theorem hxLive=logic_and_left(apply(fact(s,"embedding-occurs-kernel-face-step",X,x,g),
    bool_implications_conjoin(v->occurs,v->anchorIn)));
  Theorem typed=fol_align_conclusion(onMate,set_in(hy,term(op,a,targetMate)));
  Theorem target=fol_rewrite_reverse(bool_implications_conjoin(hxLive,typed),opened(rlink,a,pair(hx,hy)));
  return bool_implications_conjoin(exIn,target);
}

typedef struct {
  const OccurrenceFaces *v;
  Symbol word,normal,sourceRange,mapping,mapped,mappedRange,sourceLink,targetLink;
  Theorem support,length,typed,normalMapped;
} KernelPathImage;

static Theorem kernel_path_list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,list_truth(s,name,x,y));
}

static Theorem kernel_path_liveness(const KernelPathImage *p){
  const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;
  Symbol g=v->g,y=set_subset_witness(p->mappedRange,v->next.darts),h=both(g,set_in(y,p->mappedRange)),b=context.Bvar0;
  Theorem index=logic_and_right(logic_assume(h));
  Theorem normal=fol_object_congruence(logic_weaken(h,p->normalMapped),unary(require_function_image(s),b));
  Theorem asSet=kernel_path_list(s,"list-map-image",p->word,p->mapping,h);
  Theorem in=move_set(y,index,chain(normal,asSet));
  Theorem exists=fol_rewrite(in,set_image_membership(y,p->sourceRange,p->mapping));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem data=fol_exists_eliminate(exists);
  Theorem inside=occurrence_subset_member(p->sourceRange,v->kernel,x,p->support,logic_and_left(data));
  Theorem image=apply(fact(s,"embedding-occurs-kernel-face-step",X,x,h),bool_implications_conjoin(logic_weaken(h,v->occurs),inside));
  Symbol hx=term(v->at,v->graph,x);
  Theorem equal=fol_align_conclusion(logic_and_right(data),eq_value(y,hx));
  Theorem on=rewrite(logic_and_left(image),logic_eq_argument(sets.In,logic_eq_symmetry(equal),v->next.darts,false));
  return set_subset_intro(p->mappedRange,v->next.darts,logic_curry(on));
}

static Theorem kernel_path_index(const KernelPathImage *p,Symbol i,Theorem bound){
  const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;
  Symbol g=get_thm(bound)->x,at=v->at,len=require_list_length(s),b=context.Bvar0;
  Symbol x=term(at,p->normal,i),hx=term(at,v->graph,x),n=unary(len,p->normal);
  Symbol normalMap=unary(require_to_list(s),p->mapped),mappedEntry=term(at,normalMap,i);
  Theorem length=kernel_path_list(s,"list-length-normalized",p->word,Y,g);
  Theorem boundNormal=move_set(i,bound,logic_eq_symmetry(length));
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem present=list_index_range(s,p->normal,i,logic_weaken(g,p->typed),fol_align_conclusion(boundNormal,set_in(i,n)));
  fol_fold_end(&raw);
  Theorem in=occurrence_subset_member(p->sourceRange,v->kernel,x,p->support,present);
  Theorem read=apply(kernel_path_list(s,"list-map-value",pair(p->word,i),p->mapping,g),bound);
  Theorem show=fol_object_congruence(logic_weaken(g,p->normalMapped),term(at,b,ctx_lift(i)));
  Theorem value=chain(show,read);
  return bool_implications_conjoin(in,fol_align_conclusion(value,eq_value(mappedEntry,hx)));
}

static Theorem kernel_path_transport(const KernelPathImage *p,Theorem minimal,Theorem path){
  const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;
  Symbol g=v->g,link=require_map_rlink(s),listPath=require_list_path(s),b=context.Bvar0;
  Theorem old=fol_rewrite(path,opened(listPath,p->word,p->sourceLink));
  Theorem target=opened(listPath,p->mapped,p->targetLink);
  Symbol all=get_thm(target)->f,i=fol_witness(all,false),j=unary(require_successor(s),i);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol k=both(g,row.x),x=term(v->at,p->normal,i),y=term(v->at,p->normal,j);
  Theorem known=logic_and_right(logic_assume(k)),length=logic_weaken(k,p->length);
  Theorem iIn=move_set(i,logic_and_left(known),length),jIn=move_set(j,logic_and_right(known),length);
  Theorem first=kernel_path_index(p,i,iIn),second=kernel_path_index(p,j,jIn);
  Theorem source=apply(fol_all_eliminate(logic_weaken(k,old),i),bool_implications_conjoin(iIn,jIn));
  Theorem points=bool_implications_conjoin(logic_and_left(first),bool_implications_conjoin(logic_and_left(second),source));
  Theorem input=bool_implications_conjoin(logic_weaken(k,v->occurs),bool_implications_conjoin(logic_weaken(k,minimal),points));
  Theorem next=logic_and_right(apply(fact(s,"embedding-occurs-kernel-rlink",X,pair(x,y),k),input));
  Symbol hx=term(v->at,v->graph,x),normal=unary(require_to_list(s),p->mapped),end=term(v->at,normal,j);
  Theorem right=fol_object_congruence(logic_eq_symmetry(logic_and_right(second)),term(link,ctx_lift(v->target),pair(ctx_lift(hx),b)));
  Theorem left=fol_object_congruence(logic_eq_symmetry(logic_and_right(first)),term(link,ctx_lift(v->target),pair(b,ctx_lift(end))));
  Theorem mapped=rewrite(rewrite(next,right),left);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(mapped,row.y)));
  return fol_rewrite_reverse(rows,target);
}

static Theorem occurrence_kernel_path_image(const OccurrenceFaces *v,Theorem minimal,Theorem support,Theorem path){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,word=Y,norm=require_to_list(s),map=require_list_map(s),image=require_function_image(s),link=require_map_rlink(s);
  Symbol body=term(v->at,ctx_lift(v->graph),b),mapped=term(map,word,body),normal=unary(norm,word);
  Theorem valid=kernel_path_list(s,"list-map-valid",word,body,g);
  Theorem identity=apply(kernel_path_list(s,"to-list-identity",mapped,Y,g),valid);
  KernelPathImage p={.v=v,.word=word,.normal=normal,.sourceRange=unary(image,normal),.mapping=body,
    .mapped=mapped,.mappedRange=unary(image,unary(norm,mapped)),.sourceLink=term(link,ctx_lift(v->source),b),
    .targetLink=term(link,ctx_lift(v->target),b),.support=support,.length=kernel_path_list(s,"list-map-length",word,body,g),
    .typed=kernel_path_list(s,"to-list-valid",word,Y,g),.normalMapped=identity};
  return bool_implications_conjoin(kernel_path_liveness(&p),kernel_path_transport(&p,minimal,path));
}
