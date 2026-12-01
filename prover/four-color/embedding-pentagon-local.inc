static Theorem occurrence_named_face_step(const OccurrenceFaceSpace *v,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x,y=term(v->at,v->face,x);
  Theorem step=occurrence_face_step(v,x,live);
  return chain(chain(exact(g,occurrence_face_view(v,x)),step),exact(g,proof_symm(occurrence_face_view(v,y))));
}

static Theorem occurrence_rotation_node_face(const OccurrenceNodes *n,const CentralEdge *edges,unsigned side,Symbol z,Theorem live){
  const OccurrenceFaces *v=n->faces;const OccurrenceFaceSpace *a=side?&v->next:&v->old;
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,b=context.Bvar0,at=v->at,E=edges->edge[side],N=unary(require_map_node(s),a->map);
  Symbol f=term(at,a->face,z),nf=term(at,N,f);
  Theorem facts=bool_implications_conjoin(logic_weaken(g,n->valid[side]),live);
  Theorem law=apply(fact(s,"map-rotation-products",a->map,z,g),facts);
  Theorem product=logic_and_right(logic_and_right(law));
  Theorem fLive=occurrence_closed_value(s,a->darts,a->face,z,a->closed,live);
  Theorem nfLive=occurrence_field_live(a,1,f,fLive);
  Theorem twice=occurrence_edge_returns(edges,side,nf,nfLive);
  Theorem moved=fol_object_congruence(product,term(at,ctx_lift(E),b));
  return chain(logic_eq_symmetry(twice),moved);
}

static Theorem occurrence_cubic_face_edge(const OccurrenceNodes *n,const CentralEdge *edges,Symbol x,Theorem in){
  const OccurrenceFaces *v=n->faces;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,N=n->node,E=edges->edge[0],at=v->at,nx=term(at,N,x),nnx=term(at,N,nx);
  Theorem live=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,in);
  Theorem second=occurrence_field_live(&v->old,1,nx,occurrence_field_live(&v->old,1,x,live));
  Theorem product=occurrence_face_predecessor(&v->old,nnx,logic_weaken(g,n->valid[0]),second);
  Theorem cube=occurrence_node_cubic(n,x,in);
  Theorem step=fol_object_congruence(logic_eq_symmetry(cube),term(at,ctx_lift(v->old.face),term(at,ctx_lift(E),b)));
  return chain(step,product);
}

static Theorem occurrence_kernel_face_advance(const OccurrenceFaces *v,Symbol x,Theorem inside){
  return occurrence_closed_value(v->s,v->kernel,v->old.face,x,v->kernelClosed,inside);
}

static Theorem occurrence_kernel_image_face(const OccurrenceFaces *v,Symbol x,Theorem inside){
  Symbol g=get_thm(inside)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->occurs),inside);
  return apply(fact(v->s,"embedding-occurs-kernel-face-step",X,x,g),data);
}

static Theorem occurrence_kernel_image_edge(const OccurrenceFaces *v,Symbol x,Theorem minimal,Theorem inside,Theorem mate){
  Symbol g=get_thm(inside)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,minimal),bool_implications_conjoin(inside,mate)));
  return apply(fact(v->s,"embedding-occurs-kernel-edge-preserving",X,x,g),data);
}

static Theorem occurrence_kernel_image_node(const OccurrenceNodes *n,const CentralEdge *edges,Symbol x,Theorem xIn,Theorem nxIn){
  const OccurrenceFaces *v=n->faces;DefinitionState *s=v->s;
  Symbol g=get_thm(xIn)->x,b=context.Bvar0,N=n->node,E=edges->edge[0],E1=edges->edge[1],N1=unary(require_map_node(s),v->target),at=v->at;
  Symbol nx=term(at,N,x),enx=term(at,E,nx),hx=term(at,v->graph,x),nhx=term(at,N1,hx);
  Theorem predecessor=apply(fact(s,"embedding-occurs-kernel-face-predecessor",X,x,g),bool_implications_conjoin(logic_weaken(g,v->occurs),xIn));
  Theorem nxLive=occurrence_subset_member(v->kernel,v->old.darts,nx,v->kernelSubset,nxIn);
  Theorem back=occurrence_edge_returns(edges,0,nx,nxLive);
  Theorem eIn=logic_and_left(predecessor),mate=rewrite(nxIn,logic_eq_argument(sets.In,logic_eq_symmetry(back),v->kernel,false));
  Theorem image=occurrence_kernel_image_edge(v,enx,n->minimal,eIn,mate);
  Theorem first=fol_object_congruence(logic_eq_symmetry(back),term(at,ctx_lift(v->graph),b));
  Theorem forward=fol_object_congruence(logic_and_right(logic_and_right(predecessor)),term(at,ctx_lift(E1),b));
  Theorem hxLive=logic_and_left(occurrence_kernel_image_face(v,x,xIn));
  Theorem cycle=occurrence_edge_returns(edges,1,nhx,occurrence_field_live(&v->next,1,hx,hxLive));
  return chain(chain(chain(first,image),forward),cycle);
}

static Theorem occurrence_spoke_link_lift(const OccurrenceFaces *v,Symbol y,Theorem minimal,Theorem yIn,Theorem data){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,x=v->anchor,m=v->source,at=v->at,N=unary(require_map_node(s),m);
  OccurrenceNodes n=occurrence_nodes(v,minimal);CentralEdge edges=occurrence_central_edges(v,minimal);
  Symbol ex=term(at,edges.edge[0],x),fex=term(at,v->old.face,ex),ffex=term(at,v->old.face,fex),nx=term(at,N,x),ny=term(at,N,y);
  Symbol face=require_map_face_orbit(s),F1=v->next.face;
  Theorem link=logic_and_left(data),ambient=logic_and_right(data),xIn=v->anchorIn;
  Theorem input=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(xIn,bool_implications_conjoin(yIn,link))));
  Theorem exIn=logic_and_left(apply(fact(s,"embedding-occurs-kernel-rlink",X,pair(x,y),g),input));
  Theorem fexIn=occurrence_kernel_face_advance(v,ex,exIn),ffexIn=occurrence_kernel_face_advance(v,fex,fexIn);
  Theorem eImage=occurrence_kernel_image_edge(v,x,minimal,xIn,exIn);
  Theorem fImage=logic_and_right(occurrence_kernel_image_face(v,ex,exIn));
  Theorem ffImage=logic_and_right(occurrence_kernel_image_face(v,fex,fexIn));
  Theorem each=fol_object_congruence(fImage,term(at,ctx_lift(F1),b));
  Theorem edge=fol_object_congruence(eImage,term(at,ctx_lift(F1),term(at,ctx_lift(F1),b)));
  Theorem equal=chain(ambient,logic_eq_symmetry(chain(chain(ffImage,each),edge)));
  Theorem exLive=occurrence_subset_member(v->kernel,v->old.darts,ex,v->kernelSubset,exIn);
  Theorem fexLive=occurrence_subset_member(v->kernel,v->old.darts,fex,v->kernelSubset,fexIn);
  Theorem yInFace=logic_and_right(fol_rewrite(link,opened(require_map_rlink(s),m,pair(x,y))));
  Theorem faceSteps=chain(occurrence_named_face_step(&v->old,ex,exLive),occurrence_named_face_step(&v->old,fex,fexLive));
  Theorem along=move_set(y,yInFace,faceSteps);
  Theorem query=bool_implications_conjoin(v->occurs,bool_implications_conjoin(ffexIn,bool_implications_conjoin(along,logic_eq_symmetry(equal))));
  Theorem same=logic_eq_symmetry(apply(fact(s,"embedding-occurs-face-injective",X,pair(ffex,y),g),query));

  Theorem square=occurrence_cubic_face_edge(&n,&edges,x,xIn);
  Symbol nnx=term(at,N,nx),ennx=term(at,edges.edge[0],nnx);
  Theorem rotated=occurrence_rotation_node_face(&n,&edges,0,fex,fexLive);
  Theorem moved=fol_object_congruence(same,term(at,ctx_lift(N),b));
  Theorem edgeX=fol_object_congruence(square,term(at,ctx_lift(edges.edge[0]),b));
  Theorem nyValue=chain(chain(moved,rotated),edgeX);
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,xIn);
  Theorem nxLive=occurrence_field_live(&v->old,1,x,xLive),nnxLive=occurrence_field_live(&v->old,1,nx,nxLive);
  Theorem ennxLive=occurrence_field_live(&v->old,0,nnx,nnxLive);
  Theorem pred=occurrence_face_predecessor(&v->old,nx,n.valid[0],nxLive);
  Theorem set=term(face,ctx_lift(m),b);
  Theorem orbit=chain(chain(fol_object_congruence(nyValue,set),occurrence_named_face_step(&v->old,ennx,ennxLive)),fol_object_congruence(pred,set));
  return bool_implications_conjoin(same,fol_align_conclusion(logic_eq_symmetry(orbit),eq_value(term(face,m,nx),term(face,m,ny))));
}

static Theorem occurrence_ambient_spoke_around(const OccurrenceNodes *n,const CentralEdge *edges,Symbol y,Theorem yLive,Theorem step){
  const OccurrenceFaces *v=n->faces;DefinitionState *s=v->s;
  Symbol g=get_thm(step)->x,b=context.Bvar0,at=v->at,a=v->target,F=v->next.face,E=edges->edge[1],N=unary(require_map_node(s),a);
  Symbol ey=term(at,E,y),fey=term(at,F,ey),ny=term(at,N,y);
  Theorem fyLive=occurrence_closed_value(s,v->next.darts,F,ey,v->next.closed,occurrence_field_live(&v->next,0,y,yLive));
  Theorem nodeFace=occurrence_rotation_node_face(n,edges,1,fey,fyLive);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,n->valid[1]),bool_implications_conjoin(logic_weaken(g,n->minimal),yLive));
  Theorem square=logic_and_left(apply(fact(s,"map-minimal-spoke-node",a,y,g),guard));
  Theorem shown=chain(exact(g,proof_symm(opened(require_map_spoke(s),a,y))),square);
  Theorem nx=chain(chain(fol_object_congruence(step,term(at,ctx_lift(N),b)),nodeFace),fol_object_congruence(shown,term(at,ctx_lift(E),b)));
  Theorem product=occurrence_face_predecessor(&v->next,ny,logic_weaken(g,n->valid[1]),occurrence_field_live(&v->next,1,y,yLive));
  return chain(fol_object_congruence(nx,term(at,ctx_lift(F),b)),product);
}

static Theorem occurrence_spoke_link_close(const OccurrenceFaces *v,Symbol y,Theorem minimal,Theorem yIn,Theorem data){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,x=v->anchor,m=v->source,at=v->at;
  OccurrenceNodes n=occurrence_nodes(v,minimal);CentralEdge edges=occurrence_central_edges(v,minimal);
  Symbol N=n.node,E=edges.edge[0],F=v->old.face,nx=term(at,N,x),ny=term(at,N,y),fx=term(at,F,nx);
  Symbol hy=term(at,v->graph,y),ey=term(at,E,y),enx=term(at,E,nx),face=require_map_face_orbit(s);
  Theorem same=logic_and_left(data),extra=logic_and_right(data),nxIn=logic_and_left(extra),ambient=logic_and_right(extra);
  Theorem yLive=occurrence_subset_member(v->kernel,v->old.darts,y,v->kernelSubset,yIn);
  Theorem nyLive=occurrence_field_live(&v->old,1,y,yLive);
  Theorem ySelf=apply(fact(s,"orbit-self",v->old.space,ny,g),nyLive);
  Theorem onNx=move_set(ny,ySelf,chain(exact(g,proof_symm(occurrence_face_view(&v->old,ny))),logic_eq_symmetry(same)));
  Theorem class=term(face,m,nx),contained=apply(fact(s,"map-ring-kernel-face-contained",p0(X),nx,g),nxIn);
  Theorem nyIn=occurrence_subset_member(class,v->kernel,ny,contained,onNx);
  Theorem xMap=occurrence_kernel_image_node(&n,&edges,x,v->anchorIn,nxIn),yMap=occurrence_kernel_image_node(&n,&edges,y,yIn,nyIn);
  Theorem hyLive=logic_and_left(occurrence_kernel_image_face(v,y,yIn));
  Theorem around=occurrence_ambient_spoke_around(&n,&edges,hy,hyLive,ambient);
  Theorem xStep=occurrence_kernel_image_face(v,nx,nxIn);
  Theorem lifted=fol_object_congruence(xMap,term(at,ctx_lift(v->next.face),b));
  Theorem output=chain(chain(chain(logic_and_right(xStep),lifted),around),logic_eq_symmetry(yMap));
  Theorem fxIn=occurrence_kernel_face_advance(v,nx,nxIn);
  Theorem nxLive=occurrence_subset_member(v->kernel,v->old.darts,nx,v->kernelSubset,nxIn);
  Theorem onFx=move_set(ny,onNx,occurrence_named_face_step(&v->old,nx,nxLive));
  Theorem query=bool_implications_conjoin(v->occurs,bool_implications_conjoin(fxIn,bool_implications_conjoin(onFx,output)));
  Theorem point=apply(fact(s,"embedding-occurs-face-injective",X,pair(fx,ny),g),query);

  Theorem nstep=occurrence_rotation_node_face(&n,&edges,0,nx,nxLive);
  Theorem nyStep=chain(fol_object_congruence(logic_eq_symmetry(point),term(at,ctx_lift(N),b)),nstep);
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,v->anchorIn);
  Theorem lastStep=occurrence_face_predecessor(&v->old,x,n.valid[0],xLive);
  Theorem faceBody=term(face,ctx_lift(m),b);
  Theorem eLive=occurrence_field_live(&v->old,0,y,yLive),enxLive=occurrence_field_live(&v->old,0,nx,nxLive);
  Theorem before=chain(occurrence_named_face_step(&v->old,ey,eLive),fol_object_congruence(occurrence_cubic_face_edge(&n,&edges,y,yIn),faceBody));
  Theorem after=chain(chain(fol_object_congruence(nyStep,faceBody),occurrence_named_face_step(&v->old,enx,enxLive)),fol_object_congruence(lastStep,faceBody));
  Symbol link=require_map_rlink(s);
  Theorem facts=bool_implications_conjoin(yLive,bool_implications_conjoin(xLive,chain(before,after)));
  Theorem result=apply(fact(s,"map-rlink-ring-from-face-match",m,pair(y,x),g),facts);
  return fol_align_conclusion(result,term(link,m,pair(y,x)));
}
