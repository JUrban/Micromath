typedef struct {
  const OccurrenceFaces *faces;
  Symbol edge[2],node,spoke,ring;
  Theorem valid[2],quasicubic,minimal;
} OccurrenceNodes;

static Theorem occurrence_field_live(const OccurrenceFaceSpace *v,unsigned field,Symbol x,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x;
  Symbol graph=field==0?unary(require_map_edge(s),v->map):unary(require_map_node(s),v->map);
  Theorem raw=fact(s,"map-closed-carrier",v->map,Y,g);
  Theorem rows=fol_rewrite(raw,opened(require_map_closed(s),v->map,v->darts));
  Theorem closed=field==0?logic_and_left(rows):logic_and_left(logic_and_right(rows));
  return occurrence_closed_value(s,v->darts,graph,x,closed,in);
}

static Theorem occurrence_kernel_transport(const OccurrenceNodes *n,Symbol x,Symbol z,Theorem xIn,Theorem zLive,Theorem same){
  const OccurrenceFaces *v=n->faces;DefinitionState *s=v->s;
  Symbol g=get_thm(xIn)->x,b=context.Bvar0,space=pair(v->source,n->ring),kernel=require_map_ring_kernel(s);
  Theorem expanded=opened(kernel,v->source,n->ring);
  Theorem input=fol_rewrite(xIn,occurrence_select_member(s,expanded,x));
  Theorem from=fact(s,"map-face-band-complement",space,x,g),to=fact(s,"map-face-band-complement",space,z,g);
  Theorem known=rewrite(logic_and_right(input),from);
  ThmBody set=view(get_thm(known)->y,sets.Disjoint);
  Theorem face=chain(chain(exact(g,occurrence_face_view(&v->old,x)),same),exact(g,proof_symm(occurrence_face_view(&v->old,z))));
  Theorem move=fol_object_congruence(face,term(sets.Disjoint,b,ctx_lift(set.y)));
  Theorem away=rewrite(rewrite(known,move),logic_eq_symmetry(to));
  return fol_rewrite_reverse(bool_implications_conjoin(zLive,away),occurrence_select_member(s,expanded,z));
}

static Theorem occurrence_central_member(const OccurrenceNodes *n,Symbol x){
  const OccurrenceFaces *v=n->faces;
  Symbol op=require_map_edge_central(v->s);
  Theorem def=opened(op,pair(v->source,v->target),v->graph);
  return occurrence_select_member(v->s,def,x);
}

static Theorem occurrence_node_triple(const OccurrenceNodes *n,Symbol x,Theorem in){
  const OccurrenceFaces *v=n->faces;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,m=v->source,r=n->ring,orb=require_map_face_orbit(s);
  Symbol rim=unary(require_function_image(s),unary(require_to_list(s),r)),zone=term(orb,m,x);
  Theorem kernel=opened(require_map_ring_kernel(s),m,r);
  Theorem known=fol_rewrite(in,occurrence_select_member(s,kernel,x)),live=logic_and_left(known);
  Theorem apart=rewrite(logic_and_right(known),fact(s,"map-face-band-complement",pair(m,r),x,g));
  Theorem self=apply(fact(s,"orbit-self",v->old.space,x,g),live);
  Theorem named=move_set(x,self,exact(g,proof_symm(occurrence_face_view(&v->old,x))));
  Theorem off=set_disjoint_member(zone,rim,x,apart,named);
  Theorem raw=fol_rewrite(logic_weaken(g,n->quasicubic),opened(require_map_quasicubic(s),m,r));
  Theorem value=apply(fol_all_eliminate(raw,x),bool_implications_conjoin(live,off));
  Symbol space=pair(v->old.darts,n->node),nodeOrbit=require_map_node_orbit(s);
  Theorem fields=fact(s,"map-permutations",m,Y,g);
  Theorem perm=logic_and_left(logic_and_right(logic_and_right(fields)));
  Theorem typed=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(perm,live));
  FolFold unfold;
  fol_unfold_begin(&unfold,nodeOrbit);
  Theorem law=apply(fact(s,"permutation-orbit-three",space,x,g),bool_implications_conjoin(typed,value));
  fol_fold_end(&unfold);
  return law;
}

static Theorem occurrence_node_cubic(const OccurrenceNodes *n,Symbol x,Theorem in){
  return logic_and_left(occurrence_node_triple(n,x,in));
}

static Theorem occurrence_spoke_at(const OccurrenceNodes *n,unsigned side,Symbol x,Theorem live){
  const OccurrenceFaces *v=n->faces;Symbol g=get_thm(live)->x,m=side==0?v->source:v->target;
  return apply(fact(v->s,"map-spoke-inverse",m,x,g),bool_implications_conjoin(logic_weaken(g,n->valid[side]),live));
}

static Theorem occurrence_image_live(const OccurrenceFaces *v,Symbol x,Theorem live){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,op=require_map_preembedding_typed(s);
  Theorem rows=fol_rewrite(logic_weaken(g,v->typed),opened(op,v->pre,v->graph));
  return apply(fol_all_eliminate(rows,x),live);
}

typedef struct {Theorem values,mateLive;} OccurrenceSpokeImage;

static OccurrenceSpokeImage occurrence_spoke_image(const OccurrenceNodes *n,Symbol x,Symbol y,Theorem xLive,
                                                    Theorem yKernel,Theorem rotates){
  const OccurrenceFaces *v=n->faces;DefinitionState *s=v->s;
  Symbol g=get_thm(xLive)->x,b=context.Bvar0,m=v->source,h=v->graph,at=v->at;
  Symbol ex=term(at,n->edge[0],x),fx=term(at,v->old.face,ex),hy=term(at,h,y),he=term(at,h,ex);
  Theorem eLive=occurrence_field_live(&v->old,0,x,xLive);
  FolFold exposed;
  fol_unfold_begin(&exposed,n->spoke);
  Theorem openedS=exact(g,proof_symm(opened(n->spoke,m,x)));
  Theorem from=fol_align_conclusion(chain(openedS,rotates),eq_value(fx,y));
  fol_fold_end(&exposed);
  Theorem face=occurrence_face_step(&v->old,ex,eLive);
  Theorem move=fol_object_congruence(from,term(v->old.orbit,ctx_lift(v->old.space),b));
  Theorem eKernel=occurrence_kernel_transport(n,y,ex,yKernel,eLive,logic_eq_symmetry(chain(face,move)));
  Theorem region=occurrence_region_member(v,ex,eKernel);
  Theorem all=fol_rewrite(logic_weaken(g,v->faces),opened(require_map_preembedding_faces(s),v->pre,h));
  Theorem commutes=apply(fol_all_eliminate(all,ex),region);
  Theorem target=fol_object_congruence(from,term(at,ctx_lift(h),b));
  Theorem values=chain(logic_eq_symmetry(target),commutes);
  values=fol_align_conclusion(values,eq_value(hy,term(at,v->next.face,he)));
  return (OccurrenceSpokeImage){.values=values,.mateLive=eLive};
}

static Theorem occurrence_spoke_commutes(const OccurrenceNodes *n,Symbol x,Symbol y,Theorem live,Theorem known,
                                          Theorem rotates,Theorem central){
  const OccurrenceFaces *v=n->faces;Symbol g=get_thm(live)->x,b=context.Bvar0;
  OccurrenceSpokeImage proof=occurrence_spoke_image(n,x,y,live,known,rotates);
  Theorem aligned=fol_rewrite(central,occurrence_central_member(n,x));
  Theorem edge=logic_and_right(aligned);
  Theorem face=fol_object_congruence(edge,term(v->at,ctx_lift(v->next.face),b));
  Theorem spoken=exact(g,proof_symm(opened(n->spoke,v->target,term(v->at,v->graph,x))));
  return chain(chain(proof.values,face),spoken);
}

static Theorem occurrence_target_face_cancel(const OccurrenceNodes *n,Symbol a,Symbol b,Theorem aLive,Theorem bLive,Theorem equal){
  const OccurrenceFaces *v=n->faces;DefinitionState *s=v->s;
  Symbol g=get_thm(equal)->x,f=v->next.face,domain=require_function_domain(s),inj=require_injective_function(s);
  Theorem fields=fol_rewrite(logic_weaken(g,v->next.permutation),opened(require_permutation_on(s),v->next.darts,f));
  Theorem dom=logic_eq_symmetry(logic_and_left(logic_and_right(fields)));
  Theorem left=move_set(a,aLive,dom),right=move_set(b,bLive,dom);
  Theorem argument=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(bool_implications_conjoin(left,right),equal));
  FolFold raw[6];
  fol_unfold_begin(&raw[0],v->at);
  fol_unfold_begin(&raw[1],domain);
  fol_unfold_begin(&raw[2],inj);
  fol_unfold_begin(&raw[3],require_function(s));
  fol_unfold_begin(&raw[4],require_inverse(s));
  fol_unfold_begin(&raw[5],require_relation(s));
  Theorem result=apply(truth(g,fun_injective_values(f,a,b)),argument);
  for(unsigned i=6;i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static OccurrenceNodes occurrence_nodes(const OccurrenceFaces *v,Theorem minimal){
  DefinitionState *s=v->s;Symbol g=v->g,ring=p1(p0(X));
  Theorem emb=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),v->occurs);
  Theorem good=apply(fact(s,"embedding-patch-valid",v->source,ring,g),emb);
  Theorem target=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),v->occurs);
  Theorem shape=apply(fact(s,"embedding-patch-geometry",v->source,ring,g),emb);
  Theorem geo=fol_rewrite(shape,opened(require_map_patch_geometry(s),v->source,ring));
  for(unsigned i=0;i<5;++i)geo=logic_and_right(geo);
  Symbol edge=require_map_edge(s),node=require_map_node(s);
  return (OccurrenceNodes){.faces=v,.edge={unary(edge,v->source),unary(edge,v->target)},
    .node=unary(node,v->source),
    .spoke=require_map_spoke(s),.ring=ring,.valid={good,target},.quasicubic=geo,.minimal=minimal};
}

static Theorem occurrence_central_triangle(const OccurrenceFaces *v,Theorem minimal,Theorem yKernel,Theorem zKernel,
                                            Theorem yCentral,Theorem zCentral){
  DefinitionState *s=v->s;OccurrenceNodes n=occurrence_nodes(v,minimal);
  Symbol g=v->g,b=context.Bvar0,x=v->anchor,y=term(v->at,n.node,x),z=term(v->at,n.node,y);
  Symbol hx=term(v->at,v->graph,x),hz=term(v->at,v->graph,z);
  Symbol ex=term(v->at,n.edge[0],x),hex=term(v->at,v->graph,ex),ehx=term(v->at,n.edge[1],hx);
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,v->anchorIn);
  Theorem yLive=occurrence_subset_member(v->kernel,v->old.darts,y,v->kernelSubset,yKernel);
  Theorem zLive=occurrence_subset_member(v->kernel,v->old.darts,z,v->kernelSubset,zKernel);
  Theorem xFields=occurrence_spoke_at(&n,0,x,xLive);
  Theorem yFields=occurrence_spoke_at(&n,0,y,yLive);
  Theorem zFields=occurrence_spoke_at(&n,0,z,zLive);
  Theorem backY=logic_and_right(logic_and_right(logic_and_right(xFields)));
  Theorem backZ=logic_and_right(logic_and_right(logic_and_right(yFields)));
  Theorem cubic=occurrence_node_cubic(&n,x,v->anchorIn);
  Symbol S=term(n.spoke,ctx_lift(v->source),b);
  Theorem backX=chain(fol_object_congruence(logic_eq_symmetry(cubic),S),logic_and_right(logic_and_right(logic_and_right(zFields))));
  Theorem fromY=occurrence_spoke_commutes(&n,y,x,yLive,v->anchorIn,backY,yCentral);
  Theorem fromZ=occurrence_spoke_commutes(&n,z,y,zLive,yKernel,backZ,zCentral);
  Symbol T=term(n.spoke,ctx_lift(v->target),b);
  Theorem targetLive=occurrence_image_live(v,z,zLive);
  Theorem spec=bool_implications_conjoin(n.valid[1],bool_implications_conjoin(n.minimal,targetLive));
  Theorem targetNode=logic_and_right(apply(fact(s,"map-minimal-spoke-node",v->target,hz,g),spec));
  Theorem read=chain(chain(fromY,fol_object_congruence(fromZ,T)),targetNode);
  Theorem inverse=logic_and_right(logic_and_right(logic_and_right(occurrence_spoke_at(&n,1,hz,targetLive))));
  Theorem actual=chain(fol_object_congruence(read,T),inverse);
  Symbol targetSpoke=term(n.spoke,v->target,hx);
  actual=fol_align_conclusion(actual,eq_value(targetSpoke,hz));
  OccurrenceSpokeImage source=occurrence_spoke_image(&n,x,z,xLive,zKernel,backX);
  Theorem edge=chain(chain(logic_eq_symmetry(source.values),logic_eq_symmetry(actual)),exact(g,opened(n.spoke,v->target,hx)));
  Theorem leftLive=occurrence_image_live(v,ex,source.mateLive),hLive=occurrence_image_live(v,x,xLive);
  Theorem rightLive=occurrence_field_live(&v->next,0,hx,hLive);
  Theorem equal=occurrence_target_face_cancel(&n,hex,ehx,leftLive,rightLive,edge);
  return fol_rewrite_reverse(bool_implications_conjoin(xLive,equal),occurrence_central_member(&n,x));
}
