typedef struct {
  OccurrenceFaces faces;
  Symbol cc,x,hx,body,end[2],range[2],incident[2],faceSet[2],edge[2],node[2];
  Symbol at,rangeOp,bandOp,select,adjacency;
  Theorem root,rootDisk,rootLive,inside,endImage,endIdentity[2],sourceValid,sourcePlain,ambientValid,typedSelected;
  Theorem sourceTriad,ambientDefinition;
} OccurrenceTriad;

static Symbol triad_embed(const OccurrenceTriad *v,Symbol x){return term(v->at,v->faces.patch.G,x);}

static Theorem occurrence_triad_selection(const OccurrenceTriad *v,Symbol set,Symbol x){
  ThmBody viewSet=view(set,v->select);
  Theorem law=set_select_membership(x,viewSet.x,viewSet.y);
  Theorem test=proof_congruence(boolean.And,proof_refl(set_in(x,viewSet.x)),fol_evaluate(x,viewSet.y));
  return proof_trans(law,test);
}

static Theorem occurrence_triad_band(const OccurrenceTriad *v,unsigned side,Symbol x){
  const OccurrencePatch *p=&v->faces.patch;
  Symbol m=side?p->a:p->m;
  Theorem definition=opened(v->bandOp,m,v->end[side]);
  ThmBody d=view(get_thm(definition)->f,sets.Iunion);
  return proof_trans(proof_congruence(sets.In,proof_refl(x),definition),set_iunion_membership(x,d.x,d.y));
}

static Theorem occurrence_triad_on_end(const OccurrenceTriad *v,unsigned side,Symbol x,Theorem in,bool raw){
  Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem equal=logic_weaken(g,v->endIdentity[side]);
  Theorem ranges=fol_object_congruence(raw?equal:logic_eq_symmetry(equal),unary(v->rangeOp,b));
  return move_set(x,in,ranges);
}

static Theorem occurrence_triad_source_endpoint(const OccurrenceTriad *v,Symbol x,Theorem end){
  return subset_point(v->range[0],v->faces.patch.B,x,v->inside,end);
}

static Theorem occurrence_triad_image_endpoint(const OccurrenceTriad *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,z=triad_embed(v,x);
  Theorem membership=set_image_membership(z,v->range[0],v->body);
  Theorem point=exact(g,proof_symm(fol_value(x,v->body)));
  Theorem exists=fol_exists_intro(get_thm(membership)->f,x,bool_implications_conjoin(member,point));
  Theorem in=fol_rewrite_reverse(exists,membership);
  Theorem displayed=logic_eq_symmetry(logic_weaken(g,v->endImage));
  return move_set(z,in,displayed);
}

static Theorem occurrence_triad_edge(const OccurrenceTriad *v,Symbol x,Theorem here,Theorem mate){
  const OccurrencePatch *p=&v->faces.patch;
  Symbol b=context.Bvar0,ex=term(v->at,v->edge[0],x);
  Theorem law=occurrence_extension(p,"embedding-occurs-extension-edge",x,bool_implications_conjoin(here,mate));
  Theorem hx=extension_read(p,x,here);
  Theorem backed=fol_object_congruence(logic_eq_symmetry(hx),term(v->at,ctx_lift(v->edge[1]),b));
  return chain(chain(extension_read(p,ex,mate),law),backed);
}

static Theorem occurrence_triad_node(const OccurrenceTriad *v,Symbol x,Theorem here,Theorem next){
  const OccurrencePatch *p=&v->faces.patch;
  Symbol b=context.Bvar0,nx=term(v->at,v->node[0],x);
  Theorem law=occurrence_extension(p,"embedding-occurs-extension-node",x,here);
  Theorem value=fol_object_congruence(logic_eq_symmetry(extension_read(p,x,here)),term(v->at,ctx_lift(v->node[1]),b));
  return chain(chain(extension_read(p,nx,next),law),value);
}

static Theorem occurrence_triad_in_kernel(const OccurrenceTriad *v,Symbol z,Theorem face){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(face)->x;
  Theorem always=apply(fact(s,"map-ring-kernel-face-contained",p0(X),v->x,g),logic_weaken(g,v->root));
  return subset_point(v->faceSet[0],v->faces.kernel,z,always,face);
}

static Theorem occurrence_triad_same_face(const OccurrenceTriad *v,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem same){
  return occurrence_extension(&v->faces.patch,"embedding-occurs-contract-face-forward",pair(x,y),
    bool_implications_conjoin(xIn,bool_implications_conjoin(yIn,same)));
}

static Theorem occurrence_triad_maps_incidence(const OccurrenceTriad *v,Symbol z,Theorem in){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,ez=term(v->at,v->edge[0],z),hz=triad_embed(v,z),ehz=term(v->at,v->edge[1],hz);
  Theorem old=fol_rewrite(in,occurrence_triad_selection(v,v->incident[0],z));
  Theorem rootFace=logic_and_left(old);
  Theorem zK=occurrence_triad_in_kernel(v,z,rootFace);
  Theorem zB=occurrence_kernel_to_disk(&v->faces,z,zK);
  Theorem xB=logic_weaken(g,v->rootDisk);
  Theorem belongs=occurrence_triad_same_face(v,v->x,z,xB,zB,rootFace);
  Theorem ezB=apply(fact(s,"embedding-patch-kernel-mate-off",p0(X),z,g),
    bool_implications_conjoin(logic_weaken(g,v->faces.allowed),zK));
  Theorem oldBand=occurrence_triad_band(v,0,ez);
  Theorem witness=fol_rewrite(logic_and_right(old),oldBand);
  Symbol endpoint=fol_witness(get_thm(witness)->y,true),hEnd=triad_embed(v,endpoint),hez=triad_embed(v,ez);
  Theorem point=fol_exists_eliminate(witness);
  Theorem end=occurrence_triad_on_end(v,0,endpoint,logic_and_left(point),true);
  Theorem endB=occurrence_triad_source_endpoint(v,endpoint,end);
  Theorem kept=occurrence_triad_image_endpoint(v,endpoint,end);
  Theorem normalized=occurrence_triad_on_end(v,1,hEnd,kept,false);
  Theorem adjacent=occurrence_triad_same_face(v,endpoint,ez,endB,ezB,logic_and_right(point));
  Symbol targetFace=term(v->faces.face,p->a,hEnd);
  Theorem value=occurrence_triad_edge(v,z,zB,ezB);
  Theorem mate=move_point(targetFace,fol_align_conclusion(adjacent,set_in(hez,targetFace)),value);
  Theorem band=occurrence_triad_band(v,1,ehz);
  Theorem target=fol_exists_intro(get_thm(band)->f,hEnd,bool_implications_conjoin(normalized,mate));
  Theorem inBand=fol_rewrite_reverse(target,band);
  Theorem selection=occurrence_triad_selection(v,v->incident[1],hz);
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(belongs,inBand),get_thm(selection)->f),selection);
}

static Theorem occurrence_triad_image_bound(const OccurrenceTriad *v,Symbol image,Symbol g){
  Symbol u=set_subset_witness(image,v->incident[1]),h=both(g,set_in(u,image));
  Theorem law=set_image_membership(u,v->incident[0],v->body);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),law);
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem chosen=fol_exists_eliminate(exists);
  Theorem moved=occurrence_triad_maps_incidence(v,x,logic_and_left(chosen));
  Theorem equal=chain(logic_and_right(chosen),exact(h,fol_value(x,v->body)));
  Theorem result=move_point(v->incident[1],moved,logic_eq_symmetry(equal));
  return set_subset_intro(image,v->incident[1],logic_curry(result));
}

static Theorem occurrence_triad_finite(const OccurrenceTriad *v,unsigned side,Symbol g){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol m=side?p->a:p->m,x=side?v->hx:v->x,carrier=side?p->Da:p->D,b=context.Bvar0;
  Symbol face=require_map_face(s),orbit=require_finite_orbit(s),clazz=v->faceSet[side],type=require_finite(s);
  Symbol space=pair(carrier,unary(face,m)),raw=term(orbit,space,x);
  Theorem map=logic_and_left(fact(s,"map-permutations",m,Y,g));
  Theorem subset=fact(s,"orbit-subset",space,x,g);
  Theorem finiteFace=apply(truth(g,cardinal_truth(s,"finite-subset",raw,carrier)),bool_implications_conjoin(map,subset));
  Theorem named=rewrite(finiteFace,fol_object_congruence(exact(g,proof_symm(opened(v->faces.face,m,x))),unary(type,b)));
  ThmBody selection=view(v->incident[side],v->select);
  Theorem selected=truth(g,set_select_subset(selection.x,selection.y));
  return apply(truth(g,cardinal_truth(s,"finite-subset",v->incident[side],clazz)),bool_implications_conjoin(named,selected));
}

static Theorem occurrence_triad_incidence_count(const OccurrenceTriad *v,Theorem count){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(count)->x,b=context.Bvar0,domain=require_function_domain(s),two=view(get_thm(count)->y,sets.In).x;
  Symbol incident=v->incident[0],image=set_image(incident,v->body),k=v->faces.kernel,D=unary(domain,p->G);
  Theorem footprint=apply(fact(s,"embedding-occurs-patch-footprint",X,Y,g),logic_weaken(g,p->base));
  Theorem graph=logic_and_left(logic_and_right(footprint)),inj=logic_and_left(graph);
  Theorem domDisk=logic_and_left(logic_and_right(graph));
  FolFold graphRaw;fol_unfold_begin(&graphRaw,require_map_occurrence_disk_injection(s));
  Symbol dartOp=require_map_darts(s);
  domDisk=fol_align_conclusion(domDisk,eq_value(D,unary(dartOp,p->d)));
  inj=fol_align_conclusion(inj,unary(require_injective_function(s),p->G));
  Theorem actual=apply(fact(s,"embedding-patch-disk-data",p0(X),Y,g),logic_weaken(g,v->faces.allowed));
  Theorem domainEq=chain(domDisk,logic_and_left(logic_and_right(logic_and_right(logic_and_right(actual)))));
  Symbol z=set_subset_witness(incident,D),h=both(g,set_in(z,incident));
  Theorem fields=fol_rewrite(logic_and_right(logic_assume(h)),occurrence_triad_selection(v,incident,z));
  Theorem kernel=occurrence_triad_in_kernel(v,z,logic_and_left(fields));
  Theorem on=occurrence_kernel_to_disk(&v->faces,z,fol_align_conclusion(kernel,set_in(z,k)));
  Theorem carried=move_set(z,on,logic_eq_symmetry(logic_weaken(h,domainEq)));
  carried=fol_align_conclusion(carried,set_in(z,D));
  Theorem area=set_subset_intro(incident,D,logic_curry(carried));
  fol_fold_end(&graphRaw);
  Symbol at=v->at,injOp=require_injective_function(s);
  FolFold raw[3];fol_unfold_begin(&raw[0],domain);fol_unfold_begin(&raw[1],at);fol_unfold_begin(&raw[2],injOp);
  Theorem law=truth(g,cardinal_injective_image(s,p->G,incident));
  Theorem sizes=apply(law,bool_implications_conjoin(inj,area));
  Symbol card=require_cardinality(s);
  sizes=fol_align_conclusion(sizes,eq_value(unary(card,image),unary(card,incident)));
  for(unsigned i=3;i-->0;)fol_fold_end(&raw[i]);
  Theorem subset=occurrence_triad_image_bound(v,image,g);
  Theorem fs=occurrence_triad_finite(v,0,g),fa=occurrence_triad_finite(v,1,g);
  Theorem small=apply(truth(g,cardinal_truth(s,"finite-subset-cardinality",image,v->incident[1])),bool_implications_conjoin(fa,subset));
  Theorem source=apply(truth(g,cardinal_truth(s,"finite-cardinality",incident,Y)),fs);
  Theorem ambient=apply(truth(g,cardinal_truth(s,"finite-cardinality",v->incident[1],Y)),fa);
  Theorem casts=logic_eq_congruence(boolean.Pair,chain(sizes,logic_eq_symmetry(source)),logic_eq_symmetry(ambient));
  Theorem lower=rewrite(small,fol_object_congruence(casts,set_subset(p0(b),p1(b))));
  Symbol n=require_nat_cardinality(s);
  return subset_point(unary(n,incident),unary(n,v->incident[1]),two,lower,count);
}

static Theorem occurrence_triad_source_live(const OccurrenceTriad *v,Symbol x,Theorem onDisk){
  const OccurrencePatch *p=&v->faces.patch;
  Symbol g=get_thm(onDisk)->x;
  Theorem definition=opened(require_map_embedding_disk_carrier(p->s),p->m,p->r);
  ThmBody choice=view(get_thm(definition)->f,v->select);
  Theorem membership=occurrence_triad_selection(v,term(v->select,choice.x,choice.y),x);
  Theorem native=proof_congruence(sets.In,proof_refl(x),definition);
  return logic_and_left(fol_rewrite(logic_weaken(g,onDisk),proof_trans(native,membership)));
}

static Theorem occurrence_triad_source_next(const OccurrenceTriad *v,unsigned field,Symbol x,Theorem live){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol m=p->m,g=get_thm(live)->x,op=require_closed_under(s),face=unary(require_map_face(s),m);
  Theorem data=fol_rewrite(fact(s,"map-closed-carrier",m,Y,g),opened(require_map_closed(s),m,p->D));
  Theorem each=field==0?logic_and_left(data):field==1?logic_and_left(logic_and_right(data)):logic_and_right(logic_and_right(data));
  Symbol graph=field==0?v->edge[0]:field==1?v->node[0]:face;
  Theorem rows=fol_rewrite(each,opened(op,p->D,graph));
  return rows_at(rows,x,live);
}

static Theorem occurrence_triad_source_edge_twice(const OccurrenceTriad *v,Symbol x,Theorem live){
  const OccurrencePatch *p=&v->faces.patch;
  Symbol g=get_thm(live)->x;
  Theorem rows=fol_rewrite(logic_weaken(g,v->sourcePlain),opened(require_map_plain(p->s),p->m,p->m));
  return logic_and_left(rows_at(rows,x,live));
}

static Theorem occurrence_triad_source_node_data(const OccurrenceTriad *v,Symbol x,Theorem onDisk){
  const OccurrencePatch *p=&v->faces.patch;
  Symbol g=get_thm(onDisk)->x;
  return apply(fact(p->s,"embedding-patch-off-perimeter-node",p0(X),x,g),
    bool_implications_conjoin(logic_weaken(g,v->faces.allowed),onDisk));
}

static Theorem occurrence_triad_source_face_self(const OccurrenceTriad *v,Symbol x,Theorem live){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,space=pair(p->D,unary(require_map_face(s),p->m));
  Theorem self=apply(fact(s,"orbit-self",space,x,g),live);
  return move_set(x,self,exact(g,proof_symm(opened(v->faces.face,p->m,x))));
}

static Theorem occurrence_triad_source_face_step(const OccurrenceTriad *v,Symbol x,Theorem live){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,m=p->m;
  Theorem valid=logic_weaken(g,v->sourceValid);
  Theorem rule=four_color_normalization_identity(require_to_finite_map(s),m);
  Theorem fixed=bool_implication_transitive(fol_align_conclusion(valid,get_thm(rule)->x),rule);
  Theorem carrier=four_color_raw_map_field(s,require_map_darts(s),m,p0(m),fixed);
  Theorem raw=move_set(x,live,carrier);
  return apply(fact(s,"map-face-orbit-step",m,x,g),bool_implications_conjoin(valid,raw));
}

static Theorem occurrence_triad_source_face_equal(const OccurrenceTriad *v,Symbol anchor,Symbol x,Theorem in){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,m=p->m,space=pair(p->D,unary(require_map_face(s),m));
  Theorem def=opened(v->faces.face,m,anchor),other=opened(v->faces.face,m,x);
  Theorem typed=fact(s,"map-permutations",m,Y,g),perm=logic_and_right(logic_and_right(logic_and_right(typed)));
  Theorem on=move_set(x,in,exact(g,def));
  Theorem equality=apply(fact(s,"orbit-equal",space,pair(anchor,x),g),
    bool_implications_conjoin(logic_and_left(typed),bool_implications_conjoin(perm,on)));
  return chain(chain(exact(g,def),equality),exact(g,proof_symm(other)));
}

static Theorem occurrence_triad_source_adjacent(const OccurrenceTriad *v,Symbol y,Symbol witness,Theorem rootFace,Theorem mateFace){
  const OccurrencePatch *p=&v->faces.patch;
  Theorem shape=opened(v->adjacency,p->m,pair(v->x,y));
  return fol_rewrite_reverse(fol_exists_intro(get_thm(shape)->f,witness,bool_implications_conjoin(rootFace,mateFace)),shape);
}

static Theorem occurrence_triad_adjacent_first(const OccurrenceTriad *v,Symbol y,Theorem nodeIn,Theorem onDisk){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(nodeIn)->x,m=p->m,at=v->at,b=context.Bvar0,n=term(at,v->node[0],y),e=term(at,v->edge[0],n);
  Theorem live=occurrence_triad_source_live(v,y,onDisk);
  Theorem nLive=occurrence_triad_source_next(v,1,y,live),eLive=occurrence_triad_source_next(v,0,n,nLive);
  Theorem products=apply(fact(s,"map-rotation-products",m,y,g),bool_implications_conjoin(logic_weaken(g,v->sourceValid),live));
  Theorem computed=logic_and_left(logic_and_right(products));
  Theorem change=fol_object_congruence(computed,term(v->faces.face,ctx_lift(m),b));
  Theorem faceEq=chain(logic_eq_symmetry(occurrence_triad_source_face_step(v,e,eLive)),change);
  Theorem mate=move_set(e,occurrence_triad_source_face_self(v,e,eLive),faceEq);
  return occurrence_triad_source_adjacent(v,y,n,nodeIn,mate);
}

static Theorem occurrence_triad_adjacent_second(const OccurrenceTriad *v,Symbol y,Theorem nodeIn,Theorem yB,Theorem eB){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(nodeIn)->x,m=p->m,at=v->at,b=context.Bvar0,spoke=require_map_spoke(s),faceOp=v->faces.face;
  Symbol E=v->edge[0],N=v->node[0],F=unary(require_map_face(s),m),e=term(at,E,y),ne=term(at,N,e),nne=term(at,N,ne);
  Symbol fy=term(at,F,y),ef=term(at,E,fy),ff=term(at,F,ef);
  Theorem yLive=occurrence_triad_source_live(v,y,yB),eLive=occurrence_triad_source_live(v,e,eB);
  Theorem neLive=occurrence_triad_source_next(v,1,e,eLive),nneLive=occurrence_triad_source_next(v,1,ne,neLive);
  Theorem cube=logic_and_right(occurrence_triad_source_node_data(v,e,eB));
  Theorem valid=logic_weaken(g,v->sourceValid);
  Theorem inverse=apply(fact(s,"map-spoke-inverse",m,nne,g),bool_implications_conjoin(valid,nneLive));
  Theorem last=logic_and_right(logic_and_right(logic_and_right(inverse)));
  Theorem moved=fol_object_congruence(cube,term(spoke,ctx_lift(m),b));
  Theorem square=chain(logic_eq_symmetry(moved),last);
  Theorem back=occurrence_triad_source_edge_twice(v,y,yLive);
  Theorem step=chain(exact(g,opened(spoke,m,e)),fol_object_congruence(back,term(at,ctx_lift(F),b)));
  Theorem value=chain(logic_eq_symmetry(step),square);
  Theorem under=term(at,ctx_lift(F),term(at,ctx_lift(E),b));
  Theorem calc=fol_object_congruence(value,under);
  Theorem products=apply(fact(s,"map-rotation-products",m,ne,g),bool_implications_conjoin(valid,neLive));
  Theorem faceStep=chain(calc,logic_and_left(logic_and_right(products)));
  Theorem shown=fol_align_conclusion(faceStep,eq_value(ff,ne));
  Theorem fyLive=occurrence_triad_source_next(v,2,y,yLive),uLive=occurrence_triad_source_next(v,0,fy,fyLive);
  Symbol face=term(faceOp,ctx_lift(m),b);
  Theorem classes=chain(logic_eq_symmetry(occurrence_triad_source_face_step(v,ef,uLive)),fol_object_congruence(shown,face));
  Theorem rootFace=occurrence_triad_source_face_equal(v,v->x,ne,nodeIn);
  Theorem self=move_set(ef,occurrence_triad_source_face_self(v,ef,uLive),chain(classes,logic_eq_symmetry(rootFace)));
  Theorem side=move_set(fy,occurrence_triad_source_face_self(v,fy,fyLive),occurrence_triad_source_face_step(v,y,yLive));
  Theorem mate=move_point(term(faceOp,m,y),side,logic_eq_symmetry(occurrence_triad_source_edge_twice(v,fy,fyLive)));
  return occurrence_triad_source_adjacent(v,y,ef,self,mate);
}

static Theorem occurrence_triad_reflect_next(const OccurrenceTriad *v,Symbol z,Theorem onSpoke,Theorem inDisk){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(onSpoke)->x,hz=triad_embed(v,z),nz=term(v->at,v->node[0],z);
  Theorem live=contract_image_live(p,z,inDisk);
  Theorem roots=bool_implications_conjoin(logic_weaken(g,v->rootLive),live);
  Theorem guards=bool_implications_conjoin(logic_weaken(g,v->ambientValid),roots);
  Theorem spoke=apply(fact(s,"map-spoke-ring-range",pair(p->a,v->hx),hz,g),guards);
  Theorem image=rewrite(onSpoke,spoke);
  Theorem next=logic_and_left(occurrence_triad_source_node_data(v,z,inDisk));
  Theorem commute=occurrence_triad_node(v,z,inDisk,next);
  Theorem transported=move_point(v->faceSet[1],image,logic_eq_symmetry(commute));
  Theorem reflected=occurrence_extension(p,"embedding-occurs-contract-kernel-face",pair(v->x,nz),
    bool_implications_conjoin(logic_weaken(g,v->root),next));
  return rewrite(transported,reflected);
}

static Theorem occurrence_triad_reflect_adjacent(const OccurrenceTriad *v,Symbol y,Theorem in,Theorem all){
  const OccurrencePatch *p=&v->faces.patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,e=term(v->at,v->edge[0],y),z=triad_embed(v,y),w=triad_embed(v,e);
  Theorem end=occurrence_triad_on_end(v,0,y,in,true);
  Theorem yB=occurrence_triad_source_endpoint(v,y,end);
  Theorem live=occurrence_triad_source_live(v,y,yB);
  Theorem base=bool_implications_conjoin(logic_weaken(g,v->sourcePlain),bool_implications_conjoin(logic_weaken(g,v->typedSelected),live));
  Theorem invariant=logic_and_right(apply(fact(s,"contract-endpoints-edge",pair(p->m,v->cc),y,g),base));
  Theorem mate=rewrite(end,logic_eq_symmetry(invariant));
  Theorem eB=occurrence_triad_source_endpoint(v,e,mate);
  Theorem across=occurrence_triad_edge(v,y,yB,eB);
  Theorem target=occurrence_triad_image_endpoint(v,y,end),targetMate=occurrence_triad_image_endpoint(v,e,mate);
  Theorem adjacent=rows_at(all,z,occurrence_triad_on_end(v,1,z,target,false));
  Theorem neighbor=rows_at(all,w,occurrence_triad_on_end(v,1,w,targetMate,false));
  Symbol adjacency=term(v->adjacency,ctx_lift(p->a),pair(ctx_lift(v->hx),b));
  Theorem opposite=rewrite(neighbor,fol_object_congruence(across,adjacency));
  Theorem root=logic_weaken(g,v->rootLive);
  Theorem imageLive=contract_image_live(p,y,yB);
  Theorem fields=bool_implications_conjoin(logic_weaken(g,v->ambientValid),
    bool_implications_conjoin(logic_weaken(g,logic_and_right(p->base)),bool_implications_conjoin(root,imageLive)));
  Theorem curves=bool_implications_conjoin(fields,bool_implications_conjoin(adjacent,opposite));
  Theorem choices=apply(fact(s,"map-spoke-adjacent-edge-rim",pair(p->a,v->hx),z,g),curves);
  ThmBody or=view(get_thm(choices)->y,boolean.Or);
  Symbol h=both(g,or.x),k=both(g,or.y),rim=view(or.y,sets.In).y;
  Theorem a=occurrence_triad_reflect_next(v,y,logic_and_right(logic_assume(h)),logic_weaken(h,yB));
  Theorem first=occurrence_triad_adjacent_first(v,y,a,logic_weaken(h,yB));
  Theorem moved=move_point(rim,logic_and_right(logic_assume(k)),logic_eq_symmetry(logic_weaken(k,across)));
  Theorem c=occurrence_triad_reflect_next(v,e,moved,logic_weaken(k,eB));
  Theorem second=occurrence_triad_adjacent_second(v,y,c,logic_weaken(k,yB),logic_weaken(k,eB));
  return logic_or_cases(choices,first,fol_align_conclusion(second,get_thm(first)->y));
}

static Theorem occurrence_triad_negative(const OccurrenceTriad *v,Symbol test){
  const OccurrencePatch *p=&v->faces.patch;
  Symbol g=p->g,all=view(test,boolean.Not).x,h=both(g,all);
  Theorem hypothesis=logic_and_right(logic_assume(h));
  Theorem no=logic_and_right(logic_weaken(h,v->sourceTriad));
  Symbol source=view(get_thm(no)->y,boolean.Not).x,y=fol_witness(source,false);
  ThmBody row=row_at(source,y);
  Symbol next=both(h,row.x);
  Theorem in=logic_and_right(logic_assume(next));
  Theorem adjacent=occurrence_triad_reflect_adjacent(v,y,in,logic_weaken(next,hypothesis));
  Theorem result=row_intro(source,row.y,adjacent);
  Theorem impossible=logic_contradiction(result,fol_align_conclusion(no,neg(get_thm(result)->y)),boolean.False);
  return fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,all,boolean.False),test,1,&all));
}

static OccurrenceTriad occurrence_triad_data(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,cc=p0(Y),x=p1(Y),b=context.Bvar0;
  Theorem base=logic_and_left(input),others=logic_and_right(input),sourceContract=logic_and_left(others),details=logic_and_right(others);
  OccurrenceFaces v=occurrence_contract_faces(s,base);
  const OccurrencePatch *p=&v.patch;
  Symbol m=p->m,r=p->r,a=p->a,at=p->at,face=v.face,hx=term(at,p->G,x);
  Symbol op=require_map_contract_darts(s),range=require_function_image(s),norm=require_to_list(s);
  Symbol body=term(at,ctx_lift(p->G),b),ambient=term(require_map_occurrence_contract(s),X,cc);
  Symbol source=term(op,m,cc),target=term(op,a,ambient),D=require_map_contract_triad(s);
  Symbol E=require_map_edge(s),N=require_map_node(s);
  Theorem original=fol_rewrite(logic_and_right(details),opened(D,pair(m,source),x));
  Theorem ambientDef=opened(D,pair(a,target),hx);
  Symbol rows[]={get_thm(original)->y,get_thm(ambientDef)->f},ends[]={source,target},maps[]={m,a},c[]={cc,ambient},incident[2];
  Theorem normalization[2];
  for(unsigned i=0;i<2;++i){
    Symbol count=view(view(rows[i],boolean.And).x,sets.In).y;
    incident[i]=view(count,require_nat_cardinality(s)).x;
    Theorem typed=fact(s,"contract-endpoints-list",maps[i],c[i],g);
    normalization[i]=apply(list(s,"to-list-identity",ends[i],Y,g),typed);
  }
  Theorem root=logic_and_left(details),rootDisk=occurrence_kernel_to_disk(&v,x,root);
  Theorem basics=apply(fact(s,"embedding-occurs-contract-basic",X,cc,g),bool_implications_conjoin(base,sourceContract));
  Theorem mapping=logic_and_right(logic_and_left(basics));
  Theorem stored=logic_and_left(logic_and_right(basics));
  Theorem image=chain(fol_object_congruence(mapping,unary(range,b)),list(s,"list-map-image",source,body,g));
  Symbol from=set_image(unary(range,unary(norm,source)),body),to=set_image(unary(range,source),body);
  Theorem normalized=fol_object_congruence(normalization[0],unary(range,b));
  Theorem cleaned=fol_object_congruence(normalized,term(sets.Image,b,ctx_comp(body,ctx_keep(context.Tail))));
  Theorem endImage=chain(image,fol_align_conclusion(cleaned,eq_value(from,to)));
  Theorem rawSource=fol_rewrite(sourceContract,opened(require_map_valid_contract(s),p0(X),cc));
  Theorem typedSelected=logic_and_right(logic_and_left(rawSource));
  Theorem geometry=apply(fact(s,"embedding-patch-geometry",m,r,g),v.allowed);
  Theorem fields=fol_rewrite(geometry,opened(require_map_patch_geometry(s),m,r));
  Theorem sourcePlain=logic_and_left(logic_and_right(logic_and_right(fields)));
  return (OccurrenceTriad){.faces=v,.cc=cc,.x=x,.hx=hx,.body=body,.end={source,target},
    .range={unary(range,source),unary(range,target)},.incident={incident[0],incident[1]},
    .faceSet={term(face,m,x),term(face,a,hx)},.edge={unary(E,m),unary(E,a)},.node={unary(N,m),unary(N,a)},
    .at=at,.rangeOp=range,.bandOp=require_map_face_band(s),.select=require_select(s),.adjacency=require_map_face_adjacent(s),
    .root=root,.rootDisk=rootDisk,.rootLive=contract_image_live(p,x,rootDisk),.inside=stored,.endImage=endImage,
    .endIdentity={normalization[0],normalization[1]},.sourceValid=apply(fact(s,"embedding-patch-valid",m,r,g),v.allowed),
    .sourcePlain=sourcePlain,.ambientValid=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),logic_and_left(base)),
    .typedSelected=typedSelected,.sourceTriad=original,.ambientDefinition=ambientDef};
}

static Theorem occurrence_contract_triad(DefinitionState *s,Theorem input){
  OccurrenceTriad v=occurrence_triad_data(s,input);
  Theorem count=occurrence_triad_incidence_count(&v,logic_and_left(v.sourceTriad));
  Symbol goal=get_thm(v.ambientDefinition)->f;
  Theorem absent=occurrence_triad_negative(&v,view(goal,boolean.And).y);
  Theorem sides=fol_align_conclusion(bool_implications_conjoin(count,absent),goal);
  Theorem triad=fol_rewrite_reverse(sides,v.ambientDefinition);
  return bool_implications_conjoin(v.rootLive,triad);
}

static Theorem occurrence_empty_kernel(DefinitionState *s,Symbol map,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x,band=require_map_face_band(s),z=boolean.False,darts=unary(require_map_darts(s),map);
  Symbol rim=term(band,map,z),test=set_in(x,rim),h=both(g,test),select=require_select(s);
  OccurrencePatch p={.s=s,.g=g,.image=require_function_image(s),.normal=require_to_list(s)};
  Theorem empty=occurrence_empty_range(&p);
  Theorem def=opened(band,map,z);
  ThmBody data=view(get_thm(def)->f,sets.Iunion);
  Theorem member=proof_trans(proof_congruence(sets.In,proof_refl(x),def),set_iunion_membership(x,data.x,data.y));
  Theorem candidates=fol_rewrite(logic_and_right(logic_assume(h)),member);
  Symbol u=fol_witness(get_thm(candidates)->y,true);
  Theorem origin=logic_and_left(fol_exists_eliminate(candidates));
  Theorem wrong=occurrence_empty_absurd(u,origin,empty,boolean.False);
  Theorem absent=fol_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem kernel=opened(require_map_ring_kernel(s),map,z);
  ThmBody shape=view(get_thm(kernel)->f,select);
  Theorem law=set_select_membership(x,shape.x,shape.y);
  Theorem show=proof_congruence(boolean.And,proof_refl(set_in(x,darts)),fol_evaluate(x,shape.y));
  law=proof_trans(proof_trans(proof_congruence(sets.In,proof_refl(x),kernel),law),show);
  Theorem pair=bool_implications_conjoin(live,absent);
  return fol_rewrite_reverse(fol_align_conclusion(pair,get_thm(law)->f),law);
}

static Theorem occurrence_ambient_valid_contract(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,a=p0(p1(X)),cc=Y,z=boolean.False,dest=term(require_map_occurrence_contract(s),X,cc);
  Symbol at=require_graph_apply(s),H=unary(require_map_occurrence_disk_injection(s),X),contract=require_map_valid_contract(s);
  Symbol four=require_four_colors(s),len=require_list_length(s);
  Theorem source=logic_and_right(input);
  Theorem basic=apply(fact(s,"embedding-occurs-contract-basic",X,cc,g),input);
  Theorem shape=logic_and_right(logic_and_right(basic)),typing=logic_and_left(shape),fields=logic_and_right(shape);
  Theorem off=logic_and_left(fields),sparse=logic_and_left(logic_and_right(fields)),size=logic_and_right(logic_and_right(fields));
  Theorem length=logic_and_left(logic_and_left(basic));
  Symbol test=eq_value(unary(len,dest),four),h=both(g,test);
  Theorem needed=chain(logic_eq_symmetry(logic_weaken(h,length)),logic_and_right(logic_assume(h)));
  Theorem sourceShape=fol_rewrite(logic_weaken(h,source),opened(contract,p0(X),cc));
  Theorem required=logic_and_right(logic_and_right(logic_and_right(logic_and_right(sourceShape))));
  Theorem exists=apply(required,needed);
  Symbol triad=require_map_contract_triad_exists(s);
  Theorem selected=fol_rewrite(exists,opened(triad,p0(X),cc));
  Symbol x=fol_witness(get_thm(selected)->y,true);
  Theorem data=fol_exists_eliminate(selected);
  Theorem guard=bool_implications_conjoin(logic_weaken(h,logic_and_left(input)),bool_implications_conjoin(logic_weaken(h,source),data));
  Theorem image=apply(fact(s,"embedding-occurs-contract-triad",X,pair(cc,x),h),guard);
  Symbol hx=term(at,H,x);
  Theorem intoKernel=occurrence_empty_kernel(s,a,hx,logic_and_left(image));
  Theorem ambient=opened(triad,pair(a,z),dest);
  Theorem found=fol_exists_intro(get_thm(ambient)->f,hx,bool_implications_conjoin(intoKernel,logic_and_right(image)));
  Theorem witness=logic_curry(fol_rewrite_reverse(found,ambient));
  Theorem output=bool_implications_conjoin(typing,bool_implications_conjoin(off,bool_implications_conjoin(sparse,bool_implications_conjoin(size,witness))));
  Theorem def=opened(contract,pair(a,z),dest);
  Theorem result=fol_rewrite_reverse(fol_align_conclusion(output,get_thm(def)->f),def);
  return fol_align_conclusion(result,goal);
}

static Theorem build_occurrence_contract_triad(DefinitionState *s,Symbol target,bool complete){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"embedding-occurs-contract-basic",X,Y);
  if(complete){
    (void)four_color_finitary_fact(s,"embedding-occurs-contract-triad",X,Y);
    (void)list_truth(s,"list-empty",X,Y);(void)fun_empty_properties();
  }else{
    const char *const laws[]={"embedding-occurs-patch","embedding-patch-kernel-off-perimeter","embedding-patch-kernel-mate-off",
      "embedding-patch-disk-data","embedding-occurs-patch-footprint","embedding-patch-valid","embedding-patch-geometry","embedding-occurs-ambient-valid",
      "embedding-occurs-extension-values","embedding-occurs-extension-edge","embedding-occurs-extension-node",
      "embedding-occurs-contract-face-forward","embedding-occurs-contract-kernel-face","embedding-patch-off-perimeter-node",
      "map-ring-kernel-face-contained","map-permutations","orbit-self","orbit-subset","orbit-equal","map-face-orbit-step",
      "map-closed-carrier","map-rotation-products","map-spoke-inverse","map-spoke-ring-range","map-spoke-adjacent-edge-rim",
      "contract-endpoints-list","contract-endpoints-edge"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const cards[]={"finite-subset","finite-subset-cardinality","finite-cardinality"};
    for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
    (void)list_truth(s,"list-map-image",X,Y);(void)fun_graph_value(s,X,Y,X);(void)cardinal_injective_image(s,X,Y);
  }
  (void)list_truth(s,"to-list-identity",X,Y);
  FolOperator ops[]={{require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},{require_map_embeddable(s),0,2},
    {require_map_embedding_disk_map(s),0,2},{require_map_embedding_disk_carrier(s),0,2},{require_map_occurrence_patch(s),0,1},
    {require_map_occurrence_disk_injection(s),0,1},{require_map_embedding_extension(s),0,2},
    {require_map_occurrence_contract(s),0,2},{require_map_contract_darts(s),0,2},{require_map_valid_contract(s),0,2},
    {require_map_contract_off_ring(s),0,2},{require_map_contract_sparse(s),0,2},{require_contract_size(s),0,1},
    {require_map_contract_triad(s),0,2},{require_map_contract_triad_exists(s),0,2},{require_map_ring_kernel(s),0,2},
    {require_map_face_orbit(s),0,2},{require_map_face_band(s),0,2},{require_map_face_adjacent(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_finite_orbit(s),0,2},{require_permutation_on(s),0,2},{require_map_patch_geometry(s),0,2},
    {require_map_plain(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_spoke_ring(s),0,2},{require_map_spoke(s),0,2},
    {require_finite(s),0,1},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_function_image(s),0,1},{require_function_domain(s),0,1},
    {require_injective_function(s),0,1},{require_to_list(s),0,1},{require_list_map(s),2,2},{require_list_length(s),0,1},
    {require_is_list(s),0,1},{require_select(s),2,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolFold mapData,imageData;
  fol_fold_function_data_begin(&mapData,require_list_map(s));
  fol_fold_function_data_begin(&imageData,sets.Image);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  Theorem proof=complete?occurrence_ambient_valid_contract(s,input,law.y):occurrence_contract_triad(s,input);
  Theorem result=fol_align_conclusion(proof,law.y);
  fol_fold_end(&imageData);fol_fold_end(&mapData);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
