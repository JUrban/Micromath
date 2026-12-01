typedef struct {
  DefinitionState *s;
  Symbol g,m,r,a,cc,k,patch,b,H,J,rm,rd,Da,Dm,Dr,R,Q,E,N,Er,Fr,EA;
  Symbol rim,sourceEnds,mappedEnds,oldEndWord,mappedEndWord,raw,roots,at,clamp,color,contract,range,norm,select,body;
  Symbol mapContract,outSource,outRem;
  Theorem base,validContract,ambientColor,ambientRows,eligible,validPatch,patchRows,allowed,geometry;
  Theorem sourcePlain,sourceCover,offRing,rootCover,sourceKeep,endpointMap,oldEdge,oldNode,oldFace,validAmbient;
  Theorem simpleRing,validSource;
} OccurrenceContractColor;

static Symbol occ_col_patch_field(const OccurrenceContractColor *v,unsigned field){
  return unary(four_color_patch_require(v->s,field),v->patch);
}

static Theorem occ_col_patch_equal(const OccurrenceContractColor *v,unsigned field,Symbol target,Symbol g){
  Symbol op=four_color_patch_require(v->s,field);
  Theorem pack=opened(require_map_occurrence_patch(v->s),X,X);
  Symbol value=get_thm(pack)->f;
  Theorem first=proof_diagonal_congruence(op,pack),last=opened(op,value,value);
  Theorem result=chain(exact(g,first),exact(g,last));
  return fol_align_conclusion(result,eq_value(occ_col_patch_field(v,field),target));
}

static OccurrenceContractColor occurrence_contract_color_data(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(p0(X)),r=p1(p0(X)),a=p0(p1(X)),cc=p0(Y),k=p1(Y),b=context.Bvar0;
  Symbol darts=require_map_darts(s),at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
  Symbol ends=require_map_contract_darts(s),contract=require_map_contract_coloring(s);
  Symbol patch=unary(require_map_occurrence_patch(s),X),D=unary(darts,m),Da=unary(darts,a);
  Symbol H=unary(require_map_occurrence_disk_injection(s),X),db=four_color_patch_require(s,PATCH_DISK_BOUNDARY);
  Symbol q=unary(db,patch),rm=unary(four_color_patch_require(s,PATCH_REMAINDER_MAP),patch),Dr=unary(darts,rm);
  Symbol J=unary(four_color_patch_require(s,PATCH_REMAINDER_INJECTION),patch),range=require_function_image(s),normal=require_to_list(s);
  Symbol E=unary(edge,m),N=unary(node,m),body=term(at,ctx_lift(H),b),R=unary(range,unary(normal,r));
  Symbol moved=term(require_map_occurrence_contract(s),X,cc);
  Symbol old=term(ends,m,cc),next=term(ends,a,moved),src=unary(range,old),dst=unary(range,next);
  Theorem occurrence=logic_and_left(input),facts=logic_and_right(input),minimal=logic_and_left(facts),other=logic_and_right(facts);
  Theorem source=logic_and_left(other),ambient=logic_and_right(other);
  Theorem base=bool_implications_conjoin(occurrence,minimal);
  Theorem patchValid=apply(fact(s,"embedding-occurs-actual-patch",X,Y,g),base);
  Symbol patchOp=four_color_patch_require(s,PATCH_VALID),emb=require_map_embeddable(s),geo=require_map_patch_geometry(s);
  Theorem fields=fol_rewrite(patchValid,opened(patchOp,patch,patch));
  Theorem allowed=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),occurrence);
  Theorem geoProof=logic_and_left(fol_rewrite(allowed,opened(emb,m,r)));
  Theorem geom=fol_rewrite(geoProof,opened(geo,m,r)),head=logic_and_right(logic_and_right(geom));
  Theorem simple=logic_and_left(logic_and_right(logic_and_right(head)));
  Theorem cover=logic_and_left(fol_rewrite(simple,opened(require_map_simple_ring(s),m,r)));
  Theorem valid=fol_rewrite(source,opened(require_map_valid_contract(s),p0(X),cc));
  Theorem first=logic_and_left(valid),rest=logic_and_right(valid),off=logic_and_left(rest);
  Theorem endpoints=apply(fact(s,"embedding-occurs-contract-basic",X,cc,g),bool_implications_conjoin(base,source));
  Theorem stay=logic_and_left(logic_and_right(endpoints)),mapped=logic_and_right(logic_and_left(endpoints));
  Theorem change=fol_object_congruence(mapped,unary(range,b));
  Theorem mapImage=list(s,"list-map-image",old,body,g);
  Theorem listed=fact(s,"contract-endpoints-list",m,cc,g);
  Theorem fixed=apply(list(s,"to-list-identity",old,Y,g),listed);
  Theorem swap=fol_object_congruence(fixed,set_image(unary(range,b),ctx_comp(body,ctx_keep(context.Tail))));
  Theorem target=chain(chain(change,mapImage),swap);
  Theorem closed=fol_rewrite(fact(s,"map-closed-carrier",m,Y,g),opened(require_map_closed(s),m,D));
  Symbol cl=require_closed_under(s);
  return (OccurrenceContractColor){.s=s,.g=g,.m=m,.r=r,.a=a,.cc=cc,.k=k,.patch=patch,.b=b,.H=H,.J=J,.rm=rm,.rd=unary(darts,unary(four_color_patch_require(s,PATCH_DISK_MAP),patch)),
    .Da=Da,.Dm=D,.Dr=Dr,.R=R,.Q=unary(range,unary(normal,q)),.E=E,.N=N,.Er=unary(edge,rm),.Fr=unary(face,rm),.EA=unary(edge,a),
    .rim=q,.sourceEnds=src,.mappedEnds=dst,.oldEndWord=old,.mappedEndWord=next,
    .raw=term(require_map_embedding_disk_carrier(s),m,r),.roots=unary(range,unary(normal,cc)),
    .at=at,.clamp=require_to_four_color(s),.color=require_map_coloring(s),.contract=contract,.range=range,.norm=normal,
    .select=require_select(s),.body=body,.mapContract=moved,.outRem=term(four_color_patch_require(s,PATCH_RESTRICT_REMAINDER),patch,k),
    .outSource=term(require_map_occurrence_contract_source_coloring(s),X,k),
    .base=base,.validContract=source,.ambientColor=ambient,.ambientRows=fol_rewrite(ambient,opened(contract,pair(a,moved),k)),
    .validPatch=patchValid,.patchRows=fields,.allowed=allowed,.geometry=geoProof,.sourcePlain=logic_and_left(head),.sourceCover=cover,
    .offRing=off,.rootCover=logic_and_right(first),.sourceKeep=stay,.endpointMap=target,
    .oldEdge=fol_rewrite(logic_and_left(closed),opened(cl,D,E)),
    .oldNode=fol_rewrite(logic_and_left(logic_and_right(closed)),opened(cl,D,N)),
    .oldFace=fol_rewrite(logic_and_right(logic_and_right(closed)),opened(cl,D,unary(face,m))),
    .validAmbient=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),occurrence),
    .simpleRing=simple,.validSource=apply(fact(s,"embedding-patch-valid",m,r,g),allowed)};
}

static Theorem occ_col_on_patch_seam(const OccurrenceContractColor *v,Symbol x,Theorem on){
  DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,darts=require_map_darts(s),disk=term(require_map_embedding_disk_map(s),v->m,v->r);
  Theorem data=apply(fact(s,"embedding-patch-disk-data",p0(X),Y,g),logic_weaken(g,v->allowed));
  Theorem dEq=logic_and_left(logic_and_right(logic_and_right(logic_and_right(data))));
  Theorem field=occ_col_patch_equal(v,PATCH_DISK_MAP,disk,g);
  Theorem raw=fol_object_congruence(field,unary(darts,v->b));
  Theorem type=move_set(x,on,logic_eq_symmetry(chain(raw,dEq)));
  Theorem facts=apply(fact(s,"patch-disk-seam",v->patch,x,g),bool_implications_conjoin(logic_weaken(g,v->validPatch),type));
  Theorem move=occ_col_patch_equal(v,PATCH_DISK_INJECTION,v->H,g);
  Symbol image=unary(v->range,v->J);
  Theorem eq=fol_object_congruence(move,set_in(term(v->at,v->b,ctx_lift(x)),ctx_lift(image)));
  return chain(logic_eq_symmetry(eq),facts);
}

static Theorem occ_col_seam_edge_choice(const OccurrenceContractColor *v,Symbol z,Theorem seam,Symbol *root){
  DefinitionState *s=v->s;
  Symbol g=get_thm(seam)->x,b=v->b,m=v->m,r=v->r,at=v->at,body=term(at,ctx_lift(v->E),b);
  Symbol q=term(require_map_embedding_disk_rim(s),m,r),map=require_list_map(s),mapped=term(map,r,body);
  Theorem actual=occ_col_patch_equal(v,PATCH_DISK_BOUNDARY,q,g);
  Theorem equation=chain(actual,exact(g,opened(require_map_embedding_disk_rim(s),m,r)));
  equation=fol_align_conclusion(equation,eq_value(v->rim,mapped));
  Theorem in=move_set(z,seam,fol_object_congruence(equation,unary(v->range,unary(v->norm,b))));
  Theorem typed=list(s,"list-map-valid",r,body,g);
  Theorem fixed=apply(list(s,"to-list-identity",mapped,Y,g),typed);
  Theorem evaluated=chain(fol_object_congruence(fixed,unary(v->range,b)),list(s,"list-map-image",r,body,g));
  Theorem image=move_set(z,in,evaluated);
  Theorem exists=fol_rewrite(image,set_image_membership(z,v->R,body));
  *root=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists),value=chain(logic_and_right(parts),exact(g,fol_value(*root,body)));
  return bool_implications_conjoin(logic_and_left(parts),fol_align_conclusion(value,eq_value(z,term(at,v->E,*root))));
}

static Theorem occ_col_no_seam_endpoint(const OccurrenceContractColor *v,Symbol z,Theorem seam,Theorem selected){
  DefinitionState *s=v->s;
  Symbol g=get_thm(seam)->x,y;
  Theorem choice=occ_col_seam_edge_choice(v,z,seam,&y);
  Theorem on=logic_and_left(choice),equality=logic_and_right(choice);
  Theorem yLive=subset_point(v->R,v->Dm,y,v->sourceCover,on);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->sourcePlain),bool_implications_conjoin(logic_weaken(g,v->rootCover),yLive));
  Theorem ends=logic_and_right(apply(fact(s,"contract-endpoints-edge",pair(v->m,v->cc),y,g),guard));
  Theorem here=move_point(v->sourceEnds,selected,equality);
  Theorem before=rewrite(here,ends);
  Theorem off=fol_rewrite(logic_weaken(g,v->offRing),opened(require_map_contract_off_ring(s),p0(X),v->cc));
  Theorem no=set_disjoint_member(v->R,v->sourceEnds,y,off,on);
  return logic_contradiction(before,fol_align_conclusion(no,neg(get_thm(before)->y)),boolean.False);
}

static Theorem occ_col_not(Theorem absurd,Symbol test){
  return fol_rewrite(logic_curry(absurd),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Symbol occ_col_value(const OccurrenceContractColor *v,Symbol coloring,Symbol dart){
  return unary(v->clamp,term(v->at,coloring,dart));
}

static Symbol occ_col_ambient_body(const OccurrenceContractColor *v){
  return occ_col_value(v,ctx_lift(v->k),v->b);
}

static Theorem occ_col_remainder_range(const OccurrenceContractColor *v,const Patch *p,const PatchSide *side,Symbol w,Theorem live){
  Symbol goal=set_in(term(v->at,v->J,w),unary(v->range,v->J));
  Symbol ops[]={v->range,require_function(v->s),require_relation(v->s),require_function_domain(v->s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem result=fol_align_conclusion(four_color_patch_image_member(p,side,w,live),goal);
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem occ_col_exterior_endpoint_absent(const OccurrenceContractColor *v,Symbol z,Theorem atRemainder){
  Symbol g=get_thm(atRemainder)->x,test=set_in(z,v->mappedEnds),h=both(g,test),x;
  Theorem side=logic_and_right(logic_assume(h)),map=logic_weaken(h,v->endpointMap);
  Theorem source=move_set(z,side,map);
  Theorem exists=fol_rewrite(source,set_image_membership(z,v->sourceEnds,v->body));
  x=fol_witness(get_thm(exists)->y,true);
  Theorem found=fol_exists_eliminate(exists),on=logic_and_left(found);
  Theorem same=chain(logic_and_right(found),exact(h,fol_value(x,v->body)));
  Theorem inB=subset_point(v->sourceEnds,v->raw,x,v->sourceKeep,on);
  Theorem inR=move_point(unary(v->range,v->J),logic_weaken(h,atRemainder),same);
  Theorem seam=rewrite(inR,occ_col_on_patch_seam(v,x,inB));
  return occ_col_not(occ_col_no_seam_endpoint(v,x,seam,on),test);
}

static Theorem occ_col_remainder_color_at(const OccurrenceContractColor *v,Symbol x,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x;
  return apply(fact(s,"patch-restrict-remainder-value",v->patch,pair(v->k,x),g),
    bool_implications_conjoin(logic_weaken(g,v->validPatch),live));
}

static Theorem occ_col_remainder_face(const OccurrenceContractColor *v,Symbol w,Theorem live,Theorem faceLive,Theorem ambientLive){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,f=term(v->at,v->Fr,w),x=term(v->at,v->J,w),y=term(v->at,v->J,f),orbit=require_map_face_orbit(s);
  Theorem sameFace=apply(fact(s,"patch-remainder-face-step-orbit",v->patch,w,g),
    bool_implications_conjoin(logic_weaken(g,v->validPatch),live));
  Theorem alignment=occ_col_patch_equal(v,PATCH_AMBIENT,v->a,g);
  Theorem change=fol_object_congruence(alignment,set_in(ctx_lift(y),term(orbit,v->b,ctx_lift(x))));
  sameFace=rewrite(sameFace,change);
  Theorem args=bool_implications_conjoin(logic_weaken(g,v->ambientColor),bool_implications_conjoin(ambientLive,sameFace));
  Theorem same=apply(fact(s,"map-contract-coloring-face-orbit",pair(pair(v->a,v->mapContract),v->k),pair(x,y),g),args);
  return chain(chain(occ_col_remainder_color_at(v,f,faceLive),same),logic_eq_symmetry(occ_col_remainder_color_at(v,w,live)));
}

static Theorem occ_col_remainder_edge(const OccurrenceContractColor *v,const Patch *p,Symbol w,Theorem live,
    Theorem edgeLive,Theorem ambientLive,Theorem remainderImage){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,e=term(v->at,v->Er,w),x=term(v->at,v->J,w),darts=require_map_edge(s);
  Symbol change=eq_value(occ_col_value(v,v->outRem,e),occ_col_value(v,v->outRem,w));
  Symbol h=both(g,change),a=term(v->at,v->J,e),b=term(v->at,v->EA,x);
  Theorem map=rows_at(p->edgePreserved[1],w,logic_weaken(h,live));
  Theorem alignment=occ_col_patch_equal(v,PATCH_AMBIENT,v->a,h);
  Theorem moved=fol_object_congruence(alignment,eq_value(ctx_lift(a),term(v->at,unary(darts,v->b),ctx_lift(x))));
  map=fol_align_conclusion(rewrite(map,moved),eq_value(a,b));
  Theorem mate=chain(occ_col_remainder_color_at(v,e,logic_weaken(h,edgeLive)),fol_object_congruence(map,occ_col_ambient_body(v)));
  Theorem root=occ_col_remainder_color_at(v,w,logic_weaken(h,live));
  Theorem same=chain(chain(logic_eq_symmetry(mate),logic_and_right(logic_assume(h))),root);
  Theorem row=logic_and_right(rows_at(v->ambientRows,x,logic_weaken(h,ambientLive)));
  Theorem selected=rewrite(same,row);
  Theorem absent=occ_col_exterior_endpoint_absent(v,x,logic_weaken(h,remainderImage));
  return occ_col_not(logic_contradiction(selected,fol_align_conclusion(absent,neg(get_thm(selected)->y)),boolean.False),change);
}

static Theorem occurrence_contract_remainder_coloring(DefinitionState *s,Theorem input){
  OccurrenceContractColor v=occurrence_contract_color_data(s,input);
  Symbol g=v.g,closed=require_map_closed(s),cl=require_closed_under(s),b=v.b;
  FolFold raw[4];fol_unfold_begin(&raw[0],require_function_domain(s));fol_unfold_begin(&raw[1],require_injective_function(s));
  fol_unfold_begin(&raw[2],v.range);fol_unfold_begin(&raw[3],require_function(s));
  Patch patch=four_color_patch_data_at(s,v.patch,v.validPatch);
  PatchSide side=four_color_patch_side(&patch,PATCH_REMAINDER_SIDE);
  for(unsigned i=4;i>0;--i)fol_fold_end(&raw[i-1]);
  Theorem def=opened(v.color,v.rm,v.outRem);
  Symbol all=get_thm(def)->f,w=fol_witness(all,false);
  ThmBody row=row_at(all,w);
  Symbol h=both(g,row.x);
  Theorem live=logic_and_right(logic_assume(h));
  Theorem closure=fol_rewrite(fact(s,"map-closed-carrier",v.rm,Y,h),opened(closed,v.rm,v.Dr));
  Theorem eRows=fol_rewrite(logic_and_left(closure),opened(cl,v.Dr,v.Er));
  Theorem fRows=fol_rewrite(logic_and_right(logic_and_right(closure)),opened(cl,v.Dr,v.Fr));
  Theorem fLive=rows_at(fRows,w,live),eLive=rows_at(eRows,w,live);
  Theorem range=occ_col_remainder_range(&v,&patch,&side,w,live);
  Theorem aEq=occ_col_patch_equal(&v,PATCH_AMBIENT,v.a,h);
  Symbol x=term(v.at,v.J,w);
  fol_unfold_begin(&raw[0],v.range);
  Theorem from=fol_align_conclusion(logic_and_right(logic_and_right(patch.remTyped)),set_subset(unary(v.range,v.J),patch.ambientCarrier));
  Theorem in=subset_point(unary(v.range,v.J),patch.ambientCarrier,x,from,range);
  fol_fold_end(&raw[0]);
  Theorem aLive=move_set(x,in,fol_object_congruence(aEq,unary(require_map_darts(s),b)));
  Theorem fc=occ_col_remainder_face(&v,w,live,fLive,aLive);
  Theorem ec=occ_col_remainder_edge(&v,&patch,w,live,eLive,aLive,range);
  return fol_rewrite_reverse(row_intro(all,row.y,bool_implications_conjoin(fc,ec)),def);
}

#include "embedding-contract-source-color.inc"

static Theorem build_occurrence_contract_coloring(DefinitionState *s,Symbol target,const char *name){
  ScratchMark mark=theory_scratch_mark();
  bool source=!strcmp(name,"embedding-occurs-contract-source-coloring");
  bool seam=!strcmp(name,"embedding-occurs-contract-patch-trace");
  const char *const deps[]={"embedding-occurs-actual-patch","embedding-occurs-ambient-valid","embedding-occurs-patch",
    "embedding-occurs-contract-basic","contract-endpoints-list","contract-endpoints-edge","map-closed-carrier","embedding-patch-disk-data",
    "patch-disk-seam","patch-restrict-remainder-value","patch-remainder-face-step-orbit","map-contract-coloring-face-orbit","embedding-patch-valid"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const lists[]={"to-list-identity","list-map-valid","list-map-image"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_apply_range(X,Y);
  if(source){
    const char *const sourceDeps[]={"embedding-occurs-contract-face-forward","embedding-occurs-patch-footprint",
      "embedding-occurs-extension-values","embedding-occurs-extension-edge","embedding-patch-perimeter-edge-off",
      "map-rotation-products","map-face-orbit-step","orbit-self","patch-seam-step","to-color-identity","color-member"};
    for(unsigned i=0;i<sizeof(sourceDeps)/sizeof(*sourceDeps);++i)(void)four_color_finitary_fact(s,sourceDeps[i],X,Y);
    const char *const sourceLists[]={"list-cyclic-index","list-map-length","list-map-value","list-length-normalized","list-length-valid","to-list-valid"};
    for(unsigned i=0;i<sizeof(sourceLists)/sizeof(*sourceLists);++i)(void)list_truth(s,sourceLists[i],X,Y);
    (void)fun_injective_image_membership(X,Y,X);
    (void)fun_graph_value(s,X,Y,X);
  }
  if(seam){
    (void)four_color_finitary_fact(s,"to-color-identity",X,Y);
    (void)four_color_finitary_fact(s,"color-member",X,Y);
    (void)four_color_finitary_fact(s,"patch-agreement-trace",X,Y);
    (void)fun_graph_value(s,X,Y,X);
  }
  FolOperator ops[]={{require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},
    {require_map_occurrence_patch(s),0,1},{require_map_occurrence_contract(s),0,2},{require_map_contract_coloring(s),0,2},
    {require_map_valid_contract(s),0,2},{require_map_contract_off_ring(s),0,2},{require_map_contract_darts(s),0,2},
    {require_map_occurrence_disk_injection(s),0,1},{require_map_embedding_disk_carrier(s),0,2},
    {require_map_embedding_disk_map(s),0,2},{require_map_embedding_disk_rim(s),0,2},{require_map_embeddable(s),0,2},
    {require_map_patch_geometry(s),0,2},{require_map_simple_ring(s),0,2},{require_map_plain(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_face_orbit(s),0,2},{require_map_coloring(s),0,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2},
    {require_graph_apply(s),0,2},{require_to_four_color(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_function_domain(s),0,1},{require_function(s),0,1},{require_injective_function(s),0,1},{require_list_map(s),2,2},
    {four_color_patch_require(s,PATCH_VALID),0,1},{four_color_patch_require(s,PATCH_DISK_MAP),0,1},
    {four_color_patch_require(s,PATCH_DISK_INJECTION),0,1},{four_color_patch_require(s,PATCH_DISK_BOUNDARY),0,1},
    {four_color_patch_require(s,PATCH_REMAINDER_MAP),0,1},{four_color_patch_require(s,PATCH_REMAINDER_INJECTION),0,1},
    {four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),0,1},{four_color_patch_require(s,PATCH_RESTRICT_REMAINDER),0,2},
    {four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},{require_map_node_perimeter(s),0,2},
    {require_map_simple_edge_cycle(s),0,2},{sets.Image,2,2}};
  FolOperator sourceOps[]={{require_map_occurrence_contract_source_coloring(s),0,2},
    {require_map_embedding_extension(s),0,2},{require_function_graph(s),2,2},{require_natural_successor(s),0,1},
    {require_finite_orbit(s),0,2},{require_select(s),2,2},{require_list_length(s),0,1},{require_is_finite_map(s),0,1},
    {four_color_patch_require(s,PATCH_COLOR_AGREEMENT),0,2},{four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)],sourceFolds[sizeof(sourceOps)/sizeof(*sourceOps)],imageData;
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  if(source||seam)fol_operators_begin(sourceFolds,sizeof(sourceOps)/sizeof(*sourceOps),sourceOps);
  fol_fold_function_data_begin(&imageData,sets.Image);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  Theorem proof;
  if(source)proof=occurrence_contract_source_coloring(s,input);
  else if(seam)proof=occurrence_contract_patch_trace(s,input);
  else proof=occurrence_contract_remainder_coloring(s,input);
  Theorem result=fol_align_conclusion(proof,law.y);
  fol_fold_end(&imageData);
  if(source||seam)fol_operators_end(sourceFolds,sizeof(sourceOps)/sizeof(*sourceOps));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
