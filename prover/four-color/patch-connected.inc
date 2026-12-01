typedef struct {
  const PatchFaces *faces;
  Symbol component;
  Theorem bounds,closed[3];
} PatchComponent;

static Theorem patch_component_preimage_field(const PatchComponent *a,const PatchSide *side,bool remainder,Symbol body,Symbol graph,bool face){
  const PatchFaces *c=a->faces;const Patch *p=c->p;DefinitionState *s=p->s;
  unsigned which=face?FACE_FIELD:remainder?EDGE_FIELD:NODE_FIELD;
  unsigned role=remainder?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE;
  Symbol g=p->g,b=context.Bvar0,ambient=unary(which==NODE_FIELD?require_map_node(s):which==EDGE_FIELD?require_map_edge(s):require_map_face(s),p->ambientMap);
  Symbol C=a->component,S=set_select(side->carrier,body);
  Theorem def=opened(c->closedOp,S,graph);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),hx=term(p->at,side->graph,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),y=term(p->at,graph,x),hy=term(p->at,side->graph,y);
  Theorem facts=fol_rewrite(logic_and_right(logic_assume(h)),patch_fibre_membership(side->carrier,body,x));
  Theorem live=logic_and_left(facts),contains=logic_and_right(facts),yIn,inside;
  if(face){
    yIn=patch_face_step(c,side->carrier,c->graph[role],x,c->closed[role],live);
    const char *law=remainder?"patch-remainder-face-step-orbit":"patch-disk-face-step-orbit";
    Theorem reaches=four_color_patch_fact(p,law,x,live);
    Theorem value=patch_face_display(c,PATCH_AMBIENT_ROLE,hx,hy,reaches,true);
    Theorem to=patch_face_least(c,PATCH_AMBIENT_ROLE,hx,C,a->bounds,a->closed[FACE_FIELD],contains);
    inside=subset_at(patch_face_class(c,PATCH_AMBIENT_ROLE,hx),C,hy,to,value);
  }else{
    MapStructure m=four_color_patch_map(p,side->map,role);
    yIn=four_color_patch_permutation_value(p,remainder?&m.edge:&m.node,x,live);
    Theorem law=logic_weaken(h,remainder?p->edgePreserved[PATCH_REMAINDER_SIDE]:p->nodePreserved[PATCH_DISK_SIDE]);
    Theorem preserve=apply(fol_all_eliminate(law,x),live);
    Theorem in=patch_face_step(c,C,ambient,hx,a->closed[which],contains);
    inside=rewrite(in,fol_object_congruence(logic_eq_symmetry(preserve),set_in(b,ctx_lift(C))));
  }
  Theorem put=patch_fibre_member(side->carrier,body,y,yIn,inside);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(put,row.y))),def);
}

static Theorem patch_component_side_cover(const PatchComponent *a,Symbol root,Theorem rootIn,Theorem rootEq,Theorem connected,bool remainder){
  const PatchFaces *c=a->faces;const Patch *p=c->p;DefinitionState *s=p->s;
  const PatchSide *side=remainder?&c->rem:&c->disk;
  unsigned role=remainder?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE;
  Symbol g=p->g,b=context.Bvar0,M=side->map,D=side->carrier,h=side->graph;
  Symbol field=unary(remainder?require_map_edge(s):require_map_node(s),M),F=c->graph[role];
  Symbol body=set_in(term(p->at,ctx_lift(h),b),ctx_lift(a->component)),R=set_select(D,body);
  Symbol comp=term(require_map_component(s),M,root);
  Theorem sideRoot=patch_fibre_member(D,body,root,rootIn,rootEq);
  Theorem below=truth(g,set_select_subset(D,body));
  Theorem ordinary=patch_component_preimage_field(a,side,remainder,body,field,false);
  Theorem face=patch_component_preimage_field(a,side,remainder,body,F,true);
  Theorem input=bool_implications_conjoin(p->mapValid[role],bool_implications_conjoin(below,bool_implications_conjoin(ordinary,face)));
  const char *law=remainder?"map-closed-edge-face":"map-closed-node-face";
  Theorem C=apply(patch_face_fact(c,law,M,R,g),input);
  Theorem guard=bool_implications_conjoin(below,bool_implications_conjoin(sideRoot,C));
  Theorem cover=apply(patch_face_fact(c,"component-least",M,pair(root,R),g),guard);
  Theorem all=apply(patch_face_fact(c,"map-connected-component",M,root,g),bool_implications_conjoin(connected,rootIn));
  Theorem move=fol_object_congruence(all,set_subset(b,ctx_lift(R)));
  cover=rewrite(fol_align_conclusion(cover,set_subset(comp,R)),move);

  Symbol z=set_subset_witness(side->image,a->component),k=both(g,set_in(z,side->image)),x;
  Theorem pre=four_color_patch_preimage(p,side,z,logic_and_right(logic_assume(k)),&x);
  Theorem take=subset_at(D,R,x,cover,logic_and_left(pre));
  Theorem facts=fol_rewrite(take,patch_fibre_membership(D,body,x));
  Theorem in=rewrite(logic_and_right(facts),fol_object_congruence(logic_and_right(pre),set_in(b,ctx_lift(a->component))));
  return set_subset_intro(side->image,a->component,logic_curry(in));
}

static Theorem patch_connected_components(const PatchFaces *c,Theorem disk,Theorem rem,Theorem nonempty){
  const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=p->g,b=context.Bvar0,D=p->ambientCarrier,bd=c->disk.word,normal=unary(p->list,bd),zero=boolean.False;
  Symbol z=term(p->at,normal,zero),x=term(p->at,c->disk.graph,z),y;
  Symbol C=term(require_map_component(s),p->ambientMap,x);
  Theorem typed=truth(g,list_truth(s,"to-list-valid",bd,Y));
  Theorem seam=list_index_range(s,normal,zero,typed,nonempty);
  Theorem zIn=subset_at(c->disk.range,c->disk.carrier,z,logic_and_left(c->disk.cycle),seam);
  Theorem xIn=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,z,zIn);
  Theorem xR=patch_seam_in_other(p,&c->disk,PATCH_DISK_SIDE,z,zIn,seam,true);
  Theorem other=four_color_patch_preimage(p,&c->rem,x,xR,&y);
  Theorem own=apply(patch_face_fact(c,"component-self",p->ambientMap,x,g),xIn);
  Theorem ofOther=rewrite(own,fol_object_congruence(logic_eq_symmetry(logic_and_right(other)),set_in(b,ctx_lift(C))));
  Theorem done=patch_face_fact(c,"component-subset",p->ambientMap,x,g);
  Theorem closes=patch_face_fact(c,"component-closed",p->ambientMap,x,g);
  Theorem fields=fol_rewrite(closes,opened(require_map_closed(s),p->ambientMap,C)),tail=logic_and_right(fields);
  PatchComponent a={.faces=c,.component=C,.bounds=done,
    .closed={logic_and_left(fields),logic_and_left(tail),logic_and_right(tail)}};
  Theorem dCover=patch_component_side_cover(&a,z,zIn,own,disk,false);
  Theorem rCover=patch_component_side_cover(&a,y,logic_and_left(other),ofOther,rem,true);
  Theorem both=apply(truth(g,set_union_subset(p->diskImage,p->remImage,C)),bool_implications_conjoin(dCover,rCover));
  Theorem coverage=logic_and_left(apply(patch_face_fact(c,"patch-cover-overlap",X,Y,g),p->valid));
  Theorem inside=rewrite(both,fol_object_congruence(coverage,set_subset(b,ctx_lift(C))));
  Theorem every=fol_rewrite(bool_implications_conjoin(done,inside),set_extensionality(C,D));
  return apply(patch_face_fact(c,"component-family-singleton",p->ambientMap,x,g),bool_implications_conjoin(xIn,every));
}

static Theorem patch_connected_theorem(DefinitionState *s,Symbol statement){
  const char *const facts[]={"map-permutations","permutation-closed-carrier","map-closed-node-face","map-closed-edge-face",
    "patch-disk-face-step-orbit","patch-remainder-face-step-orbit","patch-cover-overlap","patch-disk-seam","orbit-least",
    "component-subset","component-self","component-closed","component-least","component-family-singleton","map-connected-component"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  (void)list_truth(s,"to-list-valid",X,Y);(void)list_truth(s,"list-length-valid",X,Y);
  (void)fun_apply_range(X,Y);(void)fun_inverse_readback(X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_list_map(s),2,2},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},{require_permutation_on(s),0,2},
    {four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},{four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1},
    {require_closed_under(s),0,2},{require_finite_orbit(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_closed(s),0,2},{require_map_component(s),0,2},{require_map_components(s),0,1},{require_map_connected(s),0,1}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),rest=logic_and_right(given),sides=logic_and_right(rest);
  Patch p=four_color_patch_data(s,logic_and_left(given));PatchFaces c=patch_faces(&p);
  Theorem result=patch_connected_components(&c,logic_and_left(sides),logic_and_right(sides),logic_and_left(rest));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return result;
}
