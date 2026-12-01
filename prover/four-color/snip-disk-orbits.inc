static Theorem cut_intersection_subset(Symbol a,Symbol b,Symbol guard,bool right){
  Symbol selected=set_intersect2(a,b),target=right?b:a,x=set_subset_witness(selected,target);
  Theorem both=fol_rewrite(logic_and_right(logic_assume(term(boolean.And,guard,set_in(x,selected)))),
    set_intersection_membership(x,a,b));
  return set_subset_intro(selected,target,logic_curry(right?logic_and_right(both):logic_and_left(both)));
}

static Theorem cut_face_step(const DiskRegion *v,Symbol x,Theorem guard,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x;
  Theorem a=logic_weaken(g,guard),rest=logic_and_right(a);
  Theorem input=bool_implications_conjoin(logic_and_left(a),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_right(rest),in)));
  return logic_and_left(apply(fact(s,"map-snip-disk-face-transport",v->data,x,g),input));
}

static Theorem side_face_orbit_cover(const DiskRegion *v,Symbol x,Theorem guard,Theorem in){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,disk=term(require_map_snip_disk(s),v->m,v->r);
  Symbol D=unary(require_map_darts(s),disk),F=unary(require_map_face(s),disk),orbitOp=require_map_face_orbit(s);
  Symbol q=term(orbitOp,v->m,x),area=set_intersect2(D,q),space=pair(D,F);
  Theorem side=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),guard);
  Theorem carrier=logic_and_left(logic_and_right(side));
  Theorem closed=fol_rewrite(fact(s,"map-closed-carrier",disk,Y,g),opened(require_map_closed(s),disk,D));
  Theorem faceClosed=logic_and_right(logic_and_right(closed));
  SnipFaceSpace ambient=snip_face_space(v,g);
  Theorem live=disk_bounded_member(x,v->region,v->darts,disk_region_subset(v,g),in);
  Theorem self=apply(fact(s,"orbit-self",ambient.space,x,g),live);
  Theorem own=move_set(x,self,exact(g,proof_symm(snip_face_view(&ambient,x))));
  Theorem seedDef=set_intersection_membership(x,D,q);
  Theorem seedData=bool_implications_conjoin(move_set(x,in,logic_eq_symmetry(carrier)),own);
  Theorem seed=fol_rewrite_reverse(fol_align_conclusion(seedData,get_thm(seedDef)->f),seedDef);

  Symbol closeOp=require_closed_under(s);
  Theorem closeDef=opened(closeOp,area,F);
  Symbol all=get_thm(closeDef)->f,z=fol_witness(all,false),fz=term(v->at,F,z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem current=fol_rewrite(fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(z,area)),
    set_intersection_membership(z,D,q));
  Theorem diskIn=logic_and_left(current);
  Theorem first=snip_closed_value(v,D,F,z,faceClosed,diskIn);
  Theorem next=cut_face_step(v,z,guard,move_set(z,diskIn,logic_weaken(h,carrier)));
  Theorem zIn=move_set(z,logic_and_right(current),exact(h,snip_face_view(&ambient,x)));
  Theorem same=snip_face_same(&ambient,x,z,zIn);
  same=chain(chain(exact(h,snip_face_view(&ambient,x)),same),exact(h,proof_symm(snip_face_view(&ambient,z))));
  Theorem second=move_set(fz,next,logic_eq_symmetry(same));
  Theorem output=fol_rewrite_reverse(bool_implications_conjoin(first,second),set_intersection_membership(fz,D,q));
  Theorem stable=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(output,row.y))),closeDef);

  Theorem below=cut_intersection_subset(D,q,g,false);
  Theorem least=apply(fact(s,"orbit-least",space,pair(x,area),g),
    bool_implications_conjoin(below,bool_implications_conjoin(seed,stable)));
  Symbol raw=term(require_finite_orbit(s),space,x),form=term(orbitOp,disk,x);
  Theorem eq=opened(orbitOp,disk,x);
  eq=proof_trans(eq,fol_equal(get_thm(eq)->f,raw));
  Theorem converted=rewrite(least,fol_object_congruence(exact(g,proof_symm(eq)),set_subset(b,ctx_lift(area))));
  return cut_subset_chain(form,area,q,converted,cut_intersection_subset(D,q,g,true));
}

typedef struct {
  const DiskRegion *v;
  Symbol map,face,darts,w,n;
  Theorem guard,typed,carrier,rows,rimBound,successor;
} SnipDiskRim;

static Theorem disk_rim_orbit_index(const SnipDiskRim *c,Symbol i,Symbol j,Theorem inI,Theorem inJ,Theorem same){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(same)->x,x=term(v->at,c->w,i),y=term(v->at,c->w,j),orbitOp=require_map_face_orbit(s);
  Symbol faceX=term(orbitOp,c->map,x),ambientX=term(orbitOp,v->m,x);
  Theorem xRim=list_index_range(s,c->w,i,logic_weaken(g,c->typed),inI);
  Theorem yRim=list_index_range(s,c->w,j,logic_weaken(g,c->typed),inJ);
  Theorem xIn=disk_bounded_member(x,v->rim,v->region,c->rimBound,xRim);
  Theorem yIn=disk_bounded_member(y,v->rim,v->region,c->rimBound,yRim);
  Theorem yDart=move_set(y,yIn,logic_eq_symmetry(logic_weaken(g,c->carrier)));
  Symbol space=pair(c->darts,c->face),raw=term(require_finite_orbit(s),space,y);
  Theorem self=apply(fact(s,"orbit-self",space,y,g),yDart);
  Theorem def=opened(orbitOp,c->map,y);
  def=proof_trans(def,fol_equal(get_thm(def)->f,raw));
  Theorem member=move_set(y,self,chain(exact(g,proof_symm(def)),logic_eq_symmetry(same)));
  Theorem premise=logic_weaken(g,c->guard),rest=logic_and_right(premise);
  Theorem input=bool_implications_conjoin(logic_and_left(premise),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_right(rest),xIn)));
  Theorem cover=apply(fact(s,"map-snip-disk-face-orbit",v->data,x,g),input);
  Theorem yAmbient=disk_bounded_member(y,faceX,ambientX,cover,fol_align_conclusion(member,set_in(y,faceX)));
  SnipFaceSpace ambient=snip_face_space(v,g);
  Theorem points=move_set(y,yAmbient,exact(g,snip_face_view(&ambient,x)));
  Theorem agree=snip_face_same(&ambient,x,y,points);
  agree=chain(chain(exact(g,snip_face_view(&ambient,x)),agree),exact(g,proof_symm(snip_face_view(&ambient,y))));
  Theorem indices=apply(fact(s,"map-rlink-ring-face-indices",v->data,pair(i,j),g),
    bool_implications_conjoin(logic_and_right(rest),bool_implications_conjoin(inI,inJ)));
  return rewrite(agree,indices);
}

static Theorem disk_rim_face_injective(const SnipDiskRim *c,Symbol graph){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->guard)->x,orbitOp=require_map_face_orbit(s);
  Symbol all=fun_value_injectivity(graph),p=fol_witness(all,false),i=p0(p),j=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x);
  ThmBody def=view(graph,require_function_graph(s));
  Theorem dom=truth(k,fun_graph_domain(s,def.x,def.y));
  dom=fol_align_conclusion(dom,eq_value(fun_domain(graph),c->n));
  Theorem bound=logic_extract(k,row.x);
  Theorem iIn=move_set(i,logic_and_left(bound),dom),jIn=move_set(j,logic_and_right(bound),dom);
  Theorem iValue=graph_body_value(s,graph,i,iIn),jValue=graph_body_value(s,graph,j,jIn);
  Symbol x=term(v->at,c->w,i),y=term(v->at,c->w,j),left=term(v->at,graph,i),right=term(v->at,graph,j);
  FolFold raw;fol_unfold_begin(&raw,v->at);
  Theorem equality=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(left,right));
  fol_fold_end(&raw);
  Theorem same=chain(chain(logic_eq_symmetry(iValue),equality),jValue);
  same=fol_align_conclusion(same,eq_value(term(orbitOp,c->map,x),term(orbitOp,c->map,y)));
  Theorem indices=disk_rim_orbit_index(c,i,j,iIn,jIn,same);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(indices,test.y))));
  Theorem input=bool_implications_conjoin(truth(g,fun_graph_function(s,def.x,def.y)),rows);
  Theorem law=fun_injective_from_values(graph);
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem disk_rim_edge_rows(const SnipDiskRim *c,Symbol all){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->guard)->x,i=fol_witness(all,false),x=term(v->at,c->w,i);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(i,c->n));
  Theorem rim=list_index_range(s,c->w,i,logic_weaken(h,c->typed),in);
  Theorem live=disk_bounded_member(x,v->rim,v->region,c->rimBound,rim);
  Theorem fields=apply(fol_all_eliminate(logic_weaken(h,c->rows),x),live);
  Theorem edge=apply(logic_and_left(logic_and_right(fields)),rim);
  Theorem successor=apply(fol_all_eliminate(logic_weaken(h,c->successor),i),in);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(chain(edge,successor),row.y)));
}

static Theorem disk_rim_edge_cycle(const DiskRegion *v,Theorem guard){
  DefinitionState *s=v->s;
  Symbol g=get_thm(guard)->x,b=context.Bvar0,disk=term(require_map_snip_disk(s),v->m,v->r);
  Symbol D=unary(require_map_darts(s),disk),F=unary(require_map_face(s),disk);
  Symbol simple=require_map_simple_edge_cycle(s),w=unary(v->normal,v->r),n=unary(v->len,w);
  Theorem shape=opened(simple,disk,v->r);
  ThmBody pieces=view(get_thm(shape)->f,boolean.And),data=view(pieces.y,boolean.And);
  Symbol graph=view(data.x,require_injective_function(s)).x;
  Theorem isSimple=logic_and_right(logic_and_right(guard));
  Theorem bounds=fol_rewrite(isSimple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem closed=apply(fact(s,"map-disk-node-closed",v->data,Y,g),
    bool_implications_conjoin(logic_and_left(guard),logic_and_left(bounds)));
  Theorem cut=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),guard),cutData=logic_and_right(cut);
  Theorem successor=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),isSimple);
  SnipDiskRim c={.v=v,.map=disk,.face=F,.darts=D,.w=w,.n=n,.guard=guard,
    .typed=list(s,"to-list-valid",v->r,Y,g),.carrier=logic_and_left(cutData),.rows=logic_and_right(cutData),
    .rimBound=logic_and_left(closed),.successor=logic_and_right(logic_and_right(successor))};
  Theorem cover=rewrite(c.rimBound,fol_object_congruence(logic_eq_symmetry(c.carrier),set_subset(ctx_lift(v->rim),b)));
  Theorem injection=disk_rim_face_injective(&c,graph);
  FolFold raw[4];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));fol_unfold_begin(&raw[3],require_inverse(s));
  injection=fol_align_conclusion(injection,data.x);
  for(unsigned k=4;k-->0;)fol_fold_end(&raw[k]);
  Theorem cycle=disk_rim_edge_rows(&c,data.y);
  Theorem result=bool_implications_conjoin(cover,bool_implications_conjoin(injection,cycle));
  return fol_rewrite_reverse(fol_align_conclusion(result,get_thm(shape)->f),shape);
}

static Theorem snip_disk_orbits(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool boundary=!strcmp(name,"map-snip-disk-edge-cycle");
  const char *const laws[]={"map-snip-disk-valid","map-snip-disk-face-transport","map-closed-carrier","map-permutations",
    "permutation-closed-carrier","orbit-self","orbit-equal","orbit-least"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  if(boundary){
    const char *const extra[]={"map-snip-disk-face-orbit","map-rlink-ring-face-indices","map-disk-node-closed","map-rlink-ring-successor"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
    const char *const lists[]={"to-list-valid","to-list-idempotent","list-length-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)fun_injective_from_values(X);
  }
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_darts(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_map_edge(s),0,1},{require_graph_apply(s),0,2},{require_map_face_orbit(s),0,2},
    {require_finite_orbit(s),0,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_intersection(s),0,2},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_list_length(s),0,1},{require_map_simple_edge_cycle(s),0,2},
    {require_natural_successor(s),0,1},{require_ring_cyclic_successor(s),0,1},{require_function_graph(s),2,2},
    {require_injective_function(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x),result;
  if(boundary)result=disk_rim_edge_cycle(&v,given);
  else{
    Theorem rest=logic_and_right(given),last=logic_and_right(rest);
    Theorem guard=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),logic_and_left(last)));
    result=side_face_orbit_cover(&v,Y,guard,logic_and_right(last));
  }
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
