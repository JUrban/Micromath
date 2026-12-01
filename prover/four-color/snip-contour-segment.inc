typedef struct {
  const DiskRegion *v;
  Symbol orbit,space;
  Theorem finite,permutation,closed;
} SnipFaceSpace;

static SnipFaceSpace snip_face_space(const DiskRegion *v,Symbol g){
  DefinitionState *s=v->s;
  Theorem map=fact(s,"map-permutations",v->m,Y,g);
  Theorem face=logic_and_right(logic_and_right(logic_and_right(map)));
  Theorem closed=apply(fact(s,"permutation-closed-carrier",v->darts,v->face,g),face);
  return (SnipFaceSpace){v,require_finite_orbit(s),pair(v->darts,v->face),logic_and_left(map),face,closed};
}

static Theorem snip_face_view(const SnipFaceSpace *a,Symbol x){
  const DiskRegion *v=a->v;
  Theorem def=opened(require_map_face_orbit(v->s),v->m,x);
  return proof_trans(def,fol_equal(get_thm(def)->f,term(a->orbit,a->space,x)));
}

static Theorem snip_face_same(const SnipFaceSpace *a,Symbol x,Symbol y,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem input=bool_implications_conjoin(logic_weaken(g,a->finite),bool_implications_conjoin(
    logic_weaken(g,a->permutation),member));
  return apply(fact(a->v->s,"orbit-equal",a->space,pair(x,y),g),input);
}

static Theorem snip_face_advance(const SnipFaceSpace *a,Symbol x,Theorem live){
  const DiskRegion *v=a->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,y=term(v->at,v->face,x),inside=term(a->orbit,a->space,x);
  Theorem self=apply(fact(s,"orbit-self",a->space,x,g),live);
  Theorem closed=apply(fact(s,"orbit-closed",a->space,x,g),logic_weaken(g,a->closed));
  Theorem rows=fol_rewrite(closed,opened(require_closed_under(s),inside,v->face));
  Theorem member=apply(fol_all_eliminate(rows,x),self);
  return snip_face_same(a,x,y,member);
}

static Theorem segment_ring_touch(const SnipFaceSpace *a,Symbol w,Symbol end,Symbol all,
                                  Theorem simple,Theorem endRim,Theorem cover){
  const DiskRegion *v=a->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,x=fol_witness(all,false),image=unary(v->image,unary(v->normal,w));
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),endOrbit=term(require_map_face_orbit(s),v->m,end);
  Theorem members=logic_and_right(logic_assume(h));
  Theorem in=disk_bounded_member(x,image,endOrbit,cover,logic_and_left(members));
  in=fol_rewrite(in,proof_congruence(sets.In,proof_refl(x),snip_face_view(a,end)));
  Theorem same=snip_face_same(a,end,x,in);
  same=chain(chain(exact(h,snip_face_view(a,end)),same),exact(h,proof_symm(snip_face_view(a,x))));
  Theorem input=bool_implications_conjoin(logic_weaken(h,simple),bool_implications_conjoin(
    logic_weaken(h,endRim),bool_implications_conjoin(logic_and_right(members),same)));
  Theorem equal=apply(fact(s,"map-rlink-ring-face-unique",v->data,pair(end,x),h),input);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(logic_eq_symmetry(equal),row.y)));
}

static Theorem disk_segment(const DiskRegion *v,Theorem given,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,w=unary(v->normal,v->r),i=Y,n=unary(v->len,w),zero=boolean.False;
  Symbol next=unary(require_natural_successor(s),i),j=ite(eq_value(next,n),zero,next);
  Symbol z=term(v->at,w,i),y=term(v->at,w,j),ez=term(v->at,v->edge,z),root=term(v->at,v->inverse,z);
  Symbol successor=term(v->at,v->face,ez),cl=require_map_rlink(s),path=require_finite_orbit_path(s);
  SnipFaceSpace a=snip_face_space(v,g);
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),simple=logic_and_left(rest),index=logic_and_right(rest);
  Theorem shape=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem cover=logic_and_left(shape),steps=logic_and_right(logic_and_right(shape));
  Theorem normal=list(s,"to-list-valid",v->r,Y,g);
  Theorem inRim=list_index_range(s,w,i,normal,index);
  Theorem jIn=apply(list(s,"list-cyclic-index",w,i,g),index);
  Theorem yRim=list_index_range(s,w,j,normal,jIn);
  Theorem zIn=disk_bounded_member(z,v->rim,v->darts,cover,inRim);
  Theorem ezIn=disk_field_bound(v,0,z,zIn);
  Theorem rootIn=disk_inverse_bound(v,z,valid,zIn);
  Theorem link=apply(fol_all_eliminate(steps,i),index);
  Theorem linkDef=opened(cl,v->m,pair(z,y));
  Theorem linked=fol_rewrite(fol_align_conclusion(link,get_thm(linkDef)->out),linkDef);
  Theorem yIn=logic_and_right(linked);
  yIn=fol_rewrite(yIn,proof_congruence(sets.In,proof_refl(y),snip_face_view(&a,ez)));
  Theorem sameY=snip_face_same(&a,ez,y,yIn);
  Theorem sameRoot=snip_face_advance(&a,ez,ezIn);
  Theorem inverse=apply(fact(s,"map-node-inverse-normalized",v->m,z,g),bool_implications_conjoin(valid,zIn));
  inverse=fol_align_conclusion(inverse,eq_value(root,successor));
  Theorem move=fol_object_congruence(logic_eq_symmetry(inverse),term(a.orbit,ctx_lift(a.space),context.Bvar0));
  sameRoot=chain(sameRoot,move);
  Theorem endIn=move_set(y,yIn,sameRoot);

  Theorem some=apply(fact(s,"orbit-simple-path-in-orbit",a.space,pair(root,y),g),
    bool_implications_conjoin(a.closed,bool_implications_conjoin(rootIn,endIn)));
  Symbol segment=fol_witness(get_thm(some)->y,true),data=pair(root,pair(y,segment));
  Theorem witness=logic_and_left(fol_exists_eliminate(some));
  Theorem targetOrbit=chain(chain(logic_eq_symmetry(sameRoot),sameY),exact(g,proof_symm(snip_face_view(&a,y))));
  Symbol body=term(path,pair(context.Bvar0,ctx_lift(v->face)),ctx_lift(data));
  Theorem actual=rewrite(witness,fol_object_congruence(targetOrbit,body));
  SimpleWord word=simple_read(path,actual);
  Theorem resultShape=fol_evaluate(segment,fol_body(goal,true));
  ThmBody test=view(get_thm(resultShape)->f,boolean.And);
  Theorem touch=segment_ring_touch(&a,segment,y,test.y,simple,yRim,word.cover);
  return fol_exists_intro(goal,segment,bool_implications_conjoin(actual,touch));
}

static Theorem disk_contour_segment(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-permutations","map-closed-carrier","map-node-inverse-normalized","permutation-closed-carrier",
    "orbit-equal","orbit-self","orbit-closed","orbit-simple-path-in-orbit","map-rlink-ring-face-unique"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","list-cyclic-index","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_finite_orbit_path(s),0,2},{require_finite_orbit(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_inverse(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_function_image(s),0,1},{require_closed_under(s),0,2},{require_map_closed(s),0,2},
    {require_permutation_on(s),0,2},{require_finite(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_map_rlink(s),0,2},{require_is_finite_map(s),0,1},{require_natural_successor(s),0,1},
    {require_is_list(s),0,1},{require_list_last_or(s),0,2},{require_list_path(s),2,2},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=disk_segment(&v,logic_assume(rule.x),rule.y);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
