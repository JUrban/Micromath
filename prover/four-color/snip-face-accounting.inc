typedef struct {
  const DiskRegion *v;
  SnipFaceSpace face;
  Symbol A,J,N,body,inDisk,inRem,onRim;
  Theorem guard,rimDisk,rimRem,allDarts,diskBelow,remBelow;
} SnipFaceCount;

static Theorem snip_face_count_row(const SnipFaceCount *c,Symbol map,Symbol area,Symbol all,Theorem carrier,bool remainder){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(carrier)->x,b=context.Bvar0,x=fol_witness(all,false);
  Symbol field=unary(require_map_face(s),map),op=require_map_face_orbit(s);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem guard=logic_weaken(h,c->guard),rest=logic_and_right(guard);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,area));
  Theorem input=bool_implications_conjoin(logic_and_left(guard),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_right(rest),in)));
  const char *name=remainder?"map-snip-remainder-face-orbit":"map-snip-disk-face-exact";
  Theorem exactFace=apply(fact(s,name,v->data,x,h),input);
  Symbol raw=term(c->face.orbit,pair(unary(require_map_darts(s),map),field),x);
  Theorem def=opened(op,map,x);
  def=proof_trans(def,fol_equal(get_thm(def)->f,raw));
  Theorem change=fol_object_congruence(logic_weaken(h,carrier),term(c->face.orbit,pair(b,ctx_lift(field)),ctx_lift(x)));
  Theorem left=chain(logic_eq_symmetry(change),exact(h,proof_symm(def)));
  Theorem right=fol_object_congruence(exact(h,snip_face_view(&c->face,x)),set_intersect2(b,ctx_lift(area)));
  Theorem result=chain(chain(left,exactFace),right);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem snip_side_face_count(const SnipFaceCount *c,bool remainder){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->guard)->x,b=context.Bvar0,area=remainder?c->J:c->N;
  Symbol op=remainder?require_map_snip_remainder(s):require_map_snip_disk(s),map=term(op,v->m,v->r);
  Symbol field=unary(require_map_face(s),map),space=pair(area,field);
  Symbol fam=require_orbit_family(s),card=require_nat_cardinality(s);
  const char *name=remainder?"map-snip-remainder-valid":"map-snip-disk-valid";
  Theorem fields=apply(fact(s,name,v->data,Y,g),c->guard);
  Theorem carrier=logic_and_left(logic_and_right(fields));
  Theorem law=fact(s,"orbit-projected-family-count",pair(c->face.space,space),Y,g);
  ThmBody pre=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And);
  Symbol all=view(view(pre.y,boolean.And).y,boolean.And).y;
  Theorem rows=snip_face_count_row(c,map,area,all,carrier,remainder);
  Theorem input=bool_implications_conjoin(c->face.finite,bool_implications_conjoin(c->face.permutation,
    bool_implications_conjoin(remainder?c->remBelow:c->diskBelow,rows)));
  Theorem equal=apply(law,input);
  Theorem change=fol_object_congruence(carrier,unary(card,term(fam,b,ctx_lift(field))));
  return chain(change,equal);
}

static Theorem snip_face_sets_union(const SnipFaceCount *c){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->guard)->x,b=context.Bvar0;
  Theorem split=exact(g,proof_symm(set_image_union(c->N,c->J,c->body)));
  Theorem move=fol_object_congruence(c->allDarts,set_image(b,ctx_comp(c->body,ctx_keep(context.Tail))));
  Theorem result=chain(split,move);
  Theorem def=opened(require_orbit_family(v->s),v->darts,v->face);
  return chain(result,exact(g,proof_symm(def)));
}

static Theorem snip_common_face(const SnipFaceCount *c,Symbol orbit,Theorem d,Theorem r){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(d)->x,b=context.Bvar0,x,y;
  Theorem a=snip_image_point(c->N,c->body,orbit,d,&x),j=snip_image_point(c->J,c->body,orbit,r,&y);
  Theorem left=logic_and_right(a),right=logic_and_right(j);
  Symbol Of=term(c->face.orbit,c->face.space,x),named=term(require_map_face_orbit(s),v->m,x);
  Symbol meet=quant_exists_and(set_in(b,ctx_lift(Of)),set_in(b,ctx_lift(v->rim)));
  Symbol on=both(g,meet),off=both(g,neg(meet));
  Theorem found=logic_and_right(logic_assume(on)),parts=fol_exists_eliminate(found);
  Symbol z=fol_witness(get_thm(found)->y,true);
  Theorem same=snip_face_same(&c->face,x,z,logic_and_left(parts));
  Theorem yes=snip_image_include(v->rim,c->body,orbit,z,logic_and_right(parts),chain(logic_weaken(on,left),same));

  Theorem absence=contact_disjoint(Of,v->rim,logic_and_right(logic_assume(off)));
  Theorem exposed=exact(off,proof_symm(snip_face_view(&c->face,x)));
  Theorem disjoint=rewrite(absence,fol_object_congruence(exposed,set_disjoint(b,ctx_lift(v->rim))));
  Theorem rule=fact(s,"map-disk-face-disjoint-contained",v->data,x,off);
  Theorem covered=apply(rule,bool_implications_conjoin(logic_weaken(off,logic_and_left(a)),disjoint));
  Theorem yIn=fol_rewrite(logic_weaken(off,logic_and_left(j)),set_difference_membership(y,v->darts,c->A));
  Theorem self=apply(fact(s,"orbit-self",c->face.space,y,off),logic_and_left(yIn));
  Theorem oldEq=chain(logic_eq_symmetry(logic_weaken(off,right)),logic_weaken(off,left));
  Theorem yFace=move_set(y,self,chain(oldEq,exposed));
  Theorem yInto=disk_bounded_member(y,named,c->A,covered,yFace);
  Theorem no=logic_contradiction(yInto,logic_and_right(yIn),set_in(orbit,c->onRim));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(meet))),yes,no);
}

static Theorem snip_face_sets_intersection(const SnipFaceCount *c){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->guard)->x,overlap=set_intersect2(c->inDisk,c->inRem);
  Symbol a=set_subset_witness(overlap,c->onRim),h=both(g,set_in(a,overlap));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(a,c->inDisk,c->inRem));
  Theorem common=snip_common_face(c,a,logic_and_left(parts),logic_and_right(parts));
  Theorem first=set_subset_intro(overlap,c->onRim,logic_curry(common));
  Symbol q=set_subset_witness(c->onRim,overlap),k=both(g,set_in(q,c->onRim)),y;
  Theorem image=snip_image_point(v->rim,c->body,q,logic_and_right(logic_assume(k)),&y);
  Theorem yRim=logic_and_left(image),read=logic_and_right(image);
  Theorem d=disk_bounded_member(y,v->rim,c->N,c->rimDisk,yRim),r=disk_bounded_member(y,v->rim,c->J,c->rimRem,yRim);
  Theorem left=snip_image_include(c->N,c->body,q,y,d,read),right=snip_image_include(c->J,c->body,q,y,r,read);
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(left,right),set_intersection_membership(q,c->inDisk,c->inRem));
  Theorem second=set_subset_intro(c->onRim,overlap,logic_curry(in));
  return fol_rewrite(bool_implications_conjoin(first,second),set_extensionality(overlap,c->onRim));
}

static SnipFaceCount snip_face_count_data(const DiskRegion *v,Theorem guard){
  DefinitionState *s=v->s;
  Symbol g=get_thm(guard)->x,b=context.Bvar0,N=v->region,D=v->darts,R=v->rim;
  Symbol A=term(require_map_disk_edge_interior(s),v->m,v->r),J=set_difference(D,A),Q=set_difference(D,N);
  SnipFaceSpace face=snip_face_space(v,g);
  Symbol body=term(face.orbit,ctx_lift(face.space),b);
  Theorem valid=logic_and_left(guard),simple=logic_and_right(logic_and_right(guard));
  Theorem rim=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem closed=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(valid,rim));
  Theorem parts=apply(fact(s,"map-snip-carrier-partitions",v->data,Y,g),bool_implications_conjoin(valid,simple));
  Theorem remBlocks=logic_and_left(logic_and_right(parts));
  Theorem rimRem=rewrite(truth(g,set_union_inclusion(Q,R,true)),fol_object_congruence(remBlocks,set_subset(ctx_lift(R),b)));
  Theorem start=fol_object_congruence(logic_eq_symmetry(remBlocks),set_union2(ctx_lift(N),b));
  Theorem assoc=exact(g,proof_symm(set_lattice_associative(true,N,Q,R)));
  Theorem base=exact(g,set_union_difference(N,D));
  Theorem below=disk_region_subset(v,g);
  Theorem absorbN=cut_compose(below,set_lattice_selected(true,N,D));
  Theorem step=fol_object_congruence(chain(base,absorbN),set_union2(b,ctx_lift(R)));
  Theorem absorbR=cut_compose(rim,set_lattice_selected(true,R,D));
  Theorem finish=chain(exact(g,set_lattice_commutative(true,D,R)),absorbR);
  Theorem all=chain(chain(chain(start,assoc),step),finish);
  return (SnipFaceCount){v,face,A,J,N,body,set_image(N,body),set_image(J,body),set_image(R,body),
    guard,logic_and_left(closed),rimRem,all,below,truth(g,set_difference_subset(D,A))};
}

static Theorem snip_face_image_finite(const SnipFaceCount *c,Symbol source,Symbol image,Theorem subset){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(subset)->x;
  Theorem finite=apply(truth(g,cardinal_truth(s,"finite-subset",source,v->darts)),bool_implications_conjoin(c->face.finite,subset));
  Theorem result=apply(truth(g,cardinal_truth(s,"finite-image",source,c->body)),finite);
  return fol_align_conclusion(result,unary(require_finite(s),image));
}

static Theorem snip_face_count_sum(Symbol op,Theorem lhs,Theorem rhs){
  Symbol b=context.Bvar0;
  ThmBody a=view(get_thm(lhs)->y,equality_axioms.Eq),d=view(get_thm(rhs)->y,equality_axioms.Eq);
  return chain(fol_object_congruence(lhs,term(op,b,ctx_lift(d.x))),fol_object_congruence(rhs,term(op,ctx_lift(a.y),b)));
}

static Theorem snip_face_count(const DiskRegion *v,Theorem guard){
  DefinitionState *s=v->s;
  Symbol g=get_thm(guard)->x,b=context.Bvar0,card=require_nat_cardinality(s),add=require_integer_add(s),body=unary(card,b);
  SnipFaceCount c=snip_face_count_data(v,guard);
  Theorem d=snip_side_face_count(&c,false),r=snip_side_face_count(&c,true);
  Theorem dFinite=snip_face_image_finite(&c,c.N,c.inDisk,c.diskBelow);
  Theorem rFinite=snip_face_image_finite(&c,c.J,c.inRem,c.remBelow);
  Theorem unionCount=apply(truth(g,cardinal_truth(s,"finite-union-intersection-count",c.inDisk,c.inRem)),
    bool_implications_conjoin(dFinite,rFinite));
  Theorem sum=snip_face_count_sum(add,d,r);
  Theorem all=fol_object_congruence(snip_face_sets_union(&c),body);
  Theorem meet=fol_object_congruence(snip_face_sets_intersection(&c),body);
  Theorem simple=logic_and_right(logic_and_right(guard));
  Theorem ring=apply(fact(s,"map-rlink-ring-face-count",v->data,Y,g),simple);
  Theorem out=snip_face_count_sum(add,all,chain(meet,ring));
  return chain(chain(sum,unionCount),out);
}

static Theorem snip_face_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-face-exact","map-snip-remainder-face-orbit","map-snip-disk-valid","map-snip-remainder-valid",
    "orbit-projected-family-count","map-disk-node-closed","map-snip-carrier-partitions","map-disk-face-disjoint-contained",
    "map-rlink-ring-face-count","map-permutations","permutation-closed-carrier","orbit-self","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const counts[]={"finite-subset","finite-image","finite-union-intersection-count"};
  for(unsigned i=0;i<sizeof(counts)/sizeof(*counts);++i)(void)cardinal_truth(s,counts[i],X,Y);
  (void)set_image_union(X,Y,context.Bvar0);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_planar(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_select(s),2,2},{require_intersection(s),0,2},{require_finite(s),0,1},{require_nat_cardinality(s),0,1},
    {require_integer_add(s),0,2},{sets.Union2,0,2},{sets.Image,2,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_face_count(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
