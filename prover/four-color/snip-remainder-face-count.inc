typedef struct {
  const SnipFaceCount *c;
  Symbol exterior,classes,band,outside;
  Theorem belowDarts,belowRemainder,remainderParts;
} StrictExterior;

static StrictExterior snip_strict_exterior(const SnipFaceCount *c){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->guard)->x,op=require_map_disk_face_exterior(s),S=term(op,v->m,v->r);
  Symbol x=set_subset_witness(S,v->darts),h=both(g,set_in(x,S));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),snip_strict_member(v,op,x));
  Theorem below=set_subset_intro(S,v->darts,logic_curry(logic_and_left(parts)));
  Symbol y=set_subset_witness(S,c->J),k=both(g,set_in(y,S)),N=v->region;
  Theorem info=fol_rewrite(logic_and_right(logic_assume(k)),snip_strict_member(v,op,y));
  Theorem in=logic_and_left(info),off=logic_and_left(logic_and_right(info));
  Theorem outside=snip_difference_member(y,v->darts,N,in,off);
  Theorem valid=logic_and_left(c->guard),simple=logic_and_right(logic_and_right(c->guard));
  Theorem carrier=apply(fact(s,"map-snip-carrier-partitions",v->data,Y,g),bool_implications_conjoin(valid,simple));
  Theorem join=logic_and_left(logic_and_right(carrier));
  Symbol R=v->rim,B=set_difference(v->darts,N);
  Theorem joined=snip_join_member(y,B,R,outside,false);
  Theorem result=move_set(y,joined,logic_weaken(k,join));
  Theorem belowRem=set_subset_intro(S,c->J,logic_curry(result));
  Symbol band=term(require_map_face_band(s),v->m,v->r);
  return (StrictExterior){c,S,set_image(S,c->body),band,B,below,belowRem,join};
}

static Theorem snip_rem_face_in_band(const StrictExterior *a,Symbol ox,Symbol x,Theorem reads,Theorem in){
  const SnipFaceCount *c=a->c;
  const DiskRegion *v=c->v;
  Symbol g=get_thm(in)->x,z,face=require_map_face_orbit(v->s);
  Theorem exists=fol_rewrite(in,snip_band_member(v,x));
  z=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists),from=exact(g,snip_face_view(&c->face,z));
  Theorem named=fol_align_conclusion(logic_and_right(parts),set_in(x,term(face,v->m,z)));
  Theorem root=move_set(x,named,from);
  Theorem same=snip_face_same(&c->face,z,x,root);
  return snip_image_include(v->rim,c->body,ox,z,logic_and_left(parts),chain(reads,logic_eq_symmetry(same)));
}

static Theorem snip_rem_face_partition(const StrictExterior *a){
  const SnipFaceCount *c=a->c;
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->guard)->x,A=c->inRem,R=c->onRim,S=a->classes,unioned=set_union2(R,S);
  Symbol y=set_subset_witness(A,unioned),x,h=both(g,set_in(y,A));
  Theorem point=snip_image_point(c->J,c->body,y,logic_and_right(logic_assume(h)),&x);
  Symbol hit=set_in(x,a->band),on=both(h,hit),off=both(h,neg(hit));
  Theorem atBand=snip_rem_face_in_band(a,y,x,logic_weaken(on,logic_and_right(point)),logic_and_right(logic_assume(on)));
  Theorem left=snip_join_member(y,R,S,atBand,false);

  Theorem retained=logic_weaken(off,logic_and_left(point));
  Theorem live=disk_bounded_member(x,c->J,v->darts,c->remBelow,retained);
  Theorem partition=move_set(x,retained,logic_eq_symmetry(logic_weaken(off,a->remainderParts)));
  Theorem split=fol_rewrite(partition,set_union2_membership(x,a->outside,v->rim));
  Symbol outside=set_in(x,a->outside),onRim=set_in(x,v->rim);
  Symbol outsideCase=both(off,outside),yesRim=both(off,onRim);
  Theorem self=apply(fact(s,"orbit-self",c->face.space,x,yesRim),logic_weaken(yesRim,live));
  Theorem named=move_set(x,self,exact(yesRim,proof_symm(snip_face_view(&c->face,x))));
  Theorem sem=snip_band_member(v,x);
  Theorem witness=fol_exists_intro(get_thm(sem)->f,x,bool_implications_conjoin(logic_and_right(logic_assume(yesRim)),
    named));
  Theorem band=fol_rewrite_reverse(witness,sem);
  Theorem clash=logic_contradiction(band,logic_extract(yesRim,neg(hit)),outside);
  Theorem outsideValue=logic_or_cases(split,logic_and_right(logic_assume(outsideCase)),clash);
  Theorem away=fol_rewrite(outsideValue,set_difference_membership(x,v->darts,v->region));
  Theorem offBand=logic_and_right(logic_assume(off));
  Theorem condition=bool_implications_conjoin(logic_and_left(away),bool_implications_conjoin(logic_and_right(away),offBand));
  Theorem ext=fol_rewrite_reverse(condition,snip_strict_member(v,require_map_disk_face_exterior(s),x));
  Theorem exterior=snip_image_include(a->exterior,c->body,y,x,ext,logic_weaken(off,logic_and_right(point)));
  Theorem right=snip_join_member(y,R,S,exterior,true);
  Theorem cases=truth(h,proof_symm(bool_or_complement(hit)));
  Theorem before=set_subset_intro(A,unioned,logic_curry(logic_or_cases(cases,left,right)));

  Theorem r=cut_compose(c->rimRem,set_image_monotone(v->rim,c->J,c->body));
  Theorem k=cut_compose(a->belowRemainder,set_image_monotone(a->exterior,c->J,c->body));
  Theorem after=apply(truth(g,set_union_subset(R,S,A)),bool_implications_conjoin(r,k));
  return fol_rewrite(bool_implications_conjoin(before,after),set_extensionality(A,unioned));
}

static Theorem snip_rem_face_disjoint(const StrictExterior *a){
  const SnipFaceCount *c=a->c;
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->guard)->x,R=c->onRim,S=a->classes;
  Theorem def=set_disjoint_definition(R,S);
  Symbol all=get_thm(def)->f,q=fol_witness(all,false),x,z;
  ThmBody row=view(get_thm(fol_evaluate(q,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,set_in(q,S));
  Theorem rim=snip_image_point(v->rim,c->body,q,logic_extract(k,row.x),&z);
  Theorem ext=snip_image_point(a->exterior,c->body,q,logic_and_right(logic_assume(k)),&x);
  Theorem area=fol_rewrite(logic_and_left(ext),snip_strict_member(v,require_map_disk_face_exterior(s),x));
  Theorem self=apply(fact(s,"orbit-self",c->face.space,x,k),logic_and_left(area));
  Theorem eq=chain(logic_eq_symmetry(logic_and_right(ext)),logic_and_right(rim));
  Theorem face=move_set(x,self,chain(eq,exact(k,proof_symm(snip_face_view(&c->face,z)))));
  Theorem sem=snip_band_member(v,x);
  Theorem witness=fol_exists_intro(get_thm(sem)->f,z,bool_implications_conjoin(logic_and_left(rim),face));
  Theorem band=fol_rewrite_reverse(witness,sem);
  Theorem no=logic_and_right(logic_and_right(area));
  Theorem away=interval_nonmembership(set_in(q,S),band,no);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(away,row.y))),def);
}

static Theorem snip_rem_strict_face_count(const DiskRegion *v,Theorem guard){
  DefinitionState *s=v->s;
  Symbol g=get_thm(guard)->x,b=context.Bvar0,card=require_nat_cardinality(s),add=require_integer_add(s);
  SnipFaceCount c=snip_face_count_data(v,guard);
  StrictExterior a=snip_strict_exterior(&c);
  Theorem projected=snip_side_face_count(&c,true),partition=snip_rem_face_partition(&a);
  Theorem separate=snip_rem_face_disjoint(&a),simple=logic_and_right(logic_and_right(guard));
  Theorem ring=apply(fact(s,"map-rlink-ring-face-count",v->data,Y,g),simple);
  Theorem rimBelow=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem rimFinite=snip_face_image_finite(&c,v->rim,c.onRim,rimBelow);
  Theorem extFinite=snip_face_image_finite(&c,a.exterior,a.classes,a.belowDarts);
  Theorem count=apply(truth(g,cardinal_truth(s,"finite-disjoint-union",c.onRim,a.classes)),
    bool_implications_conjoin(rimFinite,bool_implications_conjoin(extFinite,separate)));
  Symbol joined=set_union2(c.onRim,a.classes);
  Theorem uCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",joined,Y)),logic_and_left(count));
  Theorem rCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",c.onRim,Y)),rimFinite);
  Theorem eCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",a.classes,Y)),extFinite);
  Theorem right=snip_face_count_sum(add,chain(logic_eq_symmetry(rCard),ring),logic_eq_symmetry(eCard));
  Theorem move=fol_object_congruence(partition,unary(card,b));
  return chain(chain(chain(chain(projected,move),uCard),logic_and_right(count)),right);
}

static Theorem snip_rem_strict_face_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-remainder-face-orbit","map-snip-remainder-valid","orbit-projected-family-count",
    "map-disk-node-closed","map-snip-carrier-partitions","map-rlink-ring-face-count","map-permutations",
    "permutation-closed-carrier","orbit-self","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const counts[]={"finite-subset","finite-image","finite-disjoint-union","finite-cardinality"};
  for(unsigned i=0;i<sizeof(counts)/sizeof(*counts);++i)(void)cardinal_truth(s,counts[i],X,Y);
  (void)set_image_monotone(X,Y,context.Bvar0);
  FolOperator ops[]={{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_disk_face_exterior(s),0,2},{require_map_face_band(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_orbit_family(s),0,2},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_function_image(s),0,1},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},{require_select(s),2,2},
    {require_intersection(s),0,2},{require_finite(s),0,1},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},
    {require_integer_add(s),0,2},{sets.Union2,0,2},{sets.Image,2,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=snip_rem_strict_face_count(&v,logic_assume(rule.x));
  FolFold raw;
  fol_unfold_begin(&raw,require_map_face_orbit(s));
  result=fol_align_conclusion(result,rule.y);
  fol_fold_end(&raw);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
