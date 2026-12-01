static Theorem snip_image_point(Symbol set,Symbol body,Symbol out,Theorem member,Symbol *x){
  Symbol g=get_thm(member)->x;
  Theorem witness=fol_rewrite(member,set_image_membership(out,set,body));
  *x=fol_witness(get_thm(witness)->y,true);
  Theorem data=fol_exists_eliminate(witness);
  Theorem value=chain(logic_and_right(data),exact(g,fol_value(*x,body)));
  return bool_implications_conjoin(logic_and_left(data),value);
}

static Theorem snip_image_include(Symbol set,Symbol body,Symbol out,Symbol x,Theorem in,Theorem value){
  Symbol g=get_thm(in)->x;
  Theorem shape=set_image_membership(out,set,body);
  Theorem read=chain(value,exact(g,proof_symm(fol_value(x,body))));
  Theorem witness=fol_exists_intro(get_thm(shape)->f,x,bool_implications_conjoin(in,read));
  return fol_rewrite_reverse(witness,shape);
}

typedef struct {
  const DiskRegion *v;
  SnipFaceSpace face;
  Symbol w,n,body,ringBody;
  Theorem typed;
} RingFaceFamily;

static Theorem ring_face_image_direction(const RingFaceFamily *c,Symbol left,Symbol right,bool fromIndex){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->typed)->x,b=context.Bvar0,out=set_subset_witness(left,right),h=both(g,set_in(out,left));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem packed;
  if(fromIndex){
    Symbol i;
    Theorem data=snip_image_point(c->n,c->body,out,in,&i);
    Symbol z=term(v->at,c->w,i);
    Theorem rim=list_index_range(s,c->w,i,logic_weaken(h,c->typed),logic_and_left(data));
    Theorem cast=exact(h,snip_face_view(&c->face,z));
    packed=snip_image_include(v->rim,c->ringBody,out,z,rim,chain(logic_and_right(data),cast));
  }else{
    Symbol z,i;
    Theorem data=snip_image_point(v->rim,c->ringBody,out,in,&z);
    Theorem index=list_range_witness(s,v->r,z,logic_and_left(data),&i);
    Theorem bounded=move_set(i,logic_and_left(index),logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,h)));
    Theorem first=exact(h,proof_symm(snip_face_view(&c->face,z)));
    Symbol op=require_map_face_orbit(s);
    Theorem entry=fol_object_congruence(logic_and_right(index),term(op,ctx_lift(v->m),b));
    Theorem value=chain(chain(logic_and_right(data),first),entry);
    packed=snip_image_include(c->n,c->body,out,i,bounded,value);
  }
  return set_subset_intro(left,right,logic_curry(fol_align_conclusion(packed,set_in(out,right))));
}

static Theorem snip_ring_face_count(const DiskRegion *v,Theorem simple){
  DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,b=context.Bvar0,w=unary(v->normal,v->r),n=unary(v->len,w);
  Symbol inj=require_injective_function(s),fg=require_function_graph(s),card=require_nat_cardinality(s);
  Symbol s0=require_map_simple_rlink_ring(s);
  Theorem bounds=fol_rewrite(simple,opened(s0,v->m,v->r)),injective=logic_and_left(logic_and_right(bounds));
  Symbol graph=view(get_thm(injective)->y,inj).x;
  ThmBody raw=view(graph,fg);
  SnipFaceSpace face=snip_face_space(v,g);
  Symbol ringBody=term(face.orbit,ctx_lift(face.space),b),image=set_image(v->rim,ringBody);
  Symbol indexImage=set_image(n,raw.y);
  Theorem typed=list(s,"to-list-valid",v->r,Y,g);
  RingFaceFamily c={v,face,w,n,raw.y,ringBody,typed};
  Theorem forward=ring_face_image_direction(&c,indexImage,image,true);
  Theorem reverse=ring_face_image_direction(&c,image,indexImage,false);
  Theorem equal=fol_rewrite(bool_implications_conjoin(forward,reverse),set_extensionality(indexImage,image));
  Theorem range=chain(truth(g,fun_graph_range(s,n,raw.y)),equal);
  Theorem domain=truth(g,fun_graph_domain(s,n,raw.y));

  FolFold folds[4];
  fol_unfold_begin(&folds[0],inj);fol_unfold_begin(&folds[1],require_function(s));
  fol_unfold_begin(&folds[2],require_relation(s));fol_unfold_begin(&folds[3],require_inverse(s));
  Theorem bijection=cut_compose(bool_implications_conjoin(injective,bool_implications_conjoin(domain,range)),
    cardinal_bijection_cardinality(s,n,image,graph));
  for(unsigned i=4;i-->0;)fol_fold_end(&folds[i]);
  Theorem natural=list(s,"list-length-natural",w,Y,g);
  Theorem nCount=cut_compose(natural,cardinal_natural_value(s,n));
  Symbol rim=v->rim,d=v->darts;
  Theorem finite=apply(truth(g,cardinal_truth(s,"finite-subset",rim,d)),
    bool_implications_conjoin(face.finite,logic_and_left(bounds)));
  Theorem imageFinite=apply(truth(g,cardinal_truth(s,"finite-image",rim,ringBody)),finite);
  Theorem rawCount=apply(truth(g,cardinal_truth(s,"finite-cardinality",image,Y)),imageFinite);
  Theorem result=chain(chain(rawCount,logic_eq_symmetry(bijection)),nCount);
  return fol_align_conclusion(result,eq_value(unary(card,image),n));
}

static Theorem snip_ring_face_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-permutations",X,Y);
  (void)four_color_finitary_fact(s,"permutation-closed-carrier",X,Y);
  const char *const cardinal[]={"finite-subset","finite-image","finite-cardinality"};
  for(unsigned i=0;i<sizeof(cardinal)/sizeof(*cardinal);++i)(void)cardinal_truth(s,cardinal[i],X,Y);
  const char *const lists[]={"list-length-natural","to-list-valid","list-length-normalized","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)cardinal_bijection_cardinality(s,X,Y,X);
  (void)cardinal_natural_value(s,X);
  FolOperator ops[]={{require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_finite_orbit(s),0,2},
    {require_map_face_orbit(s),0,2},{require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_injective_function(s),0,1},
    {require_function_image(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_finite(s),0,1},{require_natural(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_ring_face_count(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
