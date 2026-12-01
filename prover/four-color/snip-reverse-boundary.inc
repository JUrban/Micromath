static Theorem snip_reverse_boundary(const DiskRegion *v,Symbol result){
  DefinitionState *s=v->s;Symbol g=boolean.True,b=context.Bvar0;
  Symbol w=unary(v->normal,v->r),q=term(require_map_mirror_ring(s),v->m,v->r),source=unary(v->normal,q);
  Symbol rev=four_color_patch_require(s,PATCH_REVERSE_LIST),word=unary(rev,source),n=unary(v->len,w);
  Theorem shape=fact(s,"ring-mirror-shape",v->m,v->r,g),qTyped=logic_and_left(shape);
  Theorem fix=apply(list(s,"to-list-identity",q,Y,g),qTyped);
  Theorem qLength=chain(fol_object_congruence(fix,unary(v->len,b)),logic_and_right(shape));
  Symbol source0=unary(v->normal,source);
  Theorem lengths=chain(list(s,"list-length-normalized",source,Y,g),qLength);
  Theorem reversed=fact(s,"patch-reverse-shape",source,Y,g);
  Theorem length=chain(logic_and_right(reversed),lengths);
  Symbol all=view(view(result,boolean.And).y,boolean.And).y,i=fol_witness(all,false),s0=unary(v->len,source0);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),op=require_color_reverse_index(s),j=term(op,n,i),j0=term(op,s0,i);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem bounded=move_set(i,in,logic_eq_symmetry(logic_weaken(h,lengths)));
  Theorem data=apply(fact(s,"patch-reverse-value",source,i,h),bounded);
  Theorem index=fol_object_congruence(logic_weaken(h,lengths),term(op,b,ctx_lift(i)));
  Theorem oldGraph=chain(list(s,"to-list-idempotent",q,Y,h),logic_weaken(h,fix));
  Theorem read=chain(chain(data,cut_graph_agreement(v,j0,oldGraph)),fol_object_congruence(index,term(v->at,ctx_lift(q),b)));
  Theorem natural=list(s,"list-length-natural",w,Y,h);
  Theorem guard=bool_implications_conjoin(natural,in);
  Theorem jIn=logic_and_right(apply(fact(s,"color-reverse-index-bound",n,i,h),guard));
  Theorem right=apply(fact(s,"ring-mirror-at",v->data,j,h),jIn);
  Theorem twice=apply(fact(s,"ring-reverse-index-involution",n,i,h),guard);
  Symbol values=term(v->at,ctx_lift(v->edge),term(v->at,ctx_lift(w),b));
  Theorem value=chain(chain(read,right),fol_object_congruence(twice,values));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(value,row.y)));
  Symbol valid=unary(require_is_list(s),word);
  return bool_implications_conjoin(fol_align_conclusion(logic_and_left(reversed),valid),bool_implications_conjoin(length,rows));
}

static Theorem snip_reverse_boundary_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"ring-mirror-shape","ring-mirror-at","patch-reverse-shape","patch-reverse-value",
    "color-reverse-index-bound","ring-reverse-index-involution"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const lists[]={"to-list-identity","to-list-idempotent","list-length-normalized","list-length-natural"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_mirror_ring(s),0,2},{four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},
    {require_map_edge(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_list_length(s),0,1},{require_color_reverse_index(s),0,2},{require_natural(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol rule=get_thm(opened(target,X,Y))->f;
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=logic_close(fol_align_conclusion(snip_reverse_boundary(&v,rule),rule));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
