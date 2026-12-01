static Theorem rlink_order_injective(const DiskRegion *v,Symbol w,Theorem domain,Theorem function,Theorem simple){
  DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,all=fun_value_injectivity(w),t=fol_witness(all,false),i=p0(t),j=p1(t);
  Symbol iAt=term(v->at,w,i),jAt=term(v->at,w,j),orbit=require_map_face_orbit(s);
  ThmBody row=view(get_thm(fol_evaluate(t,fol_body(all,false)))->f,boolean.Impl),values=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,values.x);
  Theorem bounds=logic_extract(k,row.x),left=logic_and_left(bounds),right=logic_and_right(bounds);
  Theorem length=logic_weaken(k,domain);
  left=move_set(i,left,length);
  right=move_set(j,right,length);
  Theorem read=logic_and_right(logic_assume(k));
  FolFold at;
  fol_unfold_begin(&at,v->at);
  read=fol_align_conclusion(read,eq_value(iAt,jAt));
  fol_fold_end(&at);
  Theorem face=fol_object_congruence(read,term(orbit,ctx_lift(v->m),context.Bvar0));
  Theorem rule=fact(s,"map-rlink-ring-face-indices",v->data,pair(i,j),k);
  Theorem same=apply(rule,bool_implications_conjoin(logic_weaken(k,simple),bool_implications_conjoin(left,right)));
  Theorem indices=rewrite(face,same);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(indices,values.y))));
  Theorem law=fun_injective_from_values(w);
  Theorem input=bool_implications_conjoin(function,rows);
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem snip_index_permutation(const DiskRegion *v,Symbol w,Symbol steps,Symbol successor,Theorem domain,
                                      Theorem injection,Theorem perm){
  DefinitionState *s=v->s;
  Symbol g=get_thm(perm)->x,permutation=require_permutation_on(s),n=unary(v->len,w);
  Theorem old=fol_rewrite(perm,opened(permutation,n,steps)),rest=logic_and_right(old);
  FolFold raw[6];
  fol_unfold_begin(&raw[0],require_injective_function(s));
  fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));
  fol_unfold_begin(&raw[3],require_inverse(s));
  fol_unfold_begin(&raw[4],require_function_domain(s));
  fol_unfold_begin(&raw[5],v->image);
  Theorem equal=logic_eq_symmetry(domain);
  Theorem stepDomain=chain(fol_align_conclusion(logic_and_left(rest),eq_value(fun_domain(steps),n)),equal);
  Theorem stepRange=chain(fol_align_conclusion(logic_and_right(rest),eq_value(fun_image(steps),n)),equal);
  Theorem stepInj=fol_align_conclusion(logic_and_left(old),fun_injective(steps));
  Theorem law=fun_conjugate_permutation(w,steps);
  Theorem input=bool_implications_conjoin(injection,bool_implications_conjoin(stepInj,bool_implications_conjoin(stepDomain,stepRange)));
  Theorem conjugate=bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
  Theorem shape=opened(require_ring_cyclic_successor(s),v->r,v->r);
  Theorem graph=opened(require_graph_conjugate(s),w,steps);
  shape=proof_trans(proof_trans(shape,fol_equal(get_thm(shape)->f,get_thm(graph)->out)),graph);
  Symbol functionGraph=require_function_graph(s);
  ThmBody constructor=view(get_thm(shape)->f,functionGraph);
  shape=proof_trans(shape,opened(functionGraph,constructor.x,constructor.y));
  FolFold at;
  fol_unfold_begin(&at,v->at);
  shape=proof_trans(shape,fol_equal(get_thm(shape)->f,fun_conjugate(w,steps)));
  fol_fold_end(&at);
  Theorem out=opened(permutation,v->rim,successor);
  Symbol b=context.Bvar0,dom=require_function_domain(s),inj=require_injective_function(s);
  Theorem cast=exact(g,shape);
  Theorem moved=fol_object_congruence(logic_eq_symmetry(cast),fun_injective(b));
  Theorem newInj=fol_align_conclusion(rewrite(logic_and_left(conjugate),moved),unary(inj,successor));
  FolFold graphView[2];
  fol_unfold_begin(&graphView[0],functionGraph);
  fol_unfold_begin(&graphView[1],v->at);
  Theorem newDomain=chain(exact(g,proof_congruence(sets.Image,shape,proof_refl(p0(b)))),truth(g,fun_conjugate_domain(w,steps)));
  Theorem newRange=chain(exact(g,proof_congruence(sets.Image,shape,proof_refl(p1(b)))),logic_and_right(conjugate));
  Theorem outputDomain=exact(g,opened(dom,successor,successor));
  Theorem outputRange=exact(g,opened(v->image,successor,successor));
  Theorem targetRange=exact(g,proof_symm(opened(v->image,w,w)));
  newDomain=chain(chain(outputDomain,newDomain),targetRange);
  newRange=chain(chain(outputRange,newRange),targetRange);
  fol_fold_end(&graphView[1]);
  fol_fold_end(&graphView[0]);
  Theorem output=bool_implications_conjoin(newInj,bool_implications_conjoin(newDomain,newRange));
  Theorem result=fol_rewrite_reverse(fol_align_conclusion(output,get_thm(out)->f),out);
  for(unsigned i=6;i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem snip_successor_rows(const DiskRegion *v,Symbol w,Symbol steps,Symbol all,Theorem injection,Theorem domain){
  DefinitionState *s=v->s;
  Symbol g=get_thm(domain)->x,i=fol_witness(all,false),x=term(v->at,w,i),n=unary(v->len,w);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),named=term(require_graph_conjugate(s),w,steps),b=context.Bvar0;
  Theorem in=logic_and_right(logic_assume(h)),inDomain=move_set(i,in,logic_eq_symmetry(logic_weaken(h,domain)));
  Theorem raw=opened(require_function_domain(s),w,w);
  inDomain=move_set(i,inDomain,exact(h,proof_symm(raw)));
  Theorem law=fact(s,"function-conjugate-value",pair(w,steps),i,h);
  FolFold rawInj[4];
  fol_unfold_begin(&rawInj[0],require_injective_function(s));
  fol_unfold_begin(&rawInj[1],require_function(s));
  fol_unfold_begin(&rawInj[2],require_relation(s));
  fol_unfold_begin(&rawInj[3],require_inverse(s));
  Theorem transported=apply(law,bool_implications_conjoin(logic_weaken(h,injection),inDomain));
  for(unsigned k=4;k-->0;)fol_fold_end(&rawInj[k]);
  Theorem shape=opened(require_ring_cyclic_successor(s),v->r,v->r);
  Theorem before=exact(h,proof_congruence(v->at,shape,proof_refl(x)));
  before=fol_align_conclusion(before,eq_value(term(v->at,unary(require_ring_cyclic_successor(s),v->r),x),term(v->at,named,x)));
  Theorem after=apply(fact(s,"cyclic-index-graph-value",n,i,h),in);
  after=fol_object_congruence(after,term(v->at,ctx_lift(w),b));
  Theorem result=chain(chain(before,transported),after);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem rlink_ring_successor(DefinitionState *s,Symbol target,bool injectiveWord){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"function-conjugate-value",
    "cyclic-index-graph-permutation","cyclic-index-graph-value"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-valid","list-length-natural"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_conjugate_permutation(X,Y);
  (void)fun_conjugate_domain(X,Y);
  if(!injectiveWord){
    (void)four_color_finitary_fact(s,"map-rlink-ring-face-indices",X,Y);
    (void)fun_injective_from_values(X);
  }
  FolOperator ops[]={{require_map_simple_rlink_ring(s),0,2},{require_ring_cyclic_successor(s),0,1},
    {require_graph_conjugate(s),0,2},{require_cyclic_index_graph(s),0,1},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_map_face_orbit(s),0,2},{require_permutation_on(s),0,2},{require_injective_function(s),0,1},
    {require_natural(s),0,1},{require_natural_successor(s),0,1},{require_function_graph(s),2,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,injectiveWord?boolean.False:p0(X),injectiveWord?X:p1(X));
  Symbol g=rule.x,w=unary(v.normal,v.r),n=unary(v.len,w),p=unary(require_cyclic_index_graph(s),n),
    successor=unary(require_ring_cyclic_successor(s),v.r);
  Theorem typed=list(s,"to-list-valid",v.r,Y,g);
  Theorem domain=logic_eq_symmetry(apply(list(s,"list-length-valid",w,Y,g),typed));
  domain=fol_align_conclusion(domain,eq_value(fun_domain(w),n));
  Theorem inj=injectiveWord?logic_assume(g):rlink_order_injective(&v,w,domain,list_function(s,w,typed),logic_assume(g));
  Theorem natural=list(s,"list-length-natural",w,Y,g);
  Theorem cyclic=apply(fact(s,"cyclic-index-graph-permutation",n,Y,g),natural);
  Theorem permutation=snip_index_permutation(&v,w,p,successor,domain,inj,cyclic);
  Symbol output=injectiveWord?rule.y:view(rule.y,boolean.And).y;
  Symbol rows=view(output,boolean.And).y;
  Theorem values=snip_successor_rows(&v,w,p,rows,inj,domain);
  FolFold raw[4];
  fol_unfold_begin(&raw[0],require_injective_function(s));
  fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));
  fol_unfold_begin(&raw[3],require_inverse(s));
  inj=fol_align_conclusion(inj,unary(require_injective_function(s),w));
  for(unsigned i=4;i-->0;)fol_fold_end(&raw[i]);
  Theorem data=bool_implications_conjoin(permutation,values);
  Theorem result=fol_align_conclusion(injectiveWord?data:bool_implications_conjoin(inj,data),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
