typedef struct {
  const DiskRegion *v;
  Symbol w,n,reversed,normalized,node;
  Theorem typed,normal,reverseLength,carrier,rimBound,rimEq,rows,successor;
  CutPermutation step;
} SnipRemainderRim;

static Theorem cut_reversed_index(const SnipRemainderRim *c,const char *law,Symbol i,Theorem in){
  const DiskRegion *v=c->v;Symbol g=get_thm(in)->x;
  Theorem n=list(v->s,"list-length-natural",c->w,Y,g);
  return apply(fact(v->s,law,c->n,i,g),bool_implications_conjoin(n,in));
}

static Symbol cut_reverse_index(const SnipRemainderRim *c,Symbol i){
  return term(require_color_reverse_index(c->v->s),c->n,i);
}

static Symbol cut_cyclic_next(DefinitionState *s,Symbol n,Symbol i){
  Symbol next=unary(require_natural_successor(s),i);
  return ite(eq_value(next,n),boolean.False,next);
}

static Theorem cut_reverse_value(const SnipRemainderRim *c,Symbol i,Theorem in){
  const DiskRegion *v=c->v;Symbol g=get_thm(in)->x;
  Symbol b=context.Bvar0,op=require_color_reverse_index(v->s);
  Theorem length=list(v->s,"list-length-normalized",c->w,Y,g);
  Theorem convert=cut_graph_agreement(v,i,logic_weaken(g,c->normal));
  Theorem read=apply(fact(v->s,"patch-reverse-value",c->w,i,g),
    move_set(i,in,logic_eq_symmetry(length)));
  Theorem same=list(v->s,"to-list-idempotent",v->r,Y,g);
  Symbol k=term(op,unary(v->len,unary(v->normal,c->w)),i);
  Theorem index=fol_object_congruence(length,term(op,b,ctx_lift(i)));
  Theorem word=cut_graph_agreement(v,k,same);
  return chain(chain(chain(convert,read),word),fol_object_congruence(index,term(v->at,ctx_lift(c->w),b)));
}

static Theorem cut_graph_injection(DefinitionState *s,Symbol domain,Symbol body,Theorem rows){
  FolFold raw[5];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));fol_unfold_begin(&raw[3],require_inverse(s));
  fol_unfold_begin(&raw[4],require_function_graph(s));
  Symbol g=get_thm(rows)->x,op=require_injective_function(s),graph=term(require_function_graph(s),domain,body);
  Theorem result=apply(truth(g,fun_graph_injective(s,domain,body)),rows);
  result=fol_align_conclusion(result,unary(op,graph));
  for(unsigned f=5;f-->0;)fol_fold_end(&raw[f]);
  return result;
}

static Theorem cut_reverse_injective(const SnipRemainderRim *c,Theorem inj){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(inj)->x,b=context.Bvar0;
  Theorem def=opened(four_color_patch_require(s,PATCH_REVERSE_LIST),c->w,c->w);
  ThmBody raw=view(get_thm(def)->f,require_function_graph(s));
  Symbol all=fun_graph_injectivity_predicate(raw.x,raw.y),p=fol_witness(all,false),i=p0(p),j=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x);
  Theorem bound=logic_extract(k,row.x),length=list(s,"list-length-normalized",c->w,Y,k);
  Theorem iIn=move_set(i,logic_and_left(bound),length),jIn=move_set(j,logic_and_right(bound),length);
  Symbol a=cut_reverse_index(c,i),d=cut_reverse_index(c,j);
  Theorem aIn=logic_and_right(cut_reversed_index(c,"color-reverse-index-bound",i,iIn));
  Theorem dIn=logic_and_right(cut_reversed_index(c,"color-reverse-index-bound",j,jIn));
  Theorem wDomain=apply(list(s,"list-length-valid",c->w,Y,k),logic_weaken(k,c->typed));
  wDomain=fol_align_conclusion(wDomain,eq_value(c->n,fun_domain(c->w)));
  Symbol reverseOp=require_color_reverse_index(s),w0=unary(v->normal,c->w),n0=unary(v->len,w0);
  Symbol a0=term(reverseOp,n0,i),d0=term(reverseOp,n0,j);
  Theorem normal=list(s,"to-list-idempotent",v->r,Y,k);
  Theorem aEq=fol_object_congruence(length,term(reverseOp,b,ctx_lift(i)));
  Theorem dEq=fol_object_congruence(length,term(reverseOp,b,ctx_lift(j)));
  Symbol atIndex=term(v->at,ctx_lift(c->w),b);
  Theorem leftValue=chain(cut_graph_agreement(v,a0,normal),fol_object_congruence(aEq,atIndex));
  Theorem rightValue=chain(cut_graph_agreement(v,d0,normal),fol_object_congruence(dEq,atIndex));
  FolFold at;fol_unfold_begin(&at,v->at);
  Theorem values=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(v->at,w0,a0),term(v->at,w0,d0)));
  fol_fold_end(&at);
  values=chain(chain(logic_eq_symmetry(leftValue),values),rightValue);
  FolFold folds[5];
  fol_unfold_begin(&folds[0],require_injective_function(s));fol_unfold_begin(&folds[1],require_function(s));
  fol_unfold_begin(&folds[2],require_relation(s));fol_unfold_begin(&folds[3],require_inverse(s));
  fol_unfold_begin(&folds[4],v->at);
  Theorem input=bool_implications_conjoin(logic_weaken(k,inj),bool_implications_conjoin(
    bool_implications_conjoin(move_set(a,aIn,wDomain),move_set(d,dIn,wDomain)),values));
  Theorem ordered=apply(truth(k,fun_injective_values(c->w,a,d)),input);
  for(unsigned f=5;f-->0;)fol_fold_end(&folds[f]);
  Theorem reverse=fol_object_congruence(ordered,term(require_color_reverse_index(s),ctx_lift(c->n),b));
  Theorem left=cut_reversed_index(c,"ring-reverse-index-involution",i,iIn);
  Theorem right=cut_reversed_index(c,"ring-reverse-index-involution",j,jIn);
  Theorem equal=chain(chain(logic_eq_symmetry(left),reverse),right);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(equal,test.y))));
  Theorem result=cut_graph_injection(s,raw.x,raw.y,rows);
  Symbol injOp=require_injective_function(s);
  Theorem named=fol_object_congruence(exact(g,proof_symm(def)),unary(injOp,b));
  result=rewrite(result,named);
  return rewrite(result,fol_object_congruence(logic_eq_symmetry(c->normal),unary(injOp,b)));
}

static Theorem remainder_rim_node_rows(const SnipRemainderRim *c,Symbol all){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->carrier)->x,i=fol_witness(all,false),b=context.Bvar0;
  Symbol source=term(v->at,c->normalized,i),len=unary(v->len,c->normalized);
  Symbol j=cut_cyclic_next(s,c->n,i),d=cut_reverse_index(c,j);
  Symbol y=term(v->at,c->w,d),inverse=c->step.inv;
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem length=logic_weaken(h,c->reverseLength);
  Theorem iIn=move_set(i,logic_and_right(logic_assume(h)),length);
  Theorem jIn=apply(list(s,"list-cyclic-index",c->w,i,h),iIn);
  Theorem dj=logic_and_right(cut_reversed_index(c,"color-reverse-index-bound",j,jIn));
  Theorem yRim=list_index_range(s,c->w,d,logic_weaken(h,c->typed),dj);
  Theorem read=cut_reverse_value(c,i,iIn);
  Theorem sourceRim=list_index_range(s,c->normalized,i,list(s,"to-list-valid",c->reversed,Y,h),
    fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(i,len)));
  sourceRim=move_set(source,sourceRim,logic_weaken(h,c->rimEq));
  Symbol D=get_thm(c->rimBound)->y;
  ThmBody cover=view(D,sets.Subset);
  Theorem sourceLive=disk_bounded_member(source,v->rim,cover.y,c->rimBound,sourceRim);
  Theorem info=apply(fol_all_eliminate(logic_weaken(h,c->rows),source),sourceLive);
  Theorem step=apply(logic_and_left(logic_and_right(info)),sourceRim);
  Theorem inCycle=apply(fol_all_eliminate(logic_weaken(h,c->successor),d),dj);
  Theorem order=apply(fact(s,"ring-reverse-cyclic-index",c->w,i,h),iIn);
  inCycle=chain(inCycle,fol_object_congruence(order,term(v->at,ctx_lift(c->w),b)));
  Theorem transport=fol_object_congruence(logic_eq_symmetry(inCycle),term(v->at,ctx_lift(inverse),b));
  Theorem inverseNode=chain(transport,cut_inverse_value(&c->step,y,yRim,false));
  Theorem current=fol_object_congruence(read,term(v->at,ctx_lift(inverse),b));
  Theorem result=chain(chain(step,current),inverseNode);
  Theorem target=cut_reverse_value(c,j,jIn);
  Theorem next=fol_object_congruence(logic_eq_symmetry(length),
    ite(eq_value(ctx_lift(unary(require_natural_successor(s),i)),b),boolean.False,ctx_lift(unary(require_natural_successor(s),i))));
  target=chain(logic_eq_symmetry(fol_object_congruence(next,term(v->at,ctx_lift(c->normalized),b))),target);
  result=chain(fol_align_conclusion(result,eq_value(term(v->at,c->node,source),y)),logic_eq_symmetry(target));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem cut_reversed_perimeter(const DiskRegion *v,Symbol rem,Symbol rset,Theorem rimBound,Theorem side,Theorem injWord,Theorem perms){
  DefinitionState *s=v->s;
  Symbol g=get_thm(side)->x,b=context.Bvar0,w=unary(v->normal,v->r),n=unary(v->len,w);
  Symbol reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),rev=unary(reverse,w),normalized=unary(v->normal,rev);
  Symbol perimeter=require_map_node_perimeter(s),G=unary(require_ring_cyclic_successor(s),v->r);
  Theorem shape=fact(s,"patch-reverse-shape",w,Y,g);
  Theorem normal=apply(list(s,"to-list-identity",rev,Y,g),logic_and_left(shape));
  Theorem normalLength=fol_object_congruence(normal,unary(v->len,b));
  Theorem reverseLength=chain(chain(normalLength,logic_and_right(shape)),list(s,"list-length-normalized",w,Y,g));
  Theorem rimEq=chain(chain(fol_object_congruence(normal,unary(v->image,b)),fact(s,"patch-reverse-range",w,Y,g)),
    fol_object_congruence(list(s,"to-list-idempotent",v->r,Y,g),unary(v->image,b)));
  Theorem rest=logic_and_right(side);
  SnipRemainderRim c={.v=v,.w=w,.n=n,.reversed=rev,.normalized=normalized,.node=unary(require_map_node(s),rem),
    .typed=list(s,"to-list-valid",v->r,Y,g),.normal=normal,.reverseLength=reverseLength,
    .carrier=logic_and_left(rest),.rimBound=rimBound,.rimEq=rimEq,.rows=logic_and_right(rest),.successor=logic_and_right(perms),
    .step=cut_permutation(s,v->rim,G,logic_and_left(perms))};
  Theorem coverLeft=fol_object_congruence(logic_eq_symmetry(rimEq),set_subset(b,ctx_lift(rset)));
  Theorem coverRight=fol_object_congruence(logic_eq_symmetry(c.carrier),set_subset(ctx_lift(unary(v->image,normalized)),b));
  Theorem cover=rewrite(rewrite(rimBound,coverLeft),coverRight);
  Theorem def=opened(perimeter,rem,rev);
  ThmBody fields=view(get_thm(def)->f,boolean.And),payload=view(fields.y,boolean.And);
  Theorem inj=cut_reverse_injective(&c,injWord);
  Theorem rows=remainder_rim_node_rows(&c,payload.y);
  Theorem result=bool_implications_conjoin(cover,bool_implications_conjoin(inj,rows));
  return fol_rewrite_reverse(fol_align_conclusion(result,get_thm(def)->f),def);
}

static Theorem cut_remainder_perimeter(const DiskRegion *v,Theorem guard){
  DefinitionState *s=v->s;Symbol g=get_thm(guard)->x,b=context.Bvar0;
  Symbol rem=term(require_map_snip_remainder(s),v->m,v->r),a=term(require_map_disk_edge_interior(s),v->m,v->r);
  Symbol rset=set_difference(v->darts,a);
  Theorem simple=logic_and_right(logic_and_right(guard)),valid=logic_and_left(guard);
  Theorem parts=apply(fact(s,"map-snip-carrier-partitions",v->data,Y,g),bool_implications_conjoin(valid,simple));
  Theorem join=logic_and_left(logic_and_right(parts));
  Theorem rimBound=truth(g,set_union_inclusion(set_difference(v->darts,v->region),v->rim,true));
  rimBound=rewrite(rimBound,fol_object_congruence(join,set_subset(ctx_lift(v->rim),b)));
  Theorem side=apply(fact(s,"map-snip-remainder-valid",v->data,Y,g),guard);
  Theorem success=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple);
  return cut_reversed_perimeter(v,rem,rset,rimBound,side,logic_and_left(success),logic_and_right(success));
}

static Theorem snip_remainder_perimeter(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-remainder-valid","map-snip-carrier-partitions","map-rlink-ring-successor",
    "patch-reverse-shape","patch-reverse-range","patch-reverse-value","ring-reverse-cyclic-index",
    "color-reverse-index-bound","ring-reverse-index-involution","permutation-inverse","permutation-closed-carrier"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","to-list-idempotent","list-length-normalized",
    "list-length-natural","list-length-valid","list-cyclic-index"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_inverse_value(X,Y);
  (void)fun_injective_values(X,X,Y);
  (void)fun_graph_injective(s,X,Y);
  FolOperator ops[]={{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_node_perimeter(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_inverse(s),0,1},{require_graph_apply(s),0,2},
    {require_function_graph(s),2,2},{require_injective_function(s),0,1},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_function_image(s),0,1},{require_ring_cyclic_successor(s),0,1},{require_color_reverse_index(s),0,2},
    {require_natural_successor(s),0,1},{require_natural(s),0,1},{require_select(s),2,2},{sets.Union2,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(cut_remainder_perimeter(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
