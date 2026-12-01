typedef struct {
  DiskRegion v;
  Symbol area,core,outside,carrier,rem;
  Theorem valid,areaBound,rimBound,nodeClosed,edgeClosed,injective,partition;
} PerimeterComplement;

static Theorem complement_partition_direction(const PerimeterComplement *p,Theorem rimDarts,bool forward){
  const DiskRegion *v=&p->v;
  Symbol g=get_thm(rimDarts)->x,all=set_union2(p->outside,v->rim),from=forward?all:p->carrier,to=forward?p->carrier:all;
  Symbol x=set_subset_witness(from,to),h=both(g,set_in(x,from)),a=set_in(x,p->area),d=set_in(x,v->darts),r=set_in(x,v->rim);
  Theorem out=set_difference_membership(x,v->darts,p->area),core=set_difference_membership(x,p->area,v->rim);
  Theorem join=set_union2_membership(x,p->outside,v->rim);
  Theorem unionRead=proof_trans(join,proof_congruence(boolean.Or,out,proof_refl(r)));
  Theorem rem=set_difference_membership(x,v->darts,p->core);
  Theorem remRead=proof_trans(rem,proof_congruence(boolean.And,proof_refl(d),proof_diagonal_congruence(boolean.Not,core)));
  Theorem source=forward?unionRead:remRead,target=forward?remRead:unionRead;
  Symbol left=get_thm(source)->f,right=get_thm(target)->f,atoms[]={d,a,r},provided=term(boolean.Impl,r,d);
  Theorem in=fol_rewrite(logic_and_right(logic_assume(h)),source);
  Theorem support=apply(truth(h,set_subset_eliminate(x,v->rim,v->darts)),logic_weaken(h,rimDarts));
  Theorem deduct=truth(h,boolean_tautology(term(boolean.Impl,both(provided,left),right),sizeof(atoms)/sizeof(*atoms),atoms));
  Theorem result=fol_rewrite_reverse(apply(deduct,bool_implications_conjoin(support,in)),target);
  return set_subset_intro(from,to,logic_curry(result));
}

static Theorem complement_partition(const PerimeterComplement *p){
  const DiskRegion *v=&p->v;
  Symbol g=get_thm(p->valid)->x,all=set_union2(p->outside,v->rim);
  Theorem rimDarts=apply(truth(g,set_subset_transitive(v->rim,p->area,v->darts)),bool_implications_conjoin(p->rimBound,p->areaBound));
  Theorem forward=complement_partition_direction(p,rimDarts,true),backward=complement_partition_direction(p,rimDarts,false);
  return fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(all,p->carrier));
}

static Theorem complement_map_build(const PerimeterComplement *p,Symbol goal){
  const DiskRegion *v=&p->v;DefinitionState *s=v->s;
  Symbol g=get_thm(p->valid)->x,b=context.Bvar0,m=v->m,d=v->darts,R=v->rim,restrictGraph=require_graph_restrict(s);
  Symbol G=unary(require_ring_cyclic_successor(s),v->r),inverse=unary(require_inverse(s),G),ctor=require_map_from_edge_node(s);
  Theorem maps=fact(s,"map-permutations",m,Y,g),finite=logic_and_left(maps),parts=logic_and_right(maps);
  Theorem edge=logic_and_left(parts),node=logic_and_left(logic_and_right(parts));
  Theorem core=apply(truth(g,set_subset_transitive(p->core,p->area,d)),bool_implications_conjoin(truth(g,set_difference_subset(p->area,R)),p->areaBound));
  Theorem restrictedN=cut_complement(s,d,v->node,p->area,finite,node,p->areaBound,p->nodeClosed);
  Theorem restrictedE=cut_complement(s,d,v->edge,p->core,finite,edge,core,p->edgeClosed);
  Theorem outside=truth(g,set_difference_subset(d,p->area)),carrier=truth(g,set_difference_subset(d,p->core));
  Theorem nodeRows=cut_restrict(s,d,v->node,p->outside,finite,node,outside,restrictedN);
  Theorem edgeRows=cut_restrict(s,d,v->edge,p->carrier,finite,edge,carrier,restrictedE);
  Theorem ring=apply(fact(s,"ring-list-cyclic-successor",v->r,Y,g),p->injective);
  Theorem backward=apply(fact(s,"permutation-inverse",R,G,g),logic_and_left(ring));
  Theorem disjoint=fol_rewrite(truth(g,set_disjoint_difference(p->area,d)),set_disjoint_symmetric(p->area,p->outside));
  Theorem separate=apply(truth(g,set_disjoint_subset(p->outside,p->area,R)),bool_implications_conjoin(disjoint,p->rimBound));
  Symbol split=term(restrictGraph,v->node,p->outside),kept=term(restrictGraph,v->edge,p->carrier),change=set_union2(split,inverse);
  Symbol records=pair(pair(p->outside,split),pair(R,inverse));
  Theorem joined=apply(fact(s,"permutation-disjoint-union",records,Y,g),bool_implications_conjoin(separate,bool_implications_conjoin(logic_and_left(nodeRows),backward)));
  Theorem perm=rewrite(logic_and_left(joined),fol_object_congruence(p->partition,term(require_permutation_on(s),b,ctx_lift(change))));
  Theorem finiteCarrier=apply(truth(g,cardinal_truth(s,"finite-subset",p->carrier,d)),bool_implications_conjoin(finite,carrier));
  Symbol raw=pair(p->carrier,pair(kept,change));
  Theorem build=apply(fact(s,"map-from-edge-node",raw,Y,g),bool_implications_conjoin(finiteCarrier,bool_implications_conjoin(logic_and_left(edgeRows),perm)));
  Theorem def=opened(require_map_perimeter_complement(s),m,pair(p->area,v->r));
  Theorem name=chain(exact(g,def),fol_align_conclusion(truth(g,eq_reflexive(unary(ctor,raw))),eq_value(get_thm(def)->f,unary(ctor,raw))));
  Theorem validity=rewrite(logic_and_left(build),fol_object_congruence(logic_eq_symmetry(name),unary(require_is_finite_map(s),b)));
  Theorem data=logic_and_right(build),tail=logic_and_right(data),fields=logic_and_right(tail);
  Theorem dEq=chain(fol_object_congruence(name,unary(require_map_darts(s),b)),logic_and_left(data));
  Theorem eEq=chain(fol_object_congruence(name,unary(require_map_edge(s),b)),logic_and_left(tail));
  Theorem nEq=chain(fol_object_congruence(name,unary(require_map_node(s),b)),logic_and_left(fields));
  Theorem paths=logic_and_right(joined);
  SnipSide side={.v=v,.carrier=p->carrier,.block=p->outside,.graphEq={eEq,nEq},.kept=logic_and_right(edgeRows),
    .blockRead=logic_and_right(nodeRows),.unionRead={logic_and_left(paths),logic_and_right(paths)},.partition=p->partition};
  Symbol all=view(view(goal,boolean.And).y,boolean.And).y;
  return bool_implications_conjoin(validity,bool_implications_conjoin(dEq,cut_side_rows(&side,all)));
}

static Theorem snip_perimeter_complement(DefinitionState *s,Symbol target,unsigned kind){
  ScratchMark mark=theory_scratch_mark();
  if(kind!=2){
    (void)four_color_finitary_fact(s,"ring-list-cyclic-successor",X,Y);
    (void)four_color_finitary_fact(s,"permutation-inverse",X,Y);
  }
  if(kind==1){
    const char *const names[]={"map-perimeter-complement-valid","patch-reverse-shape","patch-reverse-range","patch-reverse-value",
      "ring-reverse-cyclic-index","color-reverse-index-bound","ring-reverse-index-involution","permutation-closed-carrier"};
    for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
    const char *const lists[]={"to-list-valid","to-list-identity","to-list-idempotent","list-length-normalized","list-length-natural","list-length-valid","list-cyclic-index"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)fun_inverse_value(X,Y);(void)fun_injective_values(X,X,Y);(void)fun_graph_injective(s,X,Y);
  }else if(kind==0){
    const char *const names[]={"map-from-edge-node","permutation-restrict-closed","permutation-disjoint-union","permutation-closed-complement","map-permutations"};
    for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
    (void)cardinal_truth(s,"finite-subset",X,Y);
  }else (void)four_color_finitary_fact(s,"map-perimeter-complement-valid",X,Y);
  FolOperator ops[]={{require_map_perimeter_complement(s),0,2},{require_map_from_edge_node(s),0,1},{require_map_node_perimeter(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_graph_restrict(s),0,2},{require_inverse(s),0,1},{require_function_graph(s),2,2},
    {require_ring_cyclic_successor(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_is_finite_map(s),0,1},{require_select(s),2,2},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},
    {require_finite(s),0,1},{require_injective_function(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},
    {require_natural(s),0,1},{require_natural_successor(s),0,1},{require_color_reverse_index(s),0,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{sets.Disjoint,0,2},{sets.Union2,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,area=p0(Y),word=p1(Y),b=context.Bvar0;
  DiskRegion v=disk_region(s,X,word);
  Theorem input=logic_assume(g),rest=logic_and_right(input),more=logic_and_right(rest),fields=logic_and_right(more),closed=logic_and_right(fields);
  PerimeterComplement p={.v=v,.area=area,.core=set_difference(area,v.rim),.outside=set_difference(v.darts,area),
    .rem=term(require_map_perimeter_complement(s),X,pair(area,word)),.valid=logic_and_left(input),.areaBound=logic_and_left(rest),
    .rimBound=logic_and_left(more),.nodeClosed=logic_and_left(fields),.edgeClosed=logic_and_left(closed),.injective=logic_and_right(closed)};
  p.carrier=set_difference(v.darts,p.core);p.partition=complement_partition(&p);
  Theorem result;
  if(kind==1){
    Theorem rim=truth(g,set_union_inclusion(p.outside,v.rim,true));
    rim=rewrite(rim,fol_object_congruence(p.partition,set_subset(ctx_lift(v.rim),b)));
    Theorem side=apply(fact(s,"map-perimeter-complement-valid",X,pair(area,word),g),input);
    Theorem cycle=apply(fact(s,"ring-list-cyclic-successor",word,Y,g),p.injective);
    result=cut_reversed_perimeter(&v,p.rem,p.carrier,rim,side,p.injective,cycle);
  }else if(kind==2){
    Theorem side=apply(fact(s,"map-perimeter-complement-valid",X,pair(area,word),g),input);
    result=chain(logic_and_left(logic_and_right(side)),logic_eq_symmetry(p.partition));
  }else result=complement_map_build(&p,rule.y);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
