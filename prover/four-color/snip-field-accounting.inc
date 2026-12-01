typedef struct {
  const DiskRegion *v;
  DiskRegion disk,rem;
  Symbol N,A,J,B,G,I;
  Theorem guard,simple,mapFinite,sideRows[2],sideCarrier[2],rimBound[2],closedA,closedN;
  Theorem diskJoin,remJoin,apartA,apartB,belowA,belowN,ringPerm,ringFinite,ringClosed[2];
} SnipFieldCount;

typedef enum { SNIP_FIELD_KEPT, SNIP_FIELD_INTERIOR, SNIP_FIELD_SEAM } SnipFieldChange;

typedef struct {
  Symbol area,graph;
  Theorem closed,rows;
} SnipFieldBlock;

static Theorem snip_count_rows(const SnipFieldCount *c,bool remainder,SnipFieldChange change){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->guard)->x,b=context.Bvar0;
  const DiskRegion *map=remainder?&c->rem:&c->disk;
  Symbol side=remainder?c->J:c->N,old,fresh,area;
  if(change==SNIP_FIELD_KEPT){
    area=side;old=remainder?v->edge:v->node;fresh=remainder?map->edge:map->node;
  }else if(change==SNIP_FIELD_INTERIOR){
    area=remainder?c->B:c->A;old=remainder?v->node:v->edge;fresh=remainder?map->node:map->edge;
  }else{
    area=v->rim;old=remainder?map->node:map->edge;fresh=remainder?c->I:c->G;
  }
  Symbol all=quant_all_implies(set_in(b,ctx_lift(area)),eq_value(term(v->at,ctx_lift(old),b),term(v->at,ctx_lift(fresh),b)));
  Symbol x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,area)),live,away=0;
  if(change==SNIP_FIELD_INTERIOR){
    if(remainder){
      Theorem subset=truth(h,set_union_inclusion(c->B,v->rim,false));
      subset=rewrite(subset,fol_object_congruence(logic_weaken(h,c->remJoin),set_subset(ctx_lift(c->B),b)));
      live=disk_bounded_member(x,c->B,side,subset,in);
      away=set_disjoint_member(c->B,v->rim,x,logic_weaken(h,c->apartB),in);
    }else{
      Theorem parts=fol_rewrite(in,disk_edge_member(v,x));
      live=logic_and_left(parts);
      away=logic_and_right(parts);
    }
  }else if(change==SNIP_FIELD_SEAM)live=disk_bounded_member(x,v->rim,side,c->rimBound[remainder],in);
  else live=in;
  Theorem data=apply(fol_all_eliminate(logic_weaken(h,c->sideRows[remainder]),x),live);
  Theorem value;
  if(change==SNIP_FIELD_KEPT)value=logic_eq_symmetry(logic_and_left(data));
  else if(change==SNIP_FIELD_INTERIOR)value=logic_eq_symmetry(apply(logic_and_right(logic_and_right(data)),away));
  else value=apply(logic_and_left(logic_and_right(data)),in);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(value,row.y)));
}

static Theorem snip_count_identity(Symbol area,Symbol at,Symbol f,Symbol g){
  Symbol b=context.Bvar0,z=term(at,ctx_lift(f),b),all=quant_all_implies(set_in(b,ctx_lift(area)),eq_value(z,z));
  Symbol x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem same=truth(both(g,row.x),eq_reflexive(term(at,f,x)));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(same,row.y)));
}

static Theorem snip_count_match_closed(const DiskRegion *v,Symbol block,Symbol f,Symbol h,Theorem source,Theorem rows,bool inverse){
  Symbol g=get_thm(source)->x;
  OrbitAgreement agreement={v,block,f,h,rows};
  return orbit_agreement_closed(&agreement,block,truth(g,set_subset_reflexive(block)),source,inverse);
}

static Theorem snip_count_closed_partition(const DiskRegion *p,unsigned field,Theorem finite,Theorem joined,Theorem separated,
                                           SnipFieldBlock left,SnipFieldBlock right){
  DefinitionState *s=p->s;Symbol g=get_thm(finite)->x,f=field?p->node:p->edge;
  Theorem close=fol_rewrite(fact(s,"map-closed-carrier",p->m,Y,g),opened(require_map_closed(s),p->m,p->darts));
  Theorem old=field?logic_and_left(logic_and_right(close)):logic_and_left(close);
  Theorem a=bool_implications_conjoin(left.closed,left.rows),b=bool_implications_conjoin(right.closed,right.rows);
  Theorem blocks=bool_implications_conjoin(a,b);
  Theorem parts=bool_implications_conjoin(joined,bool_implications_conjoin(separated,blocks));
  Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(old,parts));
  Symbol newer=pair(pair(left.area,left.graph),pair(right.area,right.graph));
  return apply(fact(s,"orbit-closed-block-count",pair(p->darts,f),newer,g),input);
}

static Theorem snip_rim_class_count(const SnipFieldCount *c,Theorem nonempty,bool inverse){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(nonempty)->x,b=context.Bvar0,zero=boolean.False,one=boolean.True;
  Symbol w=unary(v->normal,v->r),z=term(v->at,w,zero),R=v->rim,single=set_singleton(R);
  Symbol family=require_orbit_family(s),orbit=require_finite_orbit(s),body=term(orbit,ctx_lift(pair(R,c->G)),b);
  Symbol image=set_image(R,body),f=term(family,R,c->G),nc=require_nat_cardinality(s);
  Theorem zR=list_index_range(s,w,zero,list(s,"to-list-valid",v->r,Y,g),nonempty);
  Symbol a=set_subset_witness(image,single),h=both(g,set_in(a,image)),x;
  Theorem witness=snip_image_point(R,body,a,logic_and_right(logic_assume(h)),&x);
  Theorem span=apply(fact(s,"map-rlink-ring-successor-orbit",v->data,x,h),
    bool_implications_conjoin(logic_weaken(h,c->simple),logic_and_left(witness)));
  Theorem end=chain(logic_and_right(witness),span);
  Theorem singleton=fol_rewrite_reverse(end,set_singleton_membership(a,R));
  Theorem forward=set_subset_intro(image,single,logic_curry(singleton));
  Symbol a0=set_subset_witness(single,image),k=both(g,set_in(a0,single));
  Theorem goal=fol_rewrite(logic_and_right(logic_assume(k)),set_singleton_membership(a0,R));
  Theorem start=apply(fact(s,"map-rlink-ring-successor-orbit",v->data,z,k),
    bool_implications_conjoin(logic_weaken(k,c->simple),logic_weaken(k,zR)));
  Theorem entry=snip_image_include(R,body,a0,z,logic_weaken(k,zR),chain(goal,logic_eq_symmetry(start)));
  Theorem back=set_subset_intro(single,image,logic_curry(entry));
  Theorem shape=fol_rewrite(bool_implications_conjoin(forward,back),set_extensionality(image,single));
  Theorem eq=chain(exact(g,opened(family,R,c->G)),shape);
  if(inverse){
    Theorem compare=apply(fact(s,"orbit-family-inverse",pair(R,c->G),Y,g),bool_implications_conjoin(c->ringFinite,c->ringPerm));
    eq=chain(fol_align_conclusion(compare,eq_value(term(family,R,c->I),f)),eq);
  }
  Theorem move=fol_object_congruence(eq,unary(nc,b));
  Theorem finite=truth(g,cardinal_truth(s,"finite-singleton",R,Y));
  Theorem count=apply(truth(g,cardinal_truth(s,"finite-cardinality",single,Y)),finite);
  Theorem value=truth(g,cardinal_truth(s,"cardinality-singleton",R,Y));
  value=fol_align_conclusion(value,eq_value(unary(require_cardinality(s),single),one));
  return chain(chain(move,count),value);
}

static SnipFieldCount snip_field_count_data(const DiskRegion *v,Theorem guard){
  DefinitionState *s=v->s;
  Symbol g=get_thm(guard)->x,b=context.Bvar0,D=v->darts,N=v->region,R=v->rim;
  Symbol A=term(require_map_disk_edge_interior(s),v->m,v->r),J=set_difference(D,A),B=set_difference(D,N);
  Symbol G=unary(require_ring_cyclic_successor(s),v->r),I=unary(require_inverse(s),G);
  Theorem valid=logic_and_left(guard),simple=logic_and_right(logic_and_right(guard));
  Theorem all=apply(fact(s,"map-snip-carrier-partitions",v->data,Y,g),bool_implications_conjoin(valid,simple));
  Theorem rest=logic_and_right(all),apart=logic_and_right(rest),join=logic_and_left(rest);
  Theorem rim=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem node=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(valid,rim));
  Theorem rimRem=rewrite(truth(g,set_union_inclusion(B,R,true)),fol_object_congruence(join,set_subset(ctx_lift(R),b)));
  Theorem edge=apply(fact(s,"map-disk-edge-closed",v->data,Y,g),guard);
  Theorem aBelow=rewrite(truth(g,set_difference_subset(N,R)),fol_object_congruence(
    exact(g,proof_symm(opened(require_map_disk_edge_interior(s),v->m,v->r))),set_subset(b,ctx_lift(N))));
  Theorem nodeBelow=disk_region_subset(v,g);
  Theorem ring=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple);
  Theorem ringPerm=logic_and_left(logic_and_right(ring));
  Theorem iPerm=apply(fact(s,"permutation-inverse",R,G,g),ringPerm);
  Theorem onRim=apply(fact(s,"permutation-closed-carrier",R,G,g),ringPerm);
  Theorem invRim=apply(fact(s,"permutation-closed-carrier",R,I,g),iPerm);
  Theorem disk=logic_and_right(apply(fact(s,"map-snip-disk-valid",v->data,Y,g),guard));
  Theorem rem=logic_and_right(apply(fact(s,"map-snip-remainder-valid",v->data,Y,g),guard));
  DiskRegion d=disk_region(s,term(require_map_snip_disk(s),v->m,v->r),v->r);
  DiskRegion r=disk_region(s,term(require_map_snip_remainder(s),v->m,v->r),v->r);
  Theorem finite=logic_and_left(fact(s,"map-permutations",v->m,Y,g));
  Theorem finiteRim=apply(truth(g,cardinal_truth(s,"finite-subset",R,D)),bool_implications_conjoin(finite,rim));
  return (SnipFieldCount){.v=v,.disk=d,.rem=r,.N=N,.A=A,.J=J,.B=B,.G=G,.I=I,.guard=guard,.simple=simple,
    .mapFinite=finite,.sideRows={logic_and_right(disk),logic_and_right(rem)},
    .sideCarrier={logic_and_left(disk),logic_and_left(rem)},.rimBound={logic_and_left(node),rimRem},
    .closedA=edge,.closedN=logic_and_left(logic_and_right(node)),.diskJoin=logic_and_left(all),.remJoin=join,
    .apartA=logic_and_left(apart),.apartB=logic_and_right(apart),.belowA=cut_subset_chain(A,N,D,aBelow,nodeBelow),
    .belowN=nodeBelow,.ringPerm=ringPerm,.ringFinite=finiteRim,.ringClosed={onRim,invRim}};
}

static Theorem snip_edge_node_count(const SnipFieldCount *c,Theorem nonempty,bool node){
  const DiskRegion *v=c->v,*side=node?&c->rem:&c->disk,*keep=node?&c->disk:&c->rem;
  DefinitionState *s=v->s;Symbol g=get_thm(c->guard)->x,b=context.Bvar0,D=v->darts;
  Symbol add=require_integer_add(s),card=require_nat_cardinality(s),family=require_orbit_family(s),one=boolean.True;
  Symbol old=node?v->node:v->edge,modified=node?side->node:side->edge,kept=node?keep->node:keep->edge;
  Symbol replaced=node?c->B:c->A,retained=node?c->N:c->J,ring=node?c->I:c->G,ambientBlock=node?c->N:c->A;
  Theorem per=logic_and_right(fact(s,"map-permutations",v->m,Y,g));
  Theorem permutation=node?logic_and_left(logic_and_right(per)):logic_and_left(per);
  Theorem seed=node?c->closedN:c->closedA,below=node?c->belowN:c->belowA;
  Theorem complement=cut_complement(s,D,old,ambientBlock,c->mapFinite,permutation,below,seed);
  Theorem keepRead=snip_count_rows(c,!node,SNIP_FIELD_KEPT),innerRead=snip_count_rows(c,node,SNIP_FIELD_INTERIOR);
  Theorem seamRead=snip_count_rows(c,node,SNIP_FIELD_SEAM);
  SnipFieldBlock retain={retained,kept,node?seed:complement,keepRead};
  SnipFieldBlock interior={replaced,modified,node?complement:seed,innerRead};
  Theorem part=chain(exact(g,set_union_difference(ambientBlock,D)),cut_compose(below,set_lattice_selected(true,ambientBlock,D)));
  Theorem apart=truth(g,set_disjoint_difference(ambientBlock,D));
  Theorem ambient=snip_count_closed_partition(v,node,c->mapFinite,part,apart,node?retain:interior,node?interior:retain);
  Theorem keepCarrier=c->sideCarrier[!node];
  Theorem moveKeep=fol_object_congruence(logic_eq_symmetry(keepCarrier),unary(card,term(family,b,ctx_lift(kept))));
  Theorem fixed=truth(g,eq_reflexive(unary(card,term(family,replaced,modified))));
  ambient=chain(ambient,node?snip_face_count_sum(add,moveKeep,fixed):snip_face_count_sum(add,fixed,moveKeep));

  Theorem modifiedClosed=snip_count_match_closed(v,replaced,old,modified,interior.closed,innerRead,false);
  Theorem boundaryClosed=snip_count_match_closed(v,v->rim,modified,ring,c->ringClosed[node],seamRead,true);
  Theorem ref=snip_count_identity(replaced,v->at,modified,g);
  SnipFieldBlock block={replaced,modified,modifiedClosed,ref},seam={v->rim,ring,boundaryClosed,seamRead};
  Theorem cutJoin=chain(node?c->remJoin:c->diskJoin,logic_eq_symmetry(c->sideCarrier[node]));
  Theorem finite=logic_and_left(fact(s,"map-permutations",side->m,Y,g));
  Theorem cut=snip_count_closed_partition(side,node,finite,cutJoin,node?c->apartB:c->apartA,block,seam);
  Theorem count=snip_rim_class_count(c,nonempty,node);
  cut=chain(cut,snip_face_count_sum(add,fixed,count));

  Symbol unchanged=unary(card,term(family,keep->darts,kept)),middle=unary(card,term(family,replaced,modified));
  Theorem known=truth(g,eq_reflexive(unchanged));
  Theorem sum=node?snip_face_count_sum(add,known,cut):snip_face_count_sum(add,cut,known);
  Theorem rearrange;
  if(node)rearrange=exact(g,proof_symm(integer_equation(s,"int-add-assoc",pair(unchanged,middle),one)));
  else{
    Theorem assoc=exact(g,integer_equation(s,"int-add-assoc",pair(middle,one),unchanged));
    Theorem comm=exact(g,integer_equation(s,"int-add-comm",one,unchanged));
    Theorem inside=fol_object_congruence(comm,term(add,ctx_lift(middle),b));
    Theorem finish=exact(g,proof_symm(integer_equation(s,"int-add-assoc",pair(middle,unchanged),one)));
    rearrange=chain(chain(assoc,inside),finish);
  }
  Theorem target=fol_object_congruence(logic_eq_symmetry(ambient),term(add,b,ctx_lift(one)));
  return chain(chain(sum,rearrange),target);
}

static Theorem snip_field_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-valid","map-snip-remainder-valid","map-snip-carrier-partitions",
    "map-disk-node-closed","map-disk-edge-closed","map-permutations","map-closed-carrier","permutation-inverse",
    "permutation-closed-carrier","permutation-closed-complement","map-rlink-ring-successor",
    "map-rlink-ring-successor-orbit","orbit-family-inverse","orbit-closed-block-count"};
  for(unsigned k=0;k<sizeof(laws)/sizeof(*laws);++k)(void)four_color_finitary_fact(s,laws[k],X,Y);
  const char *const counts[]={"finite-singleton","cardinality-singleton","finite-cardinality","finite-subset"};
  for(unsigned k=0;k<sizeof(counts)/sizeof(*counts);++k)(void)cardinal_truth(s,counts[k],X,Y);
  const char *const lists[]={"to-list-valid","list-length-valid"};
  for(unsigned k=0;k<sizeof(lists)/sizeof(*lists);++k)(void)list_truth(s,lists[k],X,Y);
  (void)integer_equation(s,"int-add-assoc",pair(X,Y),Y);
  (void)integer_equation(s,"int-add-comm",X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},{require_inverse(s),0,1},
    {require_ring_cyclic_successor(s),0,1},{require_orbit_family(s),0,2},{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},
    {require_map_closed(s),0,2},{require_permutation_on(s),0,2},{require_finite(s),0,1},{require_nat_cardinality(s),0,1},
    {require_cardinality(s),0,1},{require_integer_add(s),0,2},{require_select(s),2,2},{sets.Image,2,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x),rest=logic_and_right(given),more=logic_and_right(rest);
  Theorem guard=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),logic_and_left(more)));
  SnipFieldCount c=snip_field_count_data(&v,guard);
  Theorem edge=snip_edge_node_count(&c,logic_and_right(more),false);
  Theorem node=snip_edge_node_count(&c,logic_and_right(more),true);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(edge,node),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
