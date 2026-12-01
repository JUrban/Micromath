typedef struct {
  const DiskRegion *v;
  Symbol word,length,R,A,head,space,three,outsideGraph;
  Theorem dFinite,permutation,closed,ringBelow,ringClosed,ringOrbit,headIn,outsideClosed,fresh,split,ringFinite,outsideFinite;
  Theorem outsidePerm,outsideRows;
  Theorem perim,quasicubic;
} PerimeterCount;

static PerimeterCount snip_perimeter_count_data(const DiskRegion *v,Theorem perim,Theorem nonempty,Theorem quasi){
  DefinitionState *s=v->s;
  Symbol g=get_thm(perim)->x,b=context.Bvar0,zero=boolean.False,D=v->darts;
  Symbol w=unary(v->normal,v->r),R=v->rim,n=unary(v->len,w),A=set_difference(D,R);
  Symbol space=pair(D,v->node),head=term(v->at,w,zero),three=unary(require_successor(s),definition_symbol(s,"set.Two"));
  Theorem permutations=fact(s,"map-permutations",v->m,Y,g),finite=logic_and_left(permutations);
  Theorem perm=logic_and_left(logic_and_right(logic_and_right(permutations)));
  Theorem closed=apply(fact(s,"permutation-closed-carrier",D,v->node,g),perm);
  Theorem bounds=logic_and_left(fol_rewrite(perim,opened(require_map_node_perimeter(s),v->m,v->r)));
  Theorem headIn=list_index_range(s,w,zero,list(s,"to-list-valid",v->r,Y,g),nonempty);
  Theorem rawSize=list(s,"list-length-normalized",v->r,Y,g);
  Theorem bound=move_set(zero,nonempty,rawSize);
  Theorem law=apply(fact(s,"map-node-perimeter-orbit",v->m,v->r,g),bool_implications_conjoin(perim,bound));
  Theorem definition=exact(g,opened(require_map_node_orbit(s),v->m,head));
  Theorem equal=chain(law,definition);
  Theorem orbitClosed=apply(fact(s,"orbit-closed",space,head,g),closed);
  Theorem cast=fol_object_congruence(logic_eq_symmetry(equal),term(require_closed_under(s),b,ctx_lift(v->node)));
  Theorem ringClosed=rewrite(orbitClosed,cast);
  Theorem complement=cut_complement(s,D,v->node,R,finite,perm,bounds,ringClosed);
  Theorem split=chain(exact(g,set_union_difference(R,D)),cut_compose(bounds,set_lattice_selected(true,R,D)));
  Theorem apart=truth(g,set_disjoint_difference(R,D)),below=truth(g,set_difference_subset(D,R));
  Theorem ringFinite=apply(truth(g,cardinal_truth(s,"finite-subset",R,D)),bool_implications_conjoin(finite,bounds));
  Theorem outsideFinite=apply(truth(g,cardinal_truth(s,"finite-subset",A,D)),bool_implications_conjoin(finite,below));
  Theorem guard=bool_implications_conjoin(finite,bool_implications_conjoin(perm,bool_implications_conjoin(below,complement)));
  Theorem sub=apply(fact(s,"permutation-restrict-closed",space,A,g),guard);
  Symbol f=term(require_graph_restrict(s),v->node,A);
  Symbol before=term(v->at,ctx_lift(v->node),b),after=term(v->at,ctx_lift(f),b);
  Symbol all=quant_all_implies(set_in(b,ctx_lift(A)),eq_value(before,after));
  Symbol x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem read=apply(fol_all_eliminate(logic_weaken(h,logic_and_right(sub)),x),logic_and_right(logic_assume(h)));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(logic_eq_symmetry(read),row.y)));
  return (PerimeterCount){v,w,n,R,A,head,space,three,f,finite,perm,closed,bounds,ringClosed,equal,headIn,
    complement,apart,split,ringFinite,outsideFinite,logic_and_left(sub),rows,perim,quasi};
}

static Theorem snip_perimeter_restrict(const PerimeterCount *c,Symbol x,Theorem in,bool rim){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,A=rim?c->R:c->A,F=rim?v->node:c->outsideGraph;
  Theorem below=rim?logic_weaken(g,c->ringBelow):truth(g,set_difference_subset(v->darts,c->R));
  Theorem closes=logic_weaken(g,rim?c->ringClosed:c->outsideClosed);
  Theorem rows=rim?snip_count_identity(A,v->at,F,g):logic_weaken(g,c->outsideRows);
  Theorem small=bool_implications_conjoin(closes,bool_implications_conjoin(rows,in));
  Theorem main=bool_implications_conjoin(logic_weaken(g,c->closed),bool_implications_conjoin(below,small));
  return apply(fact(s,"orbit-closed-agreement",pair(c->space,pair(A,F)),x,g),main);
}

static Theorem snip_perimeter_class(const PerimeterCount *c,Symbol x,Theorem in){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x;
  Theorem live=move_set(x,in,logic_weaken(g,c->ringOrbit));
  Theorem equal=apply(fact(s,"orbit-equal",c->space,pair(c->head,x),g),
    bool_implications_conjoin(logic_weaken(g,c->dFinite),bool_implications_conjoin(logic_weaken(g,c->permutation),live)));
  Theorem one=snip_perimeter_restrict(c,x,in,true);
  return chain(logic_eq_symmetry(chain(equal,one)),logic_eq_symmetry(logic_weaken(g,c->ringOrbit)));
}

static Theorem snip_perimeter_one_class(const PerimeterCount *c){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->perim)->x,b=context.Bvar0,R=c->R,one=boolean.True,card=require_nat_cardinality(s);
  Symbol fam=require_orbit_family(s),family=term(fam,R,v->node),orb=require_finite_orbit(s);
  Symbol body=term(orb,ctx_lift(pair(R,v->node)),b),image=set_image(R,body),single=set_singleton(R);
  Symbol y=set_subset_witness(image,single),h=both(g,set_in(y,image)),x;
  Theorem point=snip_image_point(R,body,y,logic_and_right(logic_assume(h)),&x);
  Theorem equal=chain(logic_and_right(point),snip_perimeter_class(c,x,logic_and_left(point)));
  Theorem subset=set_subset_intro(image,single,logic_curry(fol_rewrite_reverse(equal,set_singleton_membership(y,R))));
  Theorem which=logic_eq_symmetry(snip_perimeter_class(c,c->head,c->headIn));
  Theorem present=snip_image_include(R,body,R,c->head,c->headIn,which);
  Theorem test=bool_implications_conjoin(subset,present);
  Theorem unique=apply(truth(g,proof_equation(set_singleton_upper_equal(image,R))),test);
  Theorem shape=chain(exact(g,opened(fam,R,v->node)),unique);
  Theorem finite=truth(g,cardinal_truth(s,"finite-singleton",R,Y));
  Theorem old=snip_size_value(s,single,finite);
  Theorem row=truth(g,cardinal_truth(s,"cardinality-singleton",R,Y));
  return fol_align_conclusion(chain(chain(fol_object_congruence(shape,unary(card,b)),old),row),
    eq_value(unary(card,family),one));
}

static Theorem snip_perimeter_complement_row(const PerimeterCount *c,Symbol x,Theorem in){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,op=require_map_quasicubic(s),orbit=require_map_node_orbit(s);
  Theorem shape=fol_rewrite(logic_weaken(g,c->quasicubic),opened(op,v->m,v->r));
  Theorem typed=fol_rewrite(in,set_difference_membership(x,v->darts,c->R));
  Theorem row=apply(fol_all_eliminate(shape,x),typed);
  Theorem compare=snip_perimeter_restrict(c,x,in,false);
  Theorem old=chain(exact(g,opened(orbit,v->m,x)),compare);
  Symbol card=require_nat_cardinality(s);
  return rewrite(row,fol_object_congruence(old,eq_value(unary(card,b),ctx_lift(c->three))));
}

static Theorem snip_perimeter_outside_count(const PerimeterCount *c){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->perim)->x,A=c->A,space=pair(A,c->outsideGraph);
  Theorem law=fact(s,"orbit-uniform-count",space,c->three,g);
  ThmBody guard=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And);
  Symbol all=view(guard.y,boolean.And).y,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,A));
  Theorem degree=snip_perimeter_complement_row(c,x,in);
  Theorem each=fol_all_intro(all,logic_curry(fol_align_conclusion(degree,row.y)));
  return apply(law,bool_implications_conjoin(c->outsideFinite,bool_implications_conjoin(c->outsidePerm,each)));
}

static Theorem snip_perimeter_rim_size(const PerimeterCount *c){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->perim)->x,w=c->word,n=c->length,R=c->R;
  Theorem form=fol_rewrite(c->perim,opened(require_map_node_perimeter(s),v->m,v->r));
  Theorem inject=logic_and_left(logic_and_right(form)),typed=list(s,"to-list-valid",v->r,Y,g);
  Theorem dom=logic_eq_symmetry(apply(list(s,"list-length-valid",w,Y,g),typed));
  Theorem data=bool_implications_conjoin(inject,bool_implications_conjoin(dom,truth(g,eq_reflexive(R))));
  Theorem law=cardinal_bijection_cardinality(s,n,R,w);
  FolFold raw[3];
  fol_unfold_begin(&raw[0],require_injective_function(s));fol_unfold_begin(&raw[1],require_function_domain(s));
  fol_unfold_begin(&raw[2],require_function_image(s));
  Theorem size=cut_compose(data,law);
  for(unsigned j=3;j-->0;)fol_fold_end(&raw[j]);
  Theorem nat=list(s,"list-length-natural",w,Y,g);
  Theorem fixed=apply(truth(g,cardinal_natural_value(s,n)),nat);
  return chain(logic_eq_symmetry(size),fixed);
}

static Theorem snip_perimeter_node_count(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,add=require_integer_add(s),card=require_nat_cardinality(s);
  Theorem rest=logic_and_right(given);
  PerimeterCount c=snip_perimeter_count_data(v,logic_and_left(given),logic_and_left(rest),logic_and_right(rest));
  Theorem inner=snip_perimeter_outside_count(&c);
  Theorem one=snip_perimeter_one_class(&c),rimSize=snip_perimeter_rim_size(&c);
  SnipFieldBlock first={c.R,v->node,c.ringClosed,snip_count_identity(c.R,v->at,v->node,g)};
  SnipFieldBlock second={c.A,c.outsideGraph,c.outsideClosed,c.outsideRows};
  Theorem classSum=snip_count_closed_partition(v,1,c.dFinite,c.split,c.fresh,first,second);
  Symbol out=term(require_orbit_family(s),c.A,c.outsideGraph),counts=unary(card,out);
  Theorem eq=fol_object_congruence(one,term(add,b,ctx_lift(counts)));
  Theorem node=chain(classSum,eq);

  Theorem sums=apply(truth(g,cardinal_truth(s,"finite-disjoint-union",c.R,c.A)),
    bool_implications_conjoin(c.ringFinite,bool_implications_conjoin(c.outsideFinite,c.fresh)));
  Theorem sizeMove=fol_object_congruence(logic_eq_symmetry(c.split),unary(card,b));
  Symbol join=set_union2(c.R,c.A);
  Theorem unionCard=snip_size_value(s,join,logic_and_left(sums));
  Theorem outCard=snip_size_value(s,c.A,c.outsideFinite);
  Theorem part=snip_face_count_sum(add,rimSize,chain(logic_eq_symmetry(outCard),inner));
  Theorem dart=chain(chain(chain(sizeMove,unionCard),logic_and_right(sums)),part);
  return bool_implications_conjoin(node,dart);
}

static Theorem snip_perimeter_node_count_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-node-perimeter-orbit","map-permutations","permutation-closed-carrier","permutation-restrict-closed",
    "permutation-closed-complement","orbit-closed","orbit-uniform-count","orbit-equal","orbit-closed-agreement",
    "orbit-closed-block-count","map-closed-carrier"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const counts[]={"finite-subset","finite-singleton","finite-cardinality","cardinality-singleton","finite-disjoint-union"};
  for(unsigned i=0;i<sizeof(counts)/sizeof(*counts);++i)(void)cardinal_truth(s,counts[i],X,Y);
  (void)cardinal_bijection_cardinality(s,X,Y,X);(void)cardinal_natural_value(s,X);
  const char *const lists[]={"list-length-valid","list-length-normalized","list-length-natural","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_node_perimeter(s),0,2},{require_map_quasicubic(s),0,2},{require_map_node_orbit(s),0,2},
    {require_finite(s),0,1},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},{require_map_closed(s),0,2},
    {require_graph_apply(s),0,2},{require_graph_restrict(s),0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_list_length(s),0,1},{require_natural(s),0,1},{require_function_image(s),0,1},
    {require_injective_function(s),0,1},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},
    {require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_integer_add(s),0,2},{require_integer_mul(s),0,2},
    {require_select(s),2,2},{sets.Image,2,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_perimeter_node_count(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
