typedef struct {
  const SnipFieldCount *cut;
  const DiskRegion *map;
  Symbol root,component;
  Theorem valid,rootD,rootAmbient,below,rim,closed;
} SnipComponent;

static SnipComponent snip_boundary_component(const SnipFieldCount *c,Theorem nonempty,bool remainder){
  const DiskRegion *v=c->v,*map=remainder?&c->rem:&c->disk;
  DefinitionState *s=v->s;Symbol g=get_thm(nonempty)->x,b=context.Bvar0,w=unary(v->normal,v->r);
  Symbol z=term(v->at,w,boolean.False),C=term(require_map_component(s),map->m,z);
  Theorem on=list_index_range(s,w,boolean.False,list(s,"to-list-valid",v->r,Y,g),nonempty);
  Symbol carrier=remainder?c->J:c->N;
  Theorem in=disk_bounded_member(z,v->rim,carrier,c->rimBound[remainder],on);
  Theorem side=move_set(z,in,logic_eq_symmetry(c->sideCarrier[remainder]));
  Theorem tail=logic_and_right(c->guard),rest=logic_and_right(tail);
  Theorem proof=bool_implications_conjoin(logic_and_left(c->guard),bool_implications_conjoin(logic_and_left(tail),
    bool_implications_conjoin(rest,on)));
  Theorem values=apply(fact(s,"map-snip-boundary-orbits",v->data,z,g),proof);
  Theorem edgeNode=remainder?logic_and_right(values):logic_and_left(values);
  Theorem members=apply(fact(s,"map-orbits-in-component",map->m,z,g),side);
  Theorem source=remainder?logic_and_left(logic_and_right(members)):logic_and_left(members);
  Theorem rimIn=rewrite(source,fol_object_congruence(edgeNode,set_subset(b,ctx_lift(C))));
  Theorem rD=logic_and_left(fol_rewrite(c->simple,opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem old=disk_bounded_member(z,v->rim,v->darts,rD,on);
  const char *law=remainder?"map-snip-remainder-valid":"map-snip-disk-valid";
  Theorem valid=logic_and_left(apply(fact(s,law,v->data,Y,g),c->guard));
  Theorem below=fact(s,"component-subset",map->m,z,g),closed=fact(s,"component-closed",map->m,z,g);
  return (SnipComponent){c,map,z,C,valid,side,old,below,rimIn,closed};
}

static Theorem snip_component_inverse_node(const SnipComponent *c,const CutPermutation *node,Symbol x,Symbol y,Theorem xIn,
                                            Theorem yD,Theorem equation,Theorem closed){
  const DiskRegion *v=c->cut->v;
  Theorem value=snip_closed_value(v,c->component,node->inv,x,closed,xIn);
  Theorem convert=fol_object_congruence(logic_eq_symmetry(equation),term(v->at,ctx_lift(node->inv),context.Bvar0));
  return move_point(c->component,value,chain(convert,cut_inverse_value(node,y,yD,false)));
}

static Theorem snip_disk_component_step(const SnipComponent *c,const CutPermutation *node,Theorem inverse,Theorem face,
                                       Symbol x,Symbol y,Theorem in,Theorem yAmbient,Theorem link){
  const DiskRegion *v=c->cut->v,*d=c->map;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,z=pair(x,y),diskOp=require_map_disk_link(s);
  Theorem data=snip_disk_link_parts(v,x,y,link);
  Theorem form=opened(diskOp,v->data,z);
  Theorem actual=fol_rewrite_reverse(fol_align_conclusion(data,get_thm(form)->f),form);
  Theorem xD=disk_bounded_member(x,c->component,d->darts,c->below,in);
  Theorem xDisk=move_set(x,xD,logic_weaken(g,c->cut->sideCarrier[0]));
  Theorem inN=apply(fact(s,"map-disk-step",v->data,z,g),
    bool_implications_conjoin(xDisk,bool_implications_conjoin(yAmbient,actual)));
  Theorem ySide=move_set(y,inN,logic_eq_symmetry(logic_weaken(g,c->cut->sideCarrier[0])));
  Theorem clink=fol_rewrite(logic_and_right(data),opened(require_map_clink(s),v->m,z));
  ThmBody arms=view(get_thm(clink)->y,boolean.Or);
  Symbol left=both(g,arms.x),right=both(g,arms.y);
  Theorem fields=apply(fol_all_eliminate(logic_weaken(left,c->cut->sideRows[0]),y),logic_weaken(left,inN));
  Theorem nr=chain(logic_and_left(fields),logic_and_right(logic_assume(left)));
  Theorem a=snip_component_inverse_node(c,node,x,y,logic_weaken(left,in),logic_weaken(left,ySide),nr,inverse);

  Theorem base=logic_weaken(right,c->cut->guard),rest=logic_and_right(base);
  Theorem guard=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_right(rest),logic_weaken(right,xDisk))));
  Theorem row=apply(fact(s,"map-snip-disk-face-transport",v->data,x,right),guard);
  Theorem value=apply(logic_and_right(row),logic_weaken(right,logic_and_left(data)));
  Theorem step=snip_closed_value(v,c->component,d->face,x,face,logic_weaken(right,in));
  Theorem b=move_point(c->component,step,chain(value,logic_and_right(logic_assume(right))));
  return logic_or_cases(clink,a,b);
}

static Theorem snip_disk_component_path_rows(const SnipComponent *c,const CutPermutation *node,Theorem inverse,Theorem face,
                                             Symbol all,Symbol wordRange,Theorem covered){
  const DiskRegion *v=c->cut->v;
  Symbol g=get_thm(covered)->x,z=fol_witness(all,false),x=p0(z),y=p1(z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),step=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x);
  Theorem args=logic_extract(k,row.x),more=logic_and_right(args);
  Theorem yD=disk_bounded_member(y,wordRange,v->darts,covered,logic_and_left(more));
  Theorem result=snip_disk_component_step(c,node,inverse,face,x,y,logic_and_right(more),yD,logic_and_right(logic_assume(k)));
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,step.y))));
}

static Theorem snip_disk_component_witness(const SnipComponent *c,const CutPermutation *node,Theorem inverse,Theorem face,
                                          Symbol x,Theorem member){
  const DiskRegion *v=c->cut->v;DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,b=context.Bvar0,zero=boolean.False;
  Theorem info=fol_rewrite(member,disk_membership(v,x)),exists=logic_and_right(info);
  Symbol args=fol_witness(get_thm(exists)->y,true),anchor=p0(args),tail=p1(args);
  Symbol seed=term(v->at,v->inverse,anchor),word=term(v->cons,seed,tail),normal=unary(v->normal,word);
  Symbol range=unary(v->image,normal);
  Theorem found=fol_exists_eliminate(exists),on=logic_and_left(found),data=logic_and_right(found),last=logic_and_right(data);
  Theorem typed=list(s,"list-cons-valid",seed,tail,g),normalEq=apply(list(s,"to-list-identity",word,Y,g),typed);
  Theorem raw=fol_object_congruence(logic_eq_symmetry(normalEq),unary(v->image,b));
  Theorem covered=rewrite(logic_and_left(data),fol_object_congruence(raw,set_subset(b,ctx_lift(v->darts))));
  Theorem valid=logic_weaken(g,logic_and_left(c->cut->guard));
  Theorem rim=logic_and_left(fol_rewrite(logic_weaken(g,c->cut->simple),opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem aD=disk_bounded_member(anchor,v->rim,v->darts,rim,on);
  Theorem aC=disk_bounded_member(anchor,v->rim,c->component,c->rim,on);
  Theorem seeded=apply(fact(s,"map-disk-seed",v->data,anchor,g),bool_implications_conjoin(valid,bool_implications_conjoin(on,aD)));
  Theorem values=apply(fol_all_eliminate(logic_weaken(g,c->cut->sideRows[0]),seed),seeded);
  Theorem backward=chain(logic_and_left(values),disk_inverse_return(v,anchor,valid,aD));
  Theorem seedD=move_set(seed,seeded,logic_eq_symmetry(logic_weaken(g,c->cut->sideCarrier[0])));
  Theorem start=snip_component_inverse_node(c,node,anchor,seed,aC,seedD,backward,inverse);
  Theorem head=chain(cut_graph_agreement(v,zero,normalEq),list(s,"list-cons-head",seed,tail,g));
  Theorem root=move_point(c->component,start,logic_eq_symmetry(head));
  Theorem closure=list(s,"list-path-closed-range",pair(word,c->component),v->predicate,g);
  ThmBody needed=view(view(get_thm(closure)->y,boolean.Impl).x,boolean.And);
  Symbol rows=view(needed.y,boolean.And).y;
  Theorem follow=snip_disk_component_path_rows(c,node,inverse,face,rows,range,covered);
  Theorem through=apply(closure,bool_implications_conjoin(logic_and_left(last),bool_implications_conjoin(root,follow)));
  Theorem len=list(s,"list-cons-length",seed,tail,g),nonemptyProof=truth(g,proof_symm(four_color_zero_successor_member(s,unary(v->len,tail))));
  Theorem nonempty=move_set(zero,nonemptyProof,logic_eq_symmetry(len));
  Theorem hasLast=apply(list(s,"list-last-or-member",word,zero,g),set_member_nonempty(unary(v->len,word),zero,nonempty));
  Theorem endpoint=move_point(range,hasLast,logic_and_right(last));
  return disk_bounded_member(x,range,c->component,through,endpoint);
}

static Theorem snip_disk_component_cover(const SnipComponent *c){
  const DiskRegion *d=c->map;DefinitionState *s=d->s;
  Symbol g=get_thm(c->valid)->x,x=set_subset_witness(d->darts,c->component),h=both(g,set_in(x,d->darts));
  Theorem close=apply(fact(s,"map-clink-closure",d->m,c->component,g),bool_implications_conjoin(c->valid,c->below));
  Theorem fields=rewrite(c->closed,close);
  Theorem N=logic_and_left(logic_and_right(logic_and_right(fact(s,"map-permutations",d->m,Y,g))));
  CutPermutation node=cut_permutation(s,d->darts,d->node,N);
  Theorem live=logic_and_right(logic_assume(h));
  Theorem in=move_set(x,live,logic_weaken(h,c->cut->sideCarrier[0]));
  Theorem bounded=snip_disk_component_witness(c,&node,logic_and_left(fields),logic_and_right(fields),x,in);
  return set_subset_intro(d->darts,c->component,logic_curry(bounded));
}

typedef struct {
  const DiskRegion *ambient,*rem;
  Symbol root,component;
  Theorem ambientValid,rootD,rootAmbient,below,rim,closed,sideBelow,carrierEq,rows;
} RemainderComponentTransport;

static Theorem snip_remainder_lift_closed(const RemainderComponentTransport *c,Symbol area,Theorem closed,Theorem below,unsigned field){
  const DiskRegion *v=c->ambient,*rem=c->rem;DefinitionState *s=v->s;
  Symbol g=get_thm(closed)->x,old=field?v->node:v->edge,f=field?rem->node:rem->edge;
  Symbol op=require_closed_under(s);
  Theorem def=opened(op,area,old);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),h=both(g,set_in(x,area));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem remIn=disk_bounded_member(x,area,rem->darts,below,in);
  Theorem retained=move_set(x,remIn,logic_weaken(h,c->carrierEq));
  Theorem fields=apply(fol_all_eliminate(logic_weaken(h,c->rows),x),retained);
  Theorem value;
  if(field){
    Symbol test=set_in(x,v->rim),k=both(h,test);
    Theorem contradict=disk_bounded_member(x,v->rim,c->component,c->rim,logic_and_right(logic_assume(k)));
    Theorem absent=logic_and_right(fol_rewrite(logic_weaken(k,in),set_difference_membership(x,rem->darts,c->component)));
    Theorem off=interval_nonmembership(test,contradict,absent);
    value=apply(logic_and_right(logic_and_right(fields)),off);
  }else value=logic_and_left(fields);
  Theorem next=snip_closed_value(v,area,f,x,closed,in);
  Theorem oldIn=move_point(area,next,value);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(oldIn)),def);
}

static Theorem snip_remainder_component_cover(const RemainderComponentTransport *c,Theorem connected){
  const DiskRegion *v=c->ambient,*rem=c->rem;DefinitionState *s=v->s;
  Symbol g=get_thm(connected)->x,area=set_difference(rem->darts,c->component);
  Theorem below=truth(g,set_difference_subset(rem->darts,c->component));
  Theorem law=apply(fact(s,"component-closed-complement",rem->m,c->component,g),
    bool_implications_conjoin(c->below,c->closed));
  Theorem closed=fol_rewrite(law,opened(require_map_closed(s),rem->m,area)),tail=logic_and_right(closed);
  Theorem u=snip_remainder_lift_closed(c,area,logic_and_left(closed),below,0);
  Theorem w=snip_remainder_lift_closed(c,area,logic_and_left(tail),below,1);
  Theorem sideBelow=c->sideBelow;
  Theorem ambientBelow=cut_subset_chain(area,rem->darts,v->darts,below,sideBelow);
  Theorem input=bool_implications_conjoin(c->ambientValid,bool_implications_conjoin(ambientBelow,bool_implications_conjoin(u,w)));
  Theorem old=apply(fact(s,"map-closed-edge-node",v->m,area,g),input);
  Symbol x=set_subset_witness(rem->darts,c->component),h=both(g,set_in(x,rem->darts)),t=set_in(x,c->component);
  Symbol yes=both(h,t),no=both(h,neg(t));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem xD=disk_bounded_member(x,rem->darts,v->darts,sideBelow,logic_weaken(no,in));
  Theorem xArea=snip_difference_member(x,rem->darts,c->component,logic_weaken(no,in),logic_and_right(logic_assume(no)));
  Theorem whole=apply(fact(s,"map-connected-component",v->m,x,no),bool_implications_conjoin(logic_weaken(no,connected),xD));
  Theorem cover=apply(fact(s,"component-least",v->m,pair(x,area),no),bool_implications_conjoin(logic_weaken(no,ambientBelow),
    bool_implications_conjoin(xArea,logic_weaken(no,old))));
  Symbol start=term(require_map_component(s),v->m,x),z=c->root;
  Theorem zComp=move_set(z,logic_weaken(no,c->rootAmbient),logic_eq_symmetry(whole));
  Theorem zBad=disk_bounded_member(z,start,area,cover,zComp);
  Theorem zNot=logic_and_right(fol_rewrite(zBad,set_difference_membership(z,rem->darts,c->component)));
  Theorem zC=apply(fact(s,"component-self",rem->m,z,no),logic_weaken(no,c->rootD));
  Theorem impossible=logic_contradiction(zC,zNot,t);
  Theorem cases=logic_or_cases(truth(h,proof_symm(bool_or_complement(t))),logic_and_right(logic_assume(yes)),impossible);
  return set_subset_intro(rem->darts,c->component,logic_curry(cases));
}

static Theorem snip_cut_remainder_cover(const SnipComponent *c,Theorem connected){
  const SnipFieldCount *q=c->cut;const DiskRegion *v=q->v;
  Symbol g=get_thm(connected)->x,b=context.Bvar0;
  Theorem rest=truth(g,set_difference_subset(v->darts,q->A));
  Theorem sideBelow=rewrite(rest,fol_object_congruence(logic_eq_symmetry(q->sideCarrier[1]),set_subset(b,ctx_lift(v->darts))));
  RemainderComponentTransport data={.ambient=v,.rem=c->map,.root=c->root,.component=c->component,
    .ambientValid=logic_and_left(q->guard),.rootD=c->rootD,.rootAmbient=c->rootAmbient,.below=c->below,.rim=c->rim,
    .closed=c->closed,.sideBelow=sideBelow,.carrierEq=q->sideCarrier[1],.rows=q->sideRows[1]};
  return snip_remainder_component_cover(&data,connected);
}

static Theorem snip_side_component_theorem(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool remainder=!strcmp(name,"map-snip-remainder-component");
  const char *const laws[]={"map-snip-boundary-orbits","map-orbits-in-component","map-snip-disk-valid","map-snip-remainder-valid",
    "map-snip-carrier-partitions","map-disk-node-closed","map-disk-edge-closed","map-permutations","permutation-inverse",
    "permutation-closed-carrier","map-rlink-ring-successor","component-subset","component-closed","component-family-singleton"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)cardinal_truth(s,"finite-subset",X,Y);
  (void)list_truth(s,"to-list-valid",X,Y);
  (void)list_truth(s,"list-length-valid",X,Y);
  if(remainder){
    const char *const extra[]={"component-closed-complement","map-closed-edge-node","map-connected-component","component-least","component-self"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
  }else{
    const char *const extra[]={"map-disk-seed","map-disk-step","map-clink-closure","map-snip-disk-face-transport","map-rotation-products",
      "map-node-inverse-normalized"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
    const char *const lists[]={"list-path-closed-range","list-cons-valid","list-cons-head","list-cons-length","to-list-identity","list-last-or-member"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)fun_inverse_value(X,Y);
  }
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_node(s),0,1},{require_inverse(s),0,1},
    {require_finite(s),0,1},{require_permutation_on(s),0,2},{require_injective_function(s),0,1},{require_closed_under(s),0,2},
    {require_map_closed(s),0,2},{require_map_component(s),0,2},{require_map_components(s),0,1},{require_map_connected(s),0,1},
    {require_ring_cyclic_successor(s),0,1},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_list_length(s),0,1},{require_is_list(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},
    {require_map_disk_link(s),0,2},{require_map_clink(s),0,2},{require_list_path(s),2,2},{require_list_last_or(s),0,2},
    {require_list_cons(s),0,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x),parts=logic_and_right(given),tail=logic_and_right(parts);
  Theorem guard=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(parts),logic_and_left(tail)));
  Theorem extra=logic_and_right(tail),nonempty=remainder?logic_and_left(extra):extra;
  SnipFieldCount count=snip_field_count_data(&v,guard);
  SnipComponent component=snip_boundary_component(&count,nonempty,remainder);
  Theorem full=remainder?snip_cut_remainder_cover(&component,logic_and_right(extra)):snip_disk_component_cover(&component);
  Theorem equal=fol_rewrite(bool_implications_conjoin(component.below,full),set_extensionality(component.component,component.map->darts));
  Theorem rules=fact(s,"component-family-singleton",component.map->m,component.root,rule.x);
  Theorem result=fol_align_conclusion(apply(rules,bool_implications_conjoin(component.rootD,equal)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
