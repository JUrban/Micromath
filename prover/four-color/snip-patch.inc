typedef struct {
  DiskRegion map;
  Symbol carrier,word,range,identity,mapping,mapped;
  Theorem valid,carrierEq,rows,boundary,typed,covers,rangeEq;
} SnipPatchSide;

static SnipPatchSide snip_patch_side(const DiskRegion *v,Symbol map,Symbol word,Theorem fields,Theorem boundary,
                                     Theorem typed,Theorem rangeEq,bool remainder){
  DefinitionState *s=v->s;
  DiskRegion side=disk_region(s,map,word);
  Symbol identity=term(require_function_graph(s),side.darts,context.Bvar0);
  Symbol mapping=term(v->at,ctx_lift(identity),context.Bvar0),mapped=term(require_list_map(s),word,mapping);
  Symbol cycle=remainder?require_map_node_perimeter(s):require_map_simple_edge_cycle(s);
  Theorem data=logic_and_right(fields);
  Theorem covers=logic_and_left(fol_rewrite(boundary,opened(cycle,map,word)));
  return (SnipPatchSide){.map=side,.carrier=side.darts,.word=word,.range=side.rim,.identity=identity,.mapping=mapping,.mapped=mapped,
    .valid=logic_and_left(fields),.carrierEq=logic_and_left(data),.rows=logic_and_right(data),.boundary=boundary,
    .typed=typed,.covers=covers,.rangeEq=rangeEq};
}

static Theorem snip_identity_injective(DefinitionState *s,Symbol carrier,Symbol g){
  Symbol b=context.Bvar0,all=fun_graph_injectivity_predicate(carrier,b),p=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),accept=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,accept.x);
  Theorem equal=fol_align_conclusion(logic_and_right(logic_assume(k)),accept.y);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(equal)));
  return cut_graph_injection(s,carrier,b,rows);
}

static Theorem snip_patch_image(const SnipPatchSide *side,Symbol g){
  const DiskRegion *v=&side->map;DefinitionState *s=v->s;
  Theorem raw=truth(g,fun_graph_identity_range(s,side->carrier));
  FolFold image;fol_unfold_begin(&image,v->image);
  Theorem imageEq=fol_align_conclusion(raw,eq_value(unary(v->image,side->identity),side->carrier));
  fol_fold_end(&image);
  return imageEq;
}

static Theorem snip_patch_injection(const SnipPatchSide *side,Symbol ambient,Theorem below){
  const DiskRegion *v=&side->map;DefinitionState *s=v->s;
  Symbol g=get_thm(below)->x,b=context.Bvar0,dom=require_function_domain(s);
  Theorem range=snip_patch_image(side,g),inj=snip_identity_injective(s,side->carrier,g);
  Theorem actual=rewrite(below,fol_object_congruence(logic_eq_symmetry(range),set_subset(b,ctx_lift(ambient))));
  Theorem domain=truth(g,fun_graph_domain(s,side->carrier,b));
  FolFold raw;fol_unfold_begin(&raw,dom);
  domain=fol_align_conclusion(domain,eq_value(unary(dom,side->identity),side->carrier));
  fol_fold_end(&raw);
  return bool_implications_conjoin(inj,bool_implications_conjoin(domain,actual));
}

static Theorem snip_patch_mapped_value(Symbol i,Symbol g,void *payload){
  const SnipPatchSide *side=payload;const DiskRegion *v=&side->map;
  DefinitionState *s=v->s;Symbol w=side->word,x=term(v->at,w,i),normal=unary(v->normal,w);
  Theorem in=logic_extract(g,set_in(i,unary(v->len,w)));
  Theorem normalEq=apply(list(s,"to-list-identity",w,Y,g),logic_weaken(g,side->typed));
  Theorem entry=cut_graph_agreement(v,i,normalEq);
  Theorem value=apply(list(s,"list-map-value",pair(w,i),side->mapping,g),in);
  Theorem evaluated=exact(g,fol_value(term(v->at,normal,i),side->mapping));
  Theorem read=fol_object_congruence(entry,term(v->at,ctx_lift(side->identity),context.Bvar0));
  Theorem range=list_index_range(s,w,i,logic_weaken(g,side->typed),in);
  range=move_set(x,range,fol_object_congruence(logic_eq_symmetry(normalEq),unary(v->image,context.Bvar0)));
  Theorem known=disk_bounded_member(x,side->range,side->carrier,side->covers,range);
  Theorem fixed=graph_body_value(s,side->identity,x,known);
  return logic_eq_symmetry(chain(chain(chain(value,evaluated),read),fixed));
}

static Theorem snip_patch_mapped_identity(SnipPatchSide *side){
  const DiskRegion *v=&side->map;DefinitionState *s=v->s;
  Symbol g=get_thm(side->valid)->x;
  Theorem typed=list(s,"list-map-valid",side->word,side->mapping,g);
  Theorem length=logic_eq_symmetry(list(s,"list-map-length",side->word,side->mapping,g));
  Theorem fixed=list_extensionality(s,side->word,side->mapped,side->typed,typed,length,snip_patch_mapped_value,side);
  return logic_eq_symmetry(fixed);
}

static Theorem snip_patch_preserved(const DiskRegion *v,const SnipPatchSide *side,bool node,bool onRemainder){
  DefinitionState *s=v->s;
  Symbol g=get_thm(side->valid)->x,b=context.Bvar0,field=node?require_map_node(s):require_map_edge(s);
  Symbol before=unary(field,v->m),after=unary(field,side->map.m),id=side->identity;
  Symbol atX=term(v->at,ctx_lift(id),b),afterX=term(v->at,ctx_lift(after),b);
  bool offRim=node==onRemainder;
  Symbol guard=set_in(b,ctx_lift(side->carrier));
  if(offRim)guard=both(guard,neg(set_in(b,ctx_lift(side->range))));
  Symbol all=quant_all_implies(guard,eq_value(term(v->at,ctx_lift(id),afterX),term(v->at,ctx_lift(before),atX)));
  Symbol x=fol_witness(all,false),f=term(v->at,after,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem expected=logic_and_right(logic_assume(h));
  Theorem in=offRim?logic_and_left(expected):expected;
  Theorem member=fol_align_conclusion(in,set_in(x,side->carrier));
  Theorem source=move_set(x,member,logic_weaken(h,side->carrierEq));
  Theorem values=apply(fol_all_eliminate(logic_weaken(h,side->rows),x),source);
  Theorem same;
  if(offRim){
    Theorem outside=logic_and_right(expected);
    Theorem moved=fol_object_congruence(logic_weaken(h,side->rangeEq),neg(set_in(ctx_lift(x),b)));
    same=apply(logic_and_right(logic_and_right(values)),rewrite(outside,moved));
  }else same=logic_and_left(values);
  Theorem read=graph_body_value(s,id,x,member);
  Theorem closed=disk_field_bound(&side->map,node?1:0,x,member);
  Theorem image=graph_body_value(s,id,f,closed);
  Theorem output=chain(chain(image,same),logic_eq_symmetry(fol_object_congruence(read,term(v->at,ctx_lift(before),b))));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(output,row.y)));
}

static Theorem snip_normalize_edge_cycle(const DiskRegion *v,Symbol disk,Theorem cycle,Theorem normal){
  DefinitionState *s=v->s;Symbol g=get_thm(cycle)->x,b=context.Bvar0;
  Symbol op=require_map_simple_edge_cycle(s),d=unary(require_map_darts(s),disk);
  Symbol w=unary(v->normal,v->r),w0=unary(v->normal,w),n0=unary(v->len,w0);
  Symbol graph=require_function_graph(s),inj=require_injective_function(s);
  Theorem before=opened(op,disk,v->r),after=opened(op,disk,w),parts=fol_rewrite(cycle,before);
  ThmBody output=view(get_thm(after)->f,boolean.And),fields=view(output.y,boolean.And);
  Theorem reversed=logic_eq_symmetry(normal),length=fol_object_congruence(reversed,unary(v->len,b));
  Theorem range=fol_object_congruence(reversed,unary(v->image,b));
  Theorem cover=rewrite(logic_and_left(parts),fol_object_congruence(range,set_subset(b,ctx_lift(d))));
  Theorem oldInj=logic_and_left(logic_and_right(parts));
  ThmBody oldGraph=view(view(get_thm(oldInj)->y,inj).x,graph);
  ThmBody newGraph=view(view(fields.x,inj).x,graph);
  Theorem slide=fol_object_congruence(length,term(graph,b,ctx_comp(oldGraph.y,ctx_keep(context.Tail))));
  Theorem compare=truth(g,fun_graph_congruence(s,n0,oldGraph.y,newGraph.y));
  Symbol all=view(get_thm(compare)->y,boolean.Impl).x,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),face=require_map_face_orbit(s);
  Theorem at=cut_graph_agreement(v,i,logic_weaken(h,reversed));
  Theorem same=fol_object_congruence(at,term(face,ctx_lift(disk),b));
  Theorem values=fol_all_intro(all,logic_curry(fol_align_conclusion(same,row.y)));
  Theorem graphs=chain(slide,apply(compare,values));
  Theorem injection=rewrite(oldInj,fol_object_congruence(graphs,unary(inj,b)));

  Symbol k=fol_witness(fields.y,false),next=unary(require_natural_successor(s),k),edge=unary(require_map_edge(s),disk);
  ThmBody step=view(get_thm(fol_evaluate(k,fol_body(fields.y,false)))->f,boolean.Impl);
  Symbol l=both(g,step.x);
  Theorem in=move_set(k,logic_and_right(logic_assume(l)),logic_eq_symmetry(logic_weaken(l,length)));
  Theorem old=apply(fol_all_eliminate(logic_weaken(l,logic_and_right(logic_and_right(parts))),k),in);
  Theorem first=fol_object_congruence(cut_graph_agreement(v,k,logic_weaken(l,normal)),term(v->at,ctx_lift(edge),b));
  Theorem index=fol_object_congruence(logic_weaken(l,length),ite(eq_value(ctx_lift(next),b),boolean.False,ctx_lift(next)));
  Symbol j=cut_cyclic_next(s,n0,k);
  Theorem last=chain(fol_object_congruence(index,term(v->at,ctx_lift(w),b)),cut_graph_agreement(v,j,logic_weaken(l,reversed)));
  Theorem rows=fol_all_intro(fields.y,logic_curry(fol_align_conclusion(chain(chain(first,old),last),step.y)));
  Theorem cycleData=bool_implications_conjoin(cover,bool_implications_conjoin(injection,rows));
  return fol_rewrite_reverse(fol_align_conclusion(cycleData,get_thm(after)->f),after);
}

static Theorem snip_patch_build(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,w=unary(v->normal,v->r),reverse=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol a=term(require_map_disk_edge_interior(s),v->m,v->r),outer=set_difference(v->darts,a);
  Symbol rev=unary(reverse,w),disk=term(require_map_snip_disk(s),v->m,v->r),rem=term(require_map_snip_remainder(s),v->m,v->r);
  Theorem typed=list(s,"to-list-valid",v->r,Y,g),normal=list(s,"to-list-idempotent",v->r,Y,g);
  Theorem revTyped=logic_and_left(fact(s,"patch-reverse-shape",w,Y,g));
  Theorem revNorm=apply(list(s,"to-list-identity",rev,Y,g),revTyped);
  Symbol imageBody=unary(v->image,b);
  Theorem diskRim=fol_object_congruence(normal,imageBody);
  Theorem remRim=chain(chain(fol_object_congruence(revNorm,imageBody),fact(s,"patch-reverse-range",w,Y,g)),diskRim);
  Theorem diskCycle=apply(fact(s,"map-snip-disk-edge-cycle",v->data,Y,g),given);
  diskCycle=snip_normalize_edge_cycle(v,disk,diskCycle,normal);
  Theorem remCycle=apply(fact(s,"map-snip-remainder-perimeter",v->data,Y,g),given);
  Theorem diskFields=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),given);
  Theorem remFields=apply(fact(s,"map-snip-remainder-valid",v->data,Y,g),given);
  SnipPatchSide d=snip_patch_side(v,disk,w,diskFields,diskCycle,typed,diskRim,false);
  SnipPatchSide r=snip_patch_side(v,rem,rev,remFields,remCycle,revTyped,remRim,true);
  Theorem maps=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(d.valid,r.valid));
  Theorem diskBelow=disk_region_subset(v,g),remBelow=truth(g,set_difference_subset(v->darts,a));
  diskBelow=rewrite(diskBelow,fol_object_congruence(logic_eq_symmetry(d.carrierEq),set_subset(b,ctx_lift(v->darts))));
  remBelow=rewrite(remBelow,fol_object_congruence(logic_eq_symmetry(r.carrierEq),set_subset(b,ctx_lift(v->darts))));
  Theorem injections=bool_implications_conjoin(snip_patch_injection(&d,v->darts,diskBelow),snip_patch_injection(&r,v->darts,remBelow));
  Theorem fixedD=snip_patch_mapped_identity(&d),fixedR=snip_patch_mapped_identity(&r);
  Theorem reverseEq=chain(fixedR,fol_object_congruence(logic_eq_symmetry(fixedD),unary(reverse,b)));
  Theorem rims=bool_implications_conjoin(diskCycle,bool_implications_conjoin(remCycle,reverseEq));

  Theorem valid=logic_and_left(given),simple=logic_and_right(logic_and_right(given));
  Theorem parts=apply(fact(s,"map-snip-carrier-partitions",v->data,Y,g),bool_implications_conjoin(valid,simple));
  Theorem partition=logic_and_left(logic_and_right(parts));
  Theorem h=chain(snip_patch_image(&d,g),d.carrierEq),j=chain(snip_patch_image(&r,g),r.carrierEq);
  Theorem outside=fol_object_congruence(logic_eq_symmetry(h),set_difference(ctx_lift(v->darts),b));
  Theorem seam=fol_object_congruence(logic_eq_symmetry(fixedD),imageBody);
  Theorem remImage=chain(chain(fol_align_conclusion(j,eq_value(unary(v->image,r.identity),outer)),
    logic_eq_symmetry(partition)),cut_union_congruence(outside,seam));

  Theorem diskEdge=snip_patch_preserved(v,&d,false,false),diskNode=snip_patch_preserved(v,&d,true,false);
  Theorem remEdge=snip_patch_preserved(v,&r,false,true),remNode=snip_patch_preserved(v,&r,true,true);
  Theorem morphisms=bool_implications_conjoin(diskEdge,bool_implications_conjoin(diskNode,bool_implications_conjoin(remEdge,remNode)));
  Theorem structure=bool_implications_conjoin(rims,bool_implications_conjoin(remImage,morphisms));
  Theorem result=bool_implications_conjoin(maps,bool_implications_conjoin(injections,structure));
  Symbol patch=term(require_map_snip_patch(s),v->m,v->r);
  Theorem def=opened(four_color_patch_require(s,PATCH_VALID),patch,patch);
  return fol_rewrite_reverse(fol_align_conclusion(result,get_thm(def)->f),def);
}

static Theorem snip_patch_valid(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-edge-cycle","map-snip-remainder-perimeter","map-snip-disk-valid",
    "map-snip-remainder-valid","map-snip-carrier-partitions","patch-reverse-shape","patch-reverse-range","map-closed-carrier"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","to-list-idempotent","list-length-valid",
    "list-map-valid","list-map-length","list-map-value"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_identity_range(s,X);
  (void)fun_graph_injective(s,X,Y);
  (void)fun_graph_congruence(s,X,Y,context.Bvar0);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_simple_edge_cycle(s),0,2},
    {require_map_node_perimeter(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_darts(s),0,1},
    {require_map_node(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_closed(s),0,2},
    {require_closed_under(s),0,2},{require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_list_map(s),2,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_function_image(s),0,1},{require_function_domain(s),0,1},
    {require_list_length(s),0,1},{require_natural_successor(s),0,1},{require_map_face_orbit(s),0,2},
    {require_injective_function(s),0,1},{require_select(s),2,2},{sets.Union2,0,2},
    {four_color_patch_require(s,PATCH_VALID),0,1},{four_color_patch_require(s,PATCH_REVERSE_LIST),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_patch_build(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
