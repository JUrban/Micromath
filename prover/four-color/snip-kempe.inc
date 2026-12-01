static Theorem snip_proper_nonempty(const DiskRegion *v,Theorem proper){
  DefinitionState *s=v->s;
  Symbol g=get_thm(proper)->x,w=unary(v->normal,v->r),n=unary(v->len,w);
  Theorem parsed=fol_rewrite(proper,opened(require_map_proper_ring(s),v->m,v->r));
  Theorem one=logic_and_left(parsed);
  Theorem ordinal=logic_and_left(fol_rewrite(list(s,"list-length-natural",w,Y,g),opened(require_natural(s),n,n)));
  Theorem order=apply(snip_set_law(s,"ordinal-zero-order",n,Y,g),ordinal);
  return rewrite(set_member_nonempty(n,boolean.True,one),logic_eq_symmetry(order));
}

static Theorem snip_rotate_property(DefinitionState *s,const char *law,Symbol property,Symbol m,Symbol word,Symbol back,
                                  Theorem input,Theorem inverse){
  Symbol g=get_thm(input)->x,b=context.Bvar0;
  Theorem rotation=fact(s,law,m,back,g),alignment=fol_object_congruence(inverse,term(property,ctx_lift(m),b));
  Symbol expected=term(property,m,word);
  return rewrite(fol_align_conclusion(input,expected),chain(logic_eq_symmetry(alignment),rotation));
}

static Theorem snip_remainder_kempe(const DiskRegion *v,Theorem base,Theorem minimal,Theorem plain,
                                   Theorem connected,Theorem nonempty,bool rotate){
  DefinitionState *s=v->s;Symbol g=get_thm(base)->x;
  Symbol map=term(require_map_snip_remainder(s),v->m,v->r),w=unary(v->normal,v->r);
  Symbol word=unary(four_color_patch_require(s,PATCH_REVERSE_LIST),w);
  Symbol back=unary(require_ring_rotate_back(s),word);
  Theorem build=apply(fact(s,"map-snip-remainder-valid",v->data,Y,g),base);
  Theorem unroll=logic_and_right(base),simple=logic_and_right(unroll);
  Theorem input=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_left(unroll),
    bool_implications_conjoin(simple,bool_implications_conjoin(nonempty,connected))));
  Theorem planar=logic_and_right(apply(fact(s,"map-snip-planarity",v->data,Y,g),input));
  Theorem plainGuard=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_left(unroll),
    bool_implications_conjoin(simple,plain)));
  Theorem sidePlain=apply(fact(s,"map-snip-remainder-plain",v->data,Y,g),plainGuard);
  Theorem perim=apply(fact(s,"map-snip-remainder-perimeter",v->data,Y,g),base);
  Theorem cubic=apply(fact(s,"map-snip-remainder-quasicubic",v->data,Y,g),bool_implications_conjoin(base,minimal));
  if(rotate){
    Theorem shape=logic_and_left(fact(s,"patch-reverse-shape",w,Y,g));
    Theorem typed=fol_align_conclusion(shape,unary(require_is_list(s),word));
    Theorem inverse=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",word,Y,g),typed));
    perim=snip_rotate_property(s,"ring-rotate-perimeter",require_map_node_perimeter(s),map,word,back,perim,inverse);
    cubic=snip_rotate_property(s,"ring-rotate-quasicubic",require_map_quasicubic(s),map,word,back,cubic,inverse);
  }
  Theorem geometry=bool_implications_conjoin(logic_and_left(build),bool_implications_conjoin(sidePlain,planar));
  Theorem guard=bool_implications_conjoin(geometry,bool_implications_conjoin(perim,cubic));
  return apply(fact(s,"map-perimeter-kempe-closed",map,rotate?back:word,g),guard);
}

static Theorem snip_kempe(const DiskRegion *v,Theorem given,bool disk){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,zero=boolean.False;
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),minimal=logic_and_left(rest);
  Theorem inputs=logic_and_right(rest),simple=logic_and_left(inputs),boundary=logic_and_right(inputs);
  Theorem eligible=logic_and_left(fol_rewrite(minimal,opened(require_map_minimal_counterexample(s),v->m,v->m)));
  Theorem properties=fol_rewrite(eligible,opened(require_map_eligible(s),v->m,v->m));
  Theorem planar=logic_and_left(properties),plain=logic_and_left(logic_and_right(logic_and_right(properties)));
  Theorem connected=logic_and_right(apply(fact(s,"map-minimal-connected",v->m,Y,g),minimal));
  Theorem base=bool_implications_conjoin(valid,bool_implications_conjoin(planar,simple));
  if(!disk)return snip_remainder_kempe(v,base,minimal,plain,connected,boundary,false);

  Symbol q=term(require_map_mirror_ring(s),v->m,v->r);
  DiskRegion opposite=disk_region(s,v->m,q);
  Theorem other=apply(fact(s,"map-rlink-ring-reverse",v->data,Y,g),bool_implications_conjoin(plain,simple));
  Theorem reflected=bool_implications_conjoin(valid,bool_implications_conjoin(planar,other));
  Theorem nonempty=snip_proper_nonempty(v,boundary);
  Theorem length=chain(list(s,"list-length-normalized",q,Y,g),logic_and_right(fact(s,"ring-mirror-shape",v->m,v->r,g)));
  Theorem oppositeNonempty=move_set(zero,nonempty,logic_eq_symmetry(length));
  Theorem closed=snip_remainder_kempe(&opposite,reflected,minimal,plain,connected,oppositeNonempty,true);

  Theorem reverseGuard=bool_implications_conjoin(valid,bool_implications_conjoin(planar,bool_implications_conjoin(plain,
    bool_implications_conjoin(connected,bool_implications_conjoin(simple,boundary)))));
  Theorem match=apply(fact(s,"map-snip-reverse-trace-family",v->data,Y,g),reverseGuard);
  Symbol back=unary(require_ring_rotate_back(s),snip_reverse_perimeter(v)),dt=term(require_map_snip_disk(s),v->m,v->r);
  Symbol family=require_map_trace_family(s),close=require_kempe_closed(s);
  Theorem sameFamily=fol_object_congruence(logic_eq_symmetry(match),term(close,ctx_lift(unary(v->len,back)),b));
  Theorem sameLength=fol_object_congruence(snip_reverse_trace_length(v,g),term(close,b,ctx_lift(term(family,dt,v->r))));
  return rewrite(rewrite(closed,sameFamily),sameLength);
}

static Theorem snip_kempe_theorem(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool disk=!strcmp(name,"map-snip-disk-kempe-closed");
  const char *const facts[]={"map-minimal-connected","map-snip-remainder-valid","map-snip-planarity","map-snip-remainder-plain",
    "map-snip-remainder-perimeter","map-snip-remainder-quasicubic","map-perimeter-kempe-closed"};
  const char *const diskLaws[]={"map-rlink-ring-reverse","ring-mirror-shape","map-snip-reverse-trace-family","map-snip-reverse-boundary",
    "ring-rotate-back-shape","ring-rotate-back-inverses","ring-rotate-perimeter","ring-rotate-quasicubic","patch-reverse-shape"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  if(disk){
    for(unsigned i=0;i<sizeof(diskLaws)/sizeof(*diskLaws);++i)(void)four_color_finitary_fact(s,diskLaws[i],X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)snip_set_law(s,"ordinal-zero-order",X,Y,boolean.True);
  }
  FolOperator ops[]={{require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},
    {require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_map_proper_ring(s),0,2},{require_natural(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},
    {require_map_mirror_ring(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_snip_disk(s),0,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_ring_rotate_back(s),0,1},{require_list_rotate_once(s),0,1},
    {require_map_node_perimeter(s),0,2},{require_map_quasicubic(s),0,2},{require_map_trace_family(s),0,2},{require_kempe_closed(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_kempe(&v,logic_assume(rule.x),disk),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
