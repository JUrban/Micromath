typedef struct {
  const DiskRegion *v;
  DiskRegion disk,rem;
  Symbol J,R,representative;
  Theorem base,diskGuard,remGuard,diskValid,remValid,diskCarrier,remCarrier,remRows;
  Theorem diskInRem,remBelow,cover,oppositeSimple;
} ReverseSides;

static ReverseSides reverse_sides(const DiskRegion *v,Theorem geometry){
  DefinitionState *s=v->s;
  Symbol g=get_thm(geometry)->x,b=context.Bvar0,D=v->darts,N=v->region;
  Symbol q=term(require_map_mirror_ring(s),v->m,v->r),A=term(require_map_disk_edge_interior(s),v->m,q),J=set_difference(D,A);
  Symbol R=unary(v->image,unary(v->normal,q));
  DiskRegion disk=disk_region(s,term(require_map_snip_disk(s),v->m,v->r),v->r);
  DiskRegion rem=disk_region(s,term(require_map_snip_remainder(s),v->m,q),q);
  ReverseGeometry base=reverse_geometry(geometry);
  Theorem opp=apply(fact(s,"map-rlink-ring-reverse",v->data,Y,g),bool_implications_conjoin(base.plain,base.simple));
  Theorem db=reverse_geometry_side(base,base.simple),rb=reverse_geometry_side(base,opp);
  Theorem d=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),db);
  Theorem r=apply(fact(s,"map-snip-remainder-valid",pair(v->m,q),Y,g),rb),rInfo=logic_and_right(r);
  Theorem dj=logic_and_left(logic_and_right(d)),rj=logic_and_left(rInfo);
  Theorem carrier=apply(fact(s,"map-snip-reverse-carrier",v->data,Y,g),geometry),cover=logic_and_left(carrier);
  Theorem diskSub=rewrite(truth(g,set_union_inclusion(N,R,false)),fol_object_congruence(logic_eq_symmetry(cover),set_subset(ctx_lift(N),b)));
  Theorem remSub=rewrite(truth(g,set_difference_subset(D,A)),fol_object_congruence(logic_eq_symmetry(rj),set_subset(b,ctx_lift(D))));
  return (ReverseSides){.v=v,.disk=disk,.rem=rem,.J=J,.R=R,.representative=require_map_snip_reverse_representative(s),
    .base=geometry,.diskGuard=db,.remGuard=rb,.diskValid=logic_and_left(d),.remValid=logic_and_left(r),
    .diskCarrier=dj,.remCarrier=rj,.remRows=logic_and_right(rInfo),.diskInRem=diskSub,.remBelow=remSub,.cover=cover,.oppositeSimple=opp};
}

static Theorem reverse_side_representative(const ReverseSides *c,Symbol x,Theorem in){
  const DiskRegion *v=c->v;Symbol g=get_thm(in)->x;
  return apply(fact(v->s,"map-snip-reverse-representative",v->data,x,g),bool_implications_conjoin(logic_weaken(g,c->base),in));
}

static Theorem reverse_side_orbit(const ReverseSides *c,Symbol x,Theorem in,bool remainder){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x;
  Theorem guard=logic_weaken(g,remainder?c->remGuard:c->diskGuard),rest=logic_and_right(guard);
  Theorem body=bool_implications_conjoin(logic_and_left(guard),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_right(rest),in)));
  const char *law=remainder?"map-snip-remainder-face-orbit":"map-snip-disk-face-exact";
  Symbol data=remainder?pair(v->m,c->rem.r):v->data;
  return apply(fact(s,law,data,x,g),body);
}

static Theorem reverse_side_face_same(const ReverseSides *c,Symbol x,Symbol y,Theorem member){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(member)->x;
  SnipFaceSpace space=snip_face_space(v,g);
  Theorem read=exact(g,snip_face_view(&space,x));
  Theorem in=move_set(y,member,read);
  Theorem same=snip_face_same(&space,x,y,in);
  return chain(chain(read,same),exact(g,proof_symm(snip_face_view(&space,y))));
}

static Theorem reverse_side_face_self(const ReverseSides *c,Symbol x,Theorem live){
  const DiskRegion *v=c->v;Symbol g=get_thm(live)->x;
  SnipFaceSpace space=snip_face_space(v,g);
  Theorem raw=apply(fact(v->s,"orbit-self",space.space,x,g),live);
  return move_set(x,raw,exact(g,proof_symm(snip_face_view(&space,x))));
}

static Theorem reverse_face_pull_direction(const ReverseSides *c,Symbol x,Symbol y,Theorem yIn,
                                           Theorem xValue,Theorem yValue,Theorem diskExact,Theorem remExact,Theorem member,bool fromRem){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,p=term(c->representative,v->data,x),q=term(c->representative,v->data,y);
  Symbol F=require_map_face_orbit(s),from=fromRem?x:p,to=fromRem?p:x,z=fromRem?y:q,w=fromRem?q:y;
  Symbol source=fromRem?c->J:v->region,target=fromRem?v->region:c->J;
  Theorem state=logic_weaken(g,fromRem?remExact:diskExact);
  Theorem original=move_set(z,member,state);
  Theorem named=logic_and_left(fol_rewrite(original,set_intersection_membership(z,term(F,v->m,from),source)));
  Theorem same=reverse_side_face_same(c,from,z,named);
  Theorem xp=logic_and_right(logic_and_left(logic_weaken(g,xValue))),yq=logic_and_right(logic_and_left(logic_weaken(g,yValue)));
  Theorem head=fromRem?xp:logic_eq_symmetry(xp),tail=fromRem?logic_eq_symmetry(yq):yq;
  Theorem classEq=chain(chain(head,same),tail);
  Theorem inside=fromRem?logic_and_left(logic_and_left(logic_weaken(g,yValue))):move_set(y,logic_weaken(g,yIn),logic_weaken(g,c->remCarrier));
  Theorem live;
  if(fromRem)live=disk_bounded_member(q,v->region,v->darts,disk_region_subset(v,g),inside);
  else live=disk_bounded_member(y,c->rem.darts,v->darts,c->remBelow,logic_weaken(g,yIn));
  Theorem own=reverse_side_face_self(c,w,live);
  Theorem result=move_set(w,own,logic_eq_symmetry(classEq));
  Theorem raw=fol_rewrite_reverse(bool_implications_conjoin(result,inside),set_intersection_membership(w,term(F,v->m,to),target));
  return move_set(w,raw,logic_eq_symmetry(logic_weaken(g,fromRem?diskExact:remExact)));
}

static Theorem snip_reverse_face_pull(const ReverseSides *c,Symbol x,Symbol y,Theorem xIn,Theorem yIn){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(xIn)->x,p=term(c->representative,v->data,x),q=term(c->representative,v->data,y);
  Symbol F=require_map_face_orbit(s),lhs=set_in(y,term(F,c->rem.m,x)),rhs=set_in(q,term(F,c->disk.m,p));
  Theorem xValue=reverse_side_representative(c,x,xIn),yValue=reverse_side_representative(c,y,yIn);
  Theorem remIn=move_set(x,xIn,logic_weaken(g,c->remCarrier));
  Theorem remExact=reverse_side_orbit(c,x,remIn,true);
  Theorem diskExact=reverse_side_orbit(c,p,logic_and_left(logic_and_left(xValue)),false);
  Symbol on=both(g,lhs),off=both(g,rhs);
  Theorem forwards=reverse_face_pull_direction(c,x,y,yIn,xValue,yValue,diskExact,remExact,logic_and_right(logic_assume(on)),true);
  Theorem backwards=reverse_face_pull_direction(c,x,y,yIn,xValue,yValue,diskExact,remExact,logic_and_right(logic_assume(off)),false);
  return logic_equivalence(logic_curry(forwards),logic_curry(backwards));
}

static Theorem snip_reverse_face_pull_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-valid","map-snip-remainder-valid","map-snip-disk-face-exact","map-snip-remainder-face-orbit",
    "map-rlink-ring-reverse","map-snip-reverse-carrier","map-snip-reverse-representative","map-permutations",
    "permutation-closed-carrier","orbit-self","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  FolOperator ops[]={{require_map_mirror_ring(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_snip_disk(s),0,2},
    {require_map_snip_reverse_representative(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},
    {require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},{require_closed_under(s),0,2},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},{require_intersection(s),0,2},
    {sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem args=logic_assume(rule.x),points=logic_and_right(args);
  ReverseSides data=reverse_sides(&v,logic_and_left(args));
  Theorem result=fol_align_conclusion(snip_reverse_face_pull(&data,p0(Y),p1(Y),logic_and_left(points),logic_and_right(points)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
