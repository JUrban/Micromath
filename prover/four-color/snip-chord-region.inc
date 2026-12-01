typedef struct {
  const DiskRegion *v;
  Theorem rimBelow,rimInside,edgeClosed,nodeClosed,inverseClosed;
} ChordRegion;

static ChordRegion snip_chord_region(const DiskRegion *v,Theorem valid,Theorem planar,Theorem simple){
  DefinitionState *s=v->s;Symbol g=get_thm(valid)->x;
  Theorem simpleParts=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem rimBelow=logic_and_left(simpleParts);
  Theorem nodes=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(valid,rimBelow));
  Theorem edges=apply(fact(s,"map-disk-edge-closed",v->data,Y,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(planar,simple)));
  Theorem cuts=logic_and_right(nodes);
  return (ChordRegion){v,rimBelow,logic_and_left(nodes),edges,logic_and_left(cuts),logic_and_right(cuts)};
}

static Theorem snip_chord_edge_step(const ChordRegion *r,Symbol z,Theorem inside,Theorem notRim){
  const DiskRegion *v=r->v;
  Symbol g=get_thm(inside)->x,edge=term(v->at,v->edge,z),D=term(require_map_disk_edge_interior(v->s),v->m,v->r);
  Theorem def=disk_edge_member(v,z);
  Theorem local=bool_implications_conjoin(inside,notRim);
  Theorem off=fol_rewrite_reverse(fol_align_conclusion(local,get_thm(def)->f),def);
  Theorem mate=snip_closed_value(v,D,v->edge,z,logic_weaken(g,r->edgeClosed),off);
  return fol_rewrite(mate,disk_edge_member(v,edge));
}

static Theorem snip_chord_plain_at(const DiskRegion *v,Symbol z,Theorem plain,Theorem bound){
  Symbol g=get_thm(bound)->x,op=require_map_plain(v->s);
  Theorem body=fol_rewrite(logic_weaken(g,plain),opened(op,v->m,v->m));
  return apply(fol_all_eliminate(body,z),bound);
}

static Theorem snip_chord_edge_membership(const ChordRegion *r,Symbol z,Theorem plain,Theorem live){
  const DiskRegion *v=r->v;
  Symbol g=get_thm(live)->x,e=term(v->at,v->edge,z),ee=term(v->at,v->edge,e);
  Symbol at=set_in(z,v->region),rim=set_in(z,v->rim);
  Symbol off=both(set_in(e,v->region),neg(set_in(e,v->rim))),goal=term(boolean.Or,rim,off);
  Symbol start=both(g,at),yes=both(start,rim),no=both(start,neg(rim));
  Theorem direct=logic_or_intro(logic_and_right(logic_assume(yes)),off,false);
  Theorem step=snip_chord_edge_step(r,z,logic_weaken(no,logic_and_right(logic_assume(start))),logic_and_right(logic_assume(no)));
  Theorem across=logic_or_intro(fol_align_conclusion(step,off),rim,true);
  Theorem decision=truth(start,proof_symm(bool_or_complement(rim)));
  Theorem forward=logic_curry(logic_or_cases(decision,direct,across));

  Symbol back=both(g,goal),edgeCase=both(back,off),rimCase=both(back,rim);
  Theorem on=disk_bounded_member(z,v->rim,v->region,r->rimInside,logic_and_right(logic_assume(rimCase)));
  Theorem data=logic_and_right(logic_assume(edgeCase));
  Theorem through=logic_and_left(snip_chord_edge_step(r,e,logic_and_left(data),logic_and_right(data)));
  Theorem involution=logic_and_left(snip_chord_plain_at(v,z,plain,logic_weaken(edgeCase,live)));
  Theorem twice=fol_align_conclusion(involution,eq_value(ee,z));
  Theorem home=move_point(v->region,through,twice);
  Theorem reverse=logic_curry(logic_or_cases(logic_and_right(logic_assume(back)),on,home));
  return logic_equivalence(forward,reverse);
}

static Theorem snip_chord_edge_region_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-disk-node-closed",X,Y);
  (void)four_color_finitary_fact(s,"map-disk-edge-closed",X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_graph_apply(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_select(s),2,2},
    {require_closed_under(s),0,2},{require_inverse(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(rule.x),top=logic_and_left(input),rest=logic_and_right(top),ring=logic_and_right(rest);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  v.data=X;
  ChordRegion row=snip_chord_region(&v,logic_and_left(top),logic_and_left(rest),logic_and_right(ring));
  Theorem part=snip_chord_edge_membership(&row,Y,logic_and_left(ring),logic_and_right(input));
  Theorem result=fol_align_conclusion(part,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
