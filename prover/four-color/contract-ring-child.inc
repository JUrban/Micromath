static EmbeddingPerimeter contract_ring_perimeter(DefinitionState *s,Symbol m,Theorem minimal){
  Symbol g=get_thm(minimal)->x,eligible=require_map_eligible(s);
  Theorem law=apply(fact(s,"minimal-map-eligible",m,Y,g),minimal);
  Theorem geometry=fol_rewrite(law,opened(eligible,m,m)),rest=logic_and_right(geometry);
  Theorem uncolorable=apply(fact(s,"minimal-map-noncolorable",m,Y,g),minimal);
  Theorem valid=logic_and_left(apply(fact(s,"map-counterexample-valid",m,Y,g),uncolorable));
  Theorem connected=logic_and_right(apply(fact(s,"map-minimal-connected",m,Y,g),minimal));
  Theorem perms=fact(s,"map-permutations",m,Y,g),fields=logic_and_right(perms),nodeFace=logic_and_right(fields);
  return (EmbeddingPerimeter){.s=s,.m=m,.darts=unary(require_map_darts(s),m),.edge=unary(require_map_edge(s),m),
    .node=unary(require_map_node(s),m),.face=unary(require_map_face(s),m),.at=require_graph_apply(s),
    .orbit=require_finite_orbit(s),.valid=valid,.planar=logic_and_left(geometry),.bridgeless=logic_and_left(rest),
    .plain=logic_and_left(logic_and_right(rest)),.connected=connected,.finite=logic_and_left(perms),
    .edgePerm=logic_and_left(fields),.nodePerm=logic_and_left(nodeFace),.facePerm=logic_and_right(nodeFace)};
}

static Theorem contract_adjacent_nodes_equal(const EmptyInterior *d,Theorem live){
  const EmbeddingPerimeter *p=d->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,space=pair(p->darts,p->node);
  Symbol orbit=term(p->orbit,space,d->n1);
  Theorem closedCarrier=apply(fact(s,"permutation-closed-carrier",p->darts,p->node,g),logic_weaken(g,p->nodePerm));
  Theorem closedOrbit=apply(fact(s,"orbit-closed",space,d->n1,g),closedCarrier);
  Theorem self=apply(fact(s,"orbit-self",space,d->n1,g),live);
  Theorem next=perimeter_closed_value(p,orbit,p->node,d->n1,closedOrbit,self);
  Theorem displayed=proof_congruence(sets.In,proof_refl(d->n2),opened(d->nodeOrbit,p->m,d->n1));
  return fol_rewrite_reverse(fol_align_conclusion(next,get_thm(displayed)->f),displayed);
}

static Theorem contract_child_first_node_off(const EmptyInterior *d,Symbol cc,Theorem sparse,Theorem second){
  const EmbeddingPerimeter *p=d->p;
  DefinitionState *s=p->s;
  Symbol g=get_thm(second)->x,b=context.Bvar0,test=set_in(d->n1,d->rim),h=both(g,test);
  Theorem present=logic_and_right(logic_assume(h));
  Theorem tail=perimeter_cons_tail_member(s,d->x,d->tail,d->n1,present,logic_weaken(h,d->n1Distinct));
  Theorem first=radius_subset_member(d->tailRange,d->allowed,d->n1,d->support,tail);
  Theorem moved=rewrite(empty_disk_second_tail(d,h),logic_eq_argument(sets.In,
    logic_eq_symmetry(logic_weaken(h,second)),d->tailRange,false));
  Theorem next=radius_subset_member(d->tailRange,d->allowed,d->n2,d->support,moved);
  Symbol ends=term(require_map_contract_darts(s),p->m,cc);
  Theorem typed=fact(s,"contract-endpoints-list",p->m,cc,h);
  Theorem normal=apply(perimeter_list(s,"to-list-identity",ends,Y,h),typed);
  Theorem range=fol_object_congruence(logic_eq_symmetry(normal),unary(d->image,b));
  first=edge_word_bound(d->n1,first,range); next=edge_word_bound(d->n2,next,range);
  Theorem sparseWord=fol_rewrite(logic_weaken(h,sparse),opened(require_map_contract_sparse(s),p->m,cc));
  Theorem data=bool_implications_conjoin(sparseWord,bool_implications_conjoin(first,next));
  Theorem separation=apply(fact(s,"map-sparse-node-separated",pair(p->m,ends),pair(d->n1,d->n2),h),data);
  Theorem same=rewrite(contract_adjacent_nodes_equal(d,logic_weaken(h,d->n1Live)),separation);
  Theorem distinct=fol_align_conclusion(logic_weaken(h,d->n2Distinct),neg(get_thm(logic_eq_symmetry(same))->y));
  Theorem bad=logic_contradiction(logic_eq_symmetry(same),distinct,boolean.False);
  return fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contract_ring_empty_child(DefinitionState *s,Theorem input,Symbol goal) {
  Symbol g=get_thm(input)->x,m=p0(X),cc=p1(X),x=p0(Y),tail=p1(Y);
  Theorem base=logic_and_left(input),minimal=logic_and_left(base),sparse=logic_and_right(base);
  EmbeddingPerimeter p=contract_ring_perimeter(s,m,minimal);
  Symbol w=term(require_list_cons(s),x,tail);
  Symbol area=term(require_map_disk_node_region(s),m,w);
  Theorem contains=source_disk_darts(&p,area,w,g);
  Theorem parent=logic_and_right(input),fields=logic_and_right(parent),rest=logic_and_right(fields);
  Theorem bounds=logic_and_right(rest);
  Theorem supported=bool_implications_conjoin(logic_and_left(bounds),bool_implications_conjoin(contains,logic_and_right(bounds)));
  Theorem disk=bool_implications_conjoin(logic_and_left(parent),bool_implications_conjoin(logic_and_left(fields),
    bool_implications_conjoin(logic_and_left(rest),supported)));
  Symbol allowed=unary(require_function_image(s),term(require_map_contract_darts(s),m,cc));
  EmptyInterior d=empty_disk_data(&p,x,tail,disk,allowed,minimal);
  Symbol test=set_in(d.u,d.edgeArea),yes=both(g,test),no=both(g,neg(test));
  Theorem hit=empty_disk_after_second(&d);
  Theorem first=empty_disk_first_case(&d,goal,hit,logic_and_right(logic_assume(yes)));
  Theorem equal=empty_disk_second_is_node(&d,logic_and_right(logic_assume(no)));
  Theorem n1Off=contract_child_first_node_off(&d,cc,sparse,equal);
  Theorem second=empty_disk_second_cut(&d,goal,hit,equal,n1Off);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,second);
}
