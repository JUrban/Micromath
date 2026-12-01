static Theorem closed_edge_node_inverse(const CutPermutation *p,Symbol area,Theorem finite,Theorem below,Theorem closed){
  DefinitionState *s=p->s;
  Symbol g=get_thm(closed)->x;
  Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(p->perm,bool_implications_conjoin(below,closed)));
  return apply(fact(s,"permutation-closed-inverse",pair(p->d,p->f),area,g),input);
}

static Theorem closed_edge_node_prove(const DiskRegion *v,Symbol area,Theorem given,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,closed=require_closed_under(s),b=context.Bvar0;
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),below=logic_and_left(rest);
  Theorem fields=logic_and_right(rest),edgeClosed=logic_and_left(fields),nodeClosed=logic_and_right(fields);
  Theorem map=fact(s,"map-permutations",v->m,Y,g),perm=logic_and_right(map),finite=logic_and_left(map);
  CutPermutation edge=cut_permutation(s,v->darts,v->edge,logic_and_left(perm));
  CutPermutation node=cut_permutation(s,v->darts,v->node,logic_and_left(logic_and_right(perm)));
  Theorem ec=closed_edge_node_inverse(&edge,area,finite,below,edgeClosed);
  Theorem nc=closed_edge_node_inverse(&node,area,finite,below,nodeClosed);
  Theorem def=opened(closed,area,v->face);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),e=term(v->at,edge.inv,x),fx=term(v->at,v->face,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,area));
  Theorem first=snip_closed_value(v,area,edge.inv,x,ec,in);
  Theorem value=snip_closed_value(v,area,node.inv,e,nc,first);
  Theorem live=disk_bounded_member(x,area,v->darts,below,in),fIn=disk_field_bound(v,2,x,live);
  Theorem shape=apply(fact(s,"map-node-face-inverse-edge",v->m,x,h),bool_implications_conjoin(logic_weaken(h,valid),live));
  Theorem move=fol_object_congruence(shape,term(v->at,ctx_lift(node.inv),b));
  Theorem same=chain(logic_eq_symmetry(cut_inverse_value(&node,fx,fIn,false)),move);
  Theorem out=move_point(area,value,logic_eq_symmetry(same));
  Theorem face=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(out,row.y))),def);
  Theorem result=bool_implications_conjoin(edgeClosed,bool_implications_conjoin(nodeClosed,face));
  Theorem form=opened(require_map_closed(s),v->m,area);
  return fol_align_conclusion(fol_rewrite_reverse(fol_align_conclusion(result,get_thm(form)->f),form),goal);
}

static Theorem map_closed_edge_node_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-permutations","permutation-inverse","permutation-closed-carrier","permutation-closed-inverse",
    "map-node-face-inverse-edge","map-closed-carrier"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)fun_inverse_value(X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_inverse(s),0,1},{require_finite(s),0,1},{require_is_finite_map(s),0,1},
    {require_permutation_on(s),0,2},{require_injective_function(s),0,1},{require_closed_under(s),0,2},{require_map_closed(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,X,boolean.False);
  Theorem result=closed_edge_node_prove(&v,Y,logic_assume(rule.x),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
