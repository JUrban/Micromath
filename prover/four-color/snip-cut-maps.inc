typedef struct {
  const DiskRegion *v;
  Symbol carrier,block;
  Theorem graphEq[2],kept,blockRead,unionRead[2],partition;
} SnipSide;

static Theorem cut_subset_chain(Symbol a,Symbol b,Symbol c,Theorem first,Theorem second){
  return apply(truth(get_thm(first)->x,set_subset_transitive(a,b,c)),bool_implications_conjoin(first,second));
}

static Theorem cut_restrict(DefinitionState *s,Symbol d,Symbol f,Symbol area,Theorem finite,Theorem permutation,Theorem below,Theorem closed){
  Symbol g=get_thm(finite)->x;
  Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(permutation,bool_implications_conjoin(below,closed)));
  return apply(fact(s,"permutation-restrict-closed",pair(d,f),area,g),input);
}

static Theorem cut_complement(DefinitionState *s,Symbol d,Symbol f,Symbol area,Theorem finite,Theorem permutation,Theorem below,Theorem closed){
  Symbol g=get_thm(finite)->x;
  Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(permutation,bool_implications_conjoin(below,closed)));
  return apply(fact(s,"permutation-closed-complement",pair(d,f),area,g),input);
}

static Theorem cut_graph_agreement(const DiskRegion *v,Symbol x,Theorem equal){
  return fol_object_congruence(equal,term(v->at,context.Bvar0,ctx_lift(x)));
}

static Theorem cut_inner_member(const SnipSide *c,Symbol x,Theorem member,Theorem off){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(member)->x,xB=set_in(x,c->block),xR=set_in(x,v->rim);
  Symbol a=both(g,xB),b=both(g,xR);
  Theorem open=move_set(x,member,logic_eq_symmetry(logic_weaken(g,c->partition)));
  Theorem cases=fol_rewrite(open,set_union2_membership(x,c->block,v->rim));
  Theorem denied=fol_align_conclusion(logic_weaken(b,off),neg(xR));
  Theorem wrong=logic_contradiction(logic_and_right(logic_assume(b)),denied,xB);
  return logic_or_cases(cases,logic_and_right(logic_assume(a)),wrong);
}

static Theorem cut_side_rows(const SnipSide *c,Symbol q){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->partition)->x,x=fol_witness(q,false),test=set_in(x,v->rim);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(q,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),on=both(h,test),off=both(h,neg(test));
  Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,c->carrier));
  Theorem kept=apply(fol_all_eliminate(logic_weaken(h,c->kept),x),member);
  Theorem shape=cut_graph_agreement(v,x,logic_weaken(h,c->graphEq[0]));
  kept=chain(shape,kept);
  Theorem rim=logic_and_right(logic_assume(on));
  Theorem onValue=apply(fol_all_eliminate(logic_weaken(on,c->unionRead[1]),x),rim);
  Theorem onShape=cut_graph_agreement(v,x,logic_weaken(on,c->graphEq[1]));
  Theorem onResult=logic_curry(chain(onShape,onValue));
  Theorem a=cut_inner_member(c,x,logic_weaken(off,member),logic_and_right(logic_assume(off)));
  Theorem from=apply(fol_all_eliminate(logic_weaken(off,c->unionRead[0]),x),a);
  Theorem orig=apply(fol_all_eliminate(logic_weaken(off,c->blockRead),x),a);
  Theorem offShape=cut_graph_agreement(v,x,logic_weaken(off,c->graphEq[1]));
  Theorem offResult=logic_curry(chain(chain(offShape,from),orig));
  Theorem data=bool_implications_conjoin(kept,bool_implications_conjoin(onResult,offResult));
  return fol_all_intro(q,logic_curry(fol_align_conclusion(data,row.y)));
}

static Theorem snip_side_build(const DiskRegion *v,Theorem given,Symbol goal,bool remainder){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,d=v->darts,b=context.Bvar0,A=term(require_map_disk_edge_interior(s),v->m,v->r);
  Symbol N=v->region,B=set_difference(d,N),outside=set_difference(d,A),restrictGraph=require_graph_restrict(s);
  Symbol ctor=require_map_from_edge_node(s),op=remainder?require_map_snip_remainder(s):require_map_snip_disk(s);
  Symbol R=v->rim,G=unary(require_ring_cyclic_successor(s),v->r);
  Symbol carrier=remainder?outside:N,block=remainder?B:A;
  Symbol oldChange=remainder?v->node:v->edge,oldKeep=remainder?v->edge:v->node;
  Symbol ringStep=remainder?unary(require_inverse(s),G):G;
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),simple=logic_and_right(rest);
  Theorem bounds=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem map=fact(s,"map-permutations",v->m,Y,g),perms=logic_and_right(map),finite=logic_and_left(map);
  Theorem edge=logic_and_left(perms),node=logic_and_left(logic_and_right(perms));
  Theorem happens=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(valid,logic_and_left(bounds)));
  Theorem nodeClosed=logic_and_left(logic_and_right(happens));
  Theorem edgeClosed=apply(fact(s,"map-disk-edge-closed",v->data,Y,g),given);
  Theorem parts=apply(fact(s,"map-snip-carrier-partitions",v->data,Y,g),bool_implications_conjoin(valid,simple));
  Theorem details=logic_and_right(parts),disjoint=logic_and_right(details);
  Theorem unioned=remainder?logic_and_left(details):logic_and_left(parts);
  Theorem separated=remainder?logic_and_right(disjoint):logic_and_left(disjoint);

  Theorem nBound=disk_region_subset(v,g);
  Theorem aShape=opened(require_map_disk_edge_interior(s),v->m,v->r);
  Theorem toD=fol_object_congruence(exact(g,proof_symm(aShape)),set_subset(b,ctx_lift(N)));
  Theorem aBelow=rewrite(truth(g,set_difference_subset(N,R)),toD);
  Theorem aBound=cut_subset_chain(A,N,d,aBelow,nBound);
  Theorem blockBound=remainder?truth(g,set_difference_subset(d,N)):aBound;
  Theorem carrierBound=remainder?truth(g,set_difference_subset(d,A)):nBound;
  Theorem changed=remainder?cut_complement(s,d,v->node,N,finite,node,nBound,nodeClosed):edgeClosed;
  Theorem kept=remainder?cut_complement(s,d,v->edge,A,finite,edge,aBound,edgeClosed):nodeClosed;
  Theorem blockRows=cut_restrict(s,d,oldChange,block,finite,remainder?node:edge,blockBound,changed);
  Theorem liveRows=cut_restrict(s,d,oldKeep,carrier,finite,remainder?edge:node,carrierBound,kept);
  Theorem ring=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple);
  Theorem ringPerm=logic_and_left(logic_and_right(ring));
  if(remainder)ringPerm=apply(fact(s,"permutation-inverse",R,G,g),ringPerm);
  Symbol restricted=term(restrictGraph,oldChange,block),keep=term(restrictGraph,oldKeep,carrier),overlay=set_union2(restricted,ringStep);
  Symbol blocks=pair(pair(block,restricted),pair(R,ringStep));
  Theorem join=apply(fact(s,"permutation-disjoint-union",blocks,Y,g),
    bool_implications_conjoin(separated,bool_implications_conjoin(logic_and_left(blockRows),ringPerm)));
  Theorem changePerm=fol_object_congruence(unioned,term(require_permutation_on(s),b,ctx_lift(overlay)));
  Theorem replaced=rewrite(logic_and_left(join),changePerm),unchanged=logic_and_left(liveRows);
  Theorem f=apply(truth(g,cardinal_truth(s,"finite-subset",carrier,d)),bool_implications_conjoin(finite,carrierBound));
  Symbol raw=pair(carrier,remainder?pair(keep,overlay):pair(overlay,keep));
  Theorem constructor=apply(fact(s,"map-from-edge-node",raw,Y,g),bool_implications_conjoin(f,
    bool_implications_conjoin(remainder?unchanged:replaced,remainder?replaced:unchanged)));

  Theorem def=opened(op,v->m,v->r);
  def=proof_trans(def,fol_equal(get_thm(def)->f,unary(ctor,raw)));
  Theorem convert=exact(g,proof_symm(def));
  Theorem validity=rewrite(logic_and_left(constructor),fol_object_congruence(convert,unary(require_is_finite_map(s),b)));
  Theorem dInfo=logic_and_right(constructor),eInfo=logic_and_right(dInfo),nInfo=logic_and_right(eInfo);
  Symbol selectors[]={require_map_darts(s),require_map_edge(s),require_map_node(s)};
  Theorem rawF[]={logic_and_left(dInfo),logic_and_left(eInfo),logic_and_left(nInfo)},fields[3];
  for(unsigned i=0;i<3;++i){
    Theorem equality=fol_object_congruence(convert,unary(selectors[i],b));
    fields[i]=chain(logic_eq_symmetry(equality),rawF[i]);
  }
  Theorem rows=logic_and_right(join);
  SnipSide side={.v=v,.carrier=carrier,.block=block,
    .graphEq={fields[remainder?1:2],fields[remainder?2:1]},.kept=logic_and_right(liveRows),.blockRead=logic_and_right(blockRows),
    .unionRead={logic_and_left(rows),logic_and_right(rows)},.partition=unioned};
  Symbol q=view(view(goal,boolean.And).y,boolean.And).y;
  Theorem values=cut_side_rows(&side,q);
  return bool_implications_conjoin(validity,bool_implications_conjoin(fields[0],values));
}

static Theorem snip_cut_valid(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool remainder=!strcmp(name,"map-snip-remainder-valid");
  const char *const laws[]={"map-from-edge-node","permutation-restrict-closed","permutation-disjoint-union","map-disk-edge-closed",
    "map-disk-node-closed","map-snip-carrier-partitions","map-permutations","map-rlink-ring-successor"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  if(remainder){
    (void)four_color_finitary_fact(s,"permutation-inverse",X,Y);
    (void)four_color_finitary_fact(s,"permutation-closed-complement",X,Y);
  }
  (void)cardinal_truth(s,"finite-subset",X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_from_edge_node(s),0,1},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_graph_restrict(s),0,2},{require_inverse(s),0,1},
    {require_ring_cyclic_successor(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_select(s),2,2},
    {require_permutation_on(s),0,2},{require_closed_under(s),0,2},{require_finite(s),0,1},
    {sets.Disjoint,0,2},{sets.Union2,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_side_build(&v,logic_assume(rule.x),rule.y,remainder),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
