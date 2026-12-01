static Theorem snip_apply_patch(DefinitionState *s,Theorem law,Theorem premise,Symbol goal){
  Symbol selectors[]={require_map_snip_patch(s),require_map_sew_patch(s),
    four_color_patch_require(s,PATCH_AMBIENT),four_color_patch_require(s,PATCH_DISK_MAP),
    four_color_patch_require(s,PATCH_REMAINDER_MAP),four_color_patch_require(s,PATCH_DISK_BOUNDARY),
    four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY)};
  FolFold raw[sizeof(selectors)/sizeof(*selectors)];
  for(unsigned i=0;i<sizeof(raw)/sizeof(*raw);++i)fol_unfold_begin(&raw[i],selectors[i]);
  Theorem result=apply(law,premise);
  if(goal)result=fol_align_conclusion(result,goal);
  for(unsigned i=sizeof(raw)/sizeof(*raw);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem snip_replacement_patch(DefinitionState *s,Symbol diskSide,Theorem diskValid,Theorem diskCycle,
                                      Theorem replacementValid,Theorem perimeter,Theorem equality){
  Symbol g=get_thm(diskValid)->x,guard=require_map_sew_boundary_data(s);
  Theorem maps=bool_implications_conjoin(diskValid,replacementValid);
  Theorem cycles=bool_implications_conjoin(diskCycle,perimeter);
  Theorem boundary=bool_implications_conjoin(maps,bool_implications_conjoin(cycles,logic_eq_symmetry(equality)));
  Theorem definition=opened(guard,diskSide,Y);
  Theorem aligned=fol_rewrite_reverse(fol_align_conclusion(boundary,get_thm(definition)->f),definition);
  return apply(fact(s,"map-sew-patch-valid",diskSide,Y,g),aligned);
}

static Theorem snip_replacement_prepared(DefinitionState *s,Theorem hypotheses){
  Symbol g=get_thm(hypotheses)->x,m=p0(X),r=p1(X);
  Symbol D=term(require_map_snip_disk(s),m,r),
    darts=require_map_darts(s),card=require_nat_cardinality(s),len=require_list_length(s),
    norm=require_to_list(s),sew=term(require_map_sew_map(s),pair(D,r),Y),
    planar=require_map_planar(s),bridge=require_map_bridgeless(s),plain=require_map_plain(s),
    precubic=require_map_precubic(s),eligible=require_map_eligible(s);
  Symbol P=term(require_map_snip_patch(s),m,r),Q=term(require_map_sew_patch(s),pair(D,r),Y);
  Theorem ambient=logic_and_left(hypotheses),replacement=logic_and_right(hypotheses);
  Theorem valid=logic_and_left(ambient),minimal=logic_and_left(logic_and_right(ambient));
  Theorem ring=logic_and_right(logic_and_right(ambient)),simple=logic_and_left(ring);
  Theorem active=logic_and_right(ring),nonempty=logic_and_left(active),chordless=logic_and_right(active);
  Theorem limit=logic_and_right(replacement),sideFacts=logic_and_right(limit);
  Theorem geometry=logic_and_left(sideFacts),below=logic_and_right(sideFacts);
  Theorem seam=logic_and_left(limit),rim=logic_and_left(seam),lengths=logic_and_right(seam);

  Theorem minimalShape=fol_rewrite(minimal,opened(require_map_minimal_counterexample(s),m,m));
  Theorem oldEligible=fol_rewrite(logic_and_left(minimalShape),opened(eligible,m,m));
  Theorem oldPlanar=logic_and_left(oldEligible),rest=logic_and_right(oldEligible);
  Theorem oldBridge=logic_and_left(rest),more=logic_and_right(rest);
  Theorem oldPlain=logic_and_left(more),oldCubic=logic_and_right(more);
  Theorem base=bool_implications_conjoin(valid,bool_implications_conjoin(oldPlanar,simple));
  Theorem connected=logic_and_right(apply(fact(s,"map-minimal-connected",m,Y,g),minimal));
  Theorem diskValid=logic_and_left(apply(fact(s,"map-snip-disk-valid",X,Y,g),base));
  Theorem diskCycle=apply(fact(s,"map-snip-disk-edge-cycle",X,Y,g),base);
  Theorem connPremise=bool_implications_conjoin(valid,bool_implications_conjoin(oldPlanar,
    bool_implications_conjoin(simple,nonempty)));
  Theorem components=apply(fact(s,"map-snip-disk-component",X,Y,g),connPremise);
  Theorem diskConnected=apply(fact(s,"map-connected-from-singleton",pair(D,boolean.False),Y,g),components);
  Theorem planePremise=bool_implications_conjoin(valid,bool_implications_conjoin(oldPlanar,
    bool_implications_conjoin(simple,bool_implications_conjoin(nonempty,connected))));
  Theorem diskPlanar=logic_and_left(apply(fact(s,"map-snip-planarity",X,Y,g),planePremise));
  Theorem diskCubic=apply(fact(s,"map-snip-disk-precubic",X,Y,g),bool_implications_conjoin(base,oldCubic));
  Theorem diskPlain=apply(fact(s,"map-snip-disk-plain-off-seam",X,Y,g),bool_implications_conjoin(base,oldPlain));
  Theorem originalPatch=apply(fact(s,"map-snip-patch-valid",X,Y,g),base);
  Theorem diskBridge=logic_and_left(snip_apply_patch(s,fact(s,"patch-bridgeless-sides",P,Y,g),
    bool_implications_conjoin(originalPatch,oldBridge),0));
  {
    FolFold raw[2];
    fol_unfold_begin(&raw[0],require_map_snip_patch(s));
    fol_unfold_begin(&raw[1],four_color_patch_require(s,PATCH_DISK_MAP));
    diskBridge=fol_align_conclusion(diskBridge,unary(bridge,D));
    fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  }

  Theorem newPatch=snip_replacement_patch(s,pair(D,r),diskValid,diskCycle,logic_and_left(replacement),rim,lengths);
  Theorem replTail=logic_and_right(geometry),replFinal=logic_and_right(logic_and_right(replTail));
  Theorem conn=bool_implications_conjoin(diskConnected,logic_and_left(geometry));
  Theorem plane=bool_implications_conjoin(diskPlanar,logic_and_left(replTail));
  Theorem topology=bool_implications_conjoin(conn,plane);
  Theorem nonemptySides=bool_implications_conjoin(nonempty,topology);
  Theorem newPlanar=snip_apply_patch(s,fact(s,"patch-planar-from-sides",Q,Y,g),
    bool_implications_conjoin(newPatch,nonemptySides),unary(planar,sew));
  Theorem remBridge=logic_and_left(logic_and_right(replTail));
  Theorem noBridge=bool_implications_conjoin(diskBridge,bool_implications_conjoin(remBridge,chordless));
  Theorem newBridge=snip_apply_patch(s,fact(s,"patch-bridgeless-from-sides",Q,Y,g),
    bool_implications_conjoin(newPatch,noBridge),unary(bridge,sew));
  Theorem involution=bool_implications_conjoin(logic_and_left(replFinal),diskPlain);
  Theorem newPlain=snip_apply_patch(s,fact(s,"patch-plain",Q,Y,g),
    bool_implications_conjoin(newPatch,involution),unary(plain,sew));
  Theorem degrees=bool_implications_conjoin(diskCubic,logic_and_right(replFinal));
  Theorem newCubic=snip_apply_patch(s,fact(s,"patch-precubic",Q,Y,g),
    bool_implications_conjoin(newPatch,degrees),unary(precubic,sew));
  Theorem newProps=bool_implications_conjoin(newPlanar,
    bool_implications_conjoin(newBridge,bool_implications_conjoin(newPlain,newCubic)));
  Theorem newEligible=fol_rewrite_reverse(newProps,opened(eligible,sew,sew));

  Symbol ds=unary(card,unary(darts,D)),old=unary(card,unary(darts,m)),current=unary(card,unary(darts,sew));
  Theorem sameDisk=truth(g,eq_reflexive(ds));
  Theorem sameLength=logic_eq_symmetry(list(s,"list-length-normalized",r,Y,g));
  sameLength=fol_align_conclusion(sameLength,eq_value(unary(len,r),unary(len,unary(norm,r))));
  Theorem same=bool_implications_conjoin(sameDisk,sameLength);
  Theorem comparison=bool_implications_conjoin(originalPatch,
    bool_implications_conjoin(newPatch,bool_implications_conjoin(same,below)));
  Theorem less=snip_apply_patch(s,fact(s,"patch-replacement-smaller",P,Q,g),comparison,set_in(current,old));
  Theorem smallerMaps=logic_and_right(logic_and_right(minimalShape));
  return apply(fol_all_eliminate(smallerMaps,sew),bool_implications_conjoin(newEligible,less));
}

static Theorem snip_replacement_colorable_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-minimal-connected","map-snip-disk-valid","map-snip-disk-edge-cycle",
    "map-snip-disk-component","map-connected-from-singleton","map-snip-planarity","map-snip-disk-precubic",
    "map-snip-disk-plain-off-seam","map-snip-patch-valid","map-sew-patch-valid","patch-bridgeless-sides",
    "patch-planar-from-sides","patch-bridgeless-from-sides","patch-plain","patch-precubic","patch-replacement-smaller"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},
    {require_map_snip_patch(s),0,2},{require_map_sew_patch(s),0,2},{require_map_sew_map(s),0,2},
    {require_map_eligible(s),0,1},{require_map_minimal_counterexample(s),0,1},{require_is_finite_map(s),0,1},
    {require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_precubic(s),0,1},
    {require_map_bridgeless(s),0,1},{require_map_connected(s),0,1},{require_map_quasicubic(s),0,2},
    {require_map_chordless_edge_boundary(s),0,2},{require_map_simple_edge_cycle(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_node_perimeter(s),0,2},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_graph_apply(s),0,2},{require_function_image(s),0,1},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_nat_cardinality(s),0,1},
    {require_map_colorable(s),0,1},{four_color_patch_require(s,PATCH_VALID),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(snip_replacement_prepared(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_replacement_trace_hit(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,m=p0(X),r=p1(X),eligible=require_map_eligible(s);
  Symbol disk=term(require_map_snip_disk(s),m,r),side=pair(disk,r);
  Symbol sew=term(require_map_sew_map(s),side,Y),patch=term(require_map_sew_patch(s),side,Y);
  Theorem old=logic_and_left(input),repl=logic_and_right(input),bounds=logic_and_left(logic_and_right(repl));
  Theorem valid=logic_and_left(old),minimal=logic_and_left(logic_and_right(old)),simple=logic_and_left(logic_and_right(logic_and_right(old)));
  Theorem data=fol_rewrite(minimal,opened(require_map_minimal_counterexample(s),m,m));
  Theorem planar=logic_and_left(fol_rewrite(logic_and_left(data),opened(eligible,m,m)));
  Theorem base=bool_implications_conjoin(valid,bool_implications_conjoin(planar,simple));
  Theorem diskValid=logic_and_left(apply(fact(s,"map-snip-disk-valid",X,Y,g),base));
  Theorem diskCycle=apply(fact(s,"map-snip-disk-edge-cycle",X,Y,g),base);
  Theorem patchValid=snip_replacement_patch(s,side,diskValid,diskCycle,logic_and_left(repl),
    logic_and_left(bounds),logic_and_right(bounds));
  Theorem colorable=apply(fact(s,"map-snip-replacement-colorable",X,Y,g),input);
  Symbol want=eq_value(unary(require_map_colorable(s),sew),goal);
  Theorem traces=snip_apply_patch(s,fact(s,"patch-colorability-trace-families",patch,Y,g),patchValid,want);
  return rewrite(colorable,traces);
}

static Theorem snip_replacement_trace_hit_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-valid","map-snip-disk-edge-cycle","map-sew-patch-valid",
    "map-snip-replacement-colorable","patch-colorability-trace-families"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_sew_patch(s),0,2},
    {require_map_sew_map(s),0,2},{require_map_colorable(s),0,1},{require_map_trace_family(s),0,2},
    {require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},{require_map_planar(s),0,1},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_list_rotate_once(s),0,1},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{four_color_patch_require(s,PATCH_VALID),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(snip_replacement_trace_hit(s,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
