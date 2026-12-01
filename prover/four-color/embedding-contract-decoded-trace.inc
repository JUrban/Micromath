static Theorem encoding_occurrence_coloring(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,b=context.Bvar0,data=p0(X),ambient=p1(X),a=p0(ambient),ds=p0(data);
  Symbol m=unary(four_color_structure_require(s,SC_MAP),ds),r=diagram_structure_field(ds,SC_RING);
  Symbol cc=diagram_structure_field(ds,SC_CONTRACT),source=pair(m,r),occ=pair(source,ambient);
  Symbol code=p0(p1(p1(p1(data)))),diagram=unary(require_diagram_decode(s),code);
  Symbol premises=require_encoding_occurrence_premises(s);
  Theorem given=logic_and_left(input),base=logic_and_right(input),occurs=logic_and_left(base),minimal=logic_and_right(base);
  Theorem check=logic_and_left(fol_rewrite(given,opened(premises,data,data)));
  Theorem contract=apply(fact(s,"structure-map-contract",ds,Y,g),check);
  Theorem aValid=apply(fact(s,"embedding-occurs-ambient-valid",source,ambient,g),occurs);
  Theorem aContract=apply(fact(s,"embedding-occurs-ambient-valid-contract",occ,cc,g),bool_implications_conjoin(base,contract));
  Symbol selected=term(require_map_occurrence_contract(s),occ,cc);
  Theorem aGuard=bool_implications_conjoin(aValid,bool_implications_conjoin(minimal,aContract));
  Theorem some=apply(fact(s,"map-valid-contract-coloring",pair(a,boolean.False),selected,g),aGuard);
  Symbol k=fol_witness(get_thm(some)->y,true),c=pair(cc,k);
  Theorem colors=fol_exists_eliminate(some);
  Theorem conditions=bool_implications_conjoin(occurs,bool_implications_conjoin(minimal,bool_implications_conjoin(contract,colors)));
  Theorem sourceColor=apply(fact(s,"embedding-occurs-contract-source-coloring",occ,c,g),conditions);
  Theorem exterior=apply(fact(s,"embedding-occurs-contract-exterior-trace",occ,c,g),conditions);
  Symbol ks=term(require_map_occurrence_contract_source_coloring(s),occ,k);
  Symbol kd=term(require_encoding_contract_graph_coloring(s),data,ks);
  Theorem graph=apply(fact(s,"encoding-contract-graph-coloring",data,ks,g),bool_implications_conjoin(given,sourceColor));
  Symbol label=unary(require_encoding_map_face_names(s),data),labeling=require_map_diagram_labeling(s);
  Theorem labels=apply(fact(s,"encoding-diagram-labeling",data,Y,g),given);
  Theorem fields=fol_rewrite(labels,opened(labeling,source,pair(diagram,label)));
  Theorem ring=logic_and_right(logic_and_right(fields));
  DiagramColor v={.s=s,.g=g,.m=m,.r=r,.diagram=diagram,.labels=label,.h=kd,.H=ks,
    .at=require_graph_apply(s),.clamp=require_to_four_color(s),.image=require_function_image(s),
    .graph=require_function_graph(s),.norm=require_to_list(s),.len=require_list_length(s),.map=require_list_map(s),
    .darts=unary(require_map_darts(s),m),.colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),.trace=require_color_trace(s),
    .cover=logic_and_left(fields),.mappedRing=ring};
  Theorem size;
  Theorem trace=diagram_source_trace(&v,logic_and_right(graph),&size);
  Symbol outer=unary(require_map_occurrence_decoded_exterior(s),occ);
  Theorem family=move_point(outer,logic_and_left(exterior),trace);
  Symbol ringOp=require_diagram_code_ring(s),space=require_trace_space(s);
  Theorem native=exact(g,proof_diagonal_congruence(boolean.P1,opened(require_diagram_decode(s),code,code)));
  native=fol_align_conclusion(native,eq_value(p1(diagram),unary(ringOp,code)));
  Theorem n=chain(logic_eq_symmetry(size),fol_object_congruence(native,unary(v.len,b)));
  Symbol t=term(require_diagram_trace(s),diagram,kd),old=unary(space,unary(v.len,r));
  Theorem atSpace=move_point(old,logic_and_right(exterior),trace);
  Theorem member=move_set(t,atSpace,fol_object_congruence(n,unary(space,b)));
  Theorem proof=bool_implications_conjoin(logic_and_left(graph),bool_implications_conjoin(family,member));
  return fol_exists_intro(goal,kd,proof);
}

static Theorem encoding_occurrence_coloring_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"structure-map-contract","embedding-occurs-ambient-valid","embedding-occurs-ambient-valid-contract",
    "map-valid-contract-coloring","embedding-occurs-contract-source-coloring","embedding-occurs-contract-exterior-trace",
    "encoding-contract-graph-coloring","encoding-diagram-labeling","boundary-color-word","boundary-color-value"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const lists[]={"list-map-value","list-map-valid","list-map-length","list-length-normalized","list-length-valid",
    "to-list-valid","to-list-identity"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_apply_range(X,Y);
  FolOperator ops[]={{require_encoding_occurrence_premises(s),0,1},{four_color_structure_require(s,SC_CHECK),0,1},
    {four_color_structure_require(s,SC_MAP),0,1},{require_map_configuration_occurs(s),0,2},
    {require_map_minimal_counterexample(s),0,1},{require_is_finite_map(s),0,1},{require_map_valid_contract(s),0,2},
    {require_map_contract_coloring(s),0,2},{require_map_occurrence_contract(s),0,2},
    {require_map_occurrence_contract_source_coloring(s),0,2},{require_encoding_contract_graph_coloring(s),0,2},
    {require_diagram_decode(s),0,1},{require_diagram_code_graph(s),0,1},{require_diagram_code_ring(s),0,1},
    {require_map_diagram_labeling(s),0,2},{require_encoding_map_face_names(s),0,1},{require_graph_contract_coloring(s),0,2},
    {four_color_encoding_require(s,AD_CONTRACT_SET),0,1},{require_map_occurrence_decoded_exterior(s),0,1},
    {require_map_darts(s),0,1},{require_diagram_trace(s),0,2},{require_trace_space(s),0,1},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_function_image(s),0,1},
    {require_to_four_color(s),0,1},{require_is_color_word(s),0,1},{require_color_trace(s),0,1},
    {require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_map(s),2,2},
    {four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(encoding_occurrence_coloring(s,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
