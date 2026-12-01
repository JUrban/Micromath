static Theorem sew_euler_component(DefinitionState *s,Symbol m,Symbol word,Theorem connected,Theorem nonempty,Theorem cycle,bool rem){
  Symbol g=get_thm(connected)->x,normal=require_to_list(s),at=require_graph_apply(s),image=require_function_image(s);
  Symbol w=unary(normal,word),z=term(at,w,boolean.False),D=unary(require_map_darts(s),m),R=unary(image,w);
  Theorem in=list_index_range(s,w,boolean.False,list(s,"to-list-valid",word,Y,g),nonempty);
  Symbol shape=rem?require_map_node_perimeter(s):require_map_simple_edge_cycle(s);
  Theorem bound=logic_and_left(fol_rewrite(cycle,opened(shape,m,word)));
  Theorem live=disk_bounded_member(z,R,D,bound,in);
  Theorem connectedAt=apply(fact(s,"map-connected-component",m,z,g),bool_implications_conjoin(connected,live));
  return apply(fact(s,"component-family-singleton",m,z,g),bool_implications_conjoin(live,connectedAt));
}

static Theorem sew_euler_cancel_law(DefinitionState *s,Symbol a,Symbol b,Symbol suffix,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge("int-add-cancel-left");
  Theorem raw=proof_equation(require_arithmetic_theorem(s,c));
  Theorem def=opened(definition_require(s,&c->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(raw,def),pair(a,b),suffix));
}

static Theorem sew_euler_cancel(const SnipEuler *e,Theorem equality){
  DefinitionState *s=e->s;Symbol g=e->g,R=e->right[0],L=e->left[0];
  Symbol suffix=term(e->add,e->two,e->len);
  Theorem r=exact(g,integer_equation(s,"int-add-comm",R,suffix));
  Theorem l=exact(g,integer_equation(s,"int-add-comm",L,suffix));
  Theorem ordered=chain(chain(logic_eq_symmetry(r),equality),l);
  Theorem raw=apply(sew_euler_cancel_law(s,R,L,suffix,g),ordered);
  Theorem right=snip_euler_normalized(e,require_map_euler_right(s),0);
  Theorem left=snip_euler_normalized(e,require_map_euler_left(s),0);
  return chain(chain(logic_eq_symmetry(right),raw),left);
}

static Theorem patch_planarity(DefinitionState *s,Theorem input,bool fromSides){
  Symbol g=get_thm(input)->x,validOp=four_color_patch_require(s,PATCH_VALID);
  Symbol m=unary(four_color_patch_require(s,PATCH_AMBIENT),X),d=unary(four_color_patch_require(s,PATCH_DISK_MAP),X);
  Symbol r=unary(four_color_patch_require(s,PATCH_REMAINDER_MAP),X),bd=unary(four_color_patch_require(s,PATCH_DISK_BOUNDARY),X);
  Symbol br=unary(four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),X),len=require_list_length(s);
  Symbol L=require_map_euler_left(s),R=require_map_euler_right(s),card=require_nat_cardinality(s),fam=require_orbit_family(s);
  Symbol plus=require_integer_add(s),one=boolean.True,zero=boolean.False;
  SnipEuler e={.s=s,.map={m,d,r},.add=plus,.card=card,.one=one,.two=term(plus,one,one),.len=unary(len,bd),.g=g};
  Symbol fields[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  for(unsigned i=0;i<3;++i){
    Symbol target=e.map[i],carrier=unary(require_map_darts(s),target);
    e.darts[i]=unary(card,carrier);
    e.left[i]=unary(L,target);
    e.right[i]=unary(R,target);
    for(unsigned j=0;j<3;++j)e.fields[i][j]=unary(card,term(fam,carrier,unary(fields[j],target)));
  }
  Theorem valid=logic_and_left(input),rest=logic_and_right(input),nonempty=logic_and_left(rest);
  Theorem more=logic_and_right(rest),connected=logic_and_left(more),planar=logic_and_right(more);
  Theorem ambientGuard=bool_implications_conjoin(valid,bool_implications_conjoin(nonempty,connected));
  e.component[0]=apply(fact(s,"patch-connected-components",X,Y,g),ambientGuard);
  Theorem raw=fol_rewrite(valid,opened(validOp,X,X)),structure=logic_and_right(logic_and_right(raw));
  Theorem maps=logic_and_left(raw),sides=logic_and_right(maps);
  e.valid[1]=logic_and_left(sides);e.valid[2]=logic_and_right(sides);
  Theorem cycles=logic_and_left(structure),diskCycle=logic_and_left(cycles),remCycle=logic_and_left(logic_and_right(cycles));
  Theorem lenD=list(s,"list-length-normalized",bd,Y,g),lenR=list(s,"list-length-normalized",br,Y,g);
  Theorem same=apply(fact(s,"patch-boundary-lengths",X,Y,g),valid);
  Theorem together=chain(chain(lenD,logic_eq_symmetry(same)),logic_eq_symmetry(lenR));
  Theorem other=move_set(zero,nonempty,together);
  e.component[1]=sew_euler_component(s,d,bd,logic_and_left(connected),nonempty,diskCycle,false);
  e.component[2]=sew_euler_component(s,r,br,logic_and_right(connected),other,remCycle,true);
  Theorem count=apply(fact(s,"patch-edge-node-count",X,Y,g),bool_implications_conjoin(valid,nonempty));
  Theorem face=apply(fact(s,"patch-face-count",X,Y,g),valid);
  Theorem darts=apply(fact(s,"patch-dart-count",X,Y,g),valid);
  Theorem right=snip_euler_right_sum(&e,logic_and_left(count),logic_and_right(count),face);
  Theorem left=snip_euler_left_sum(&e,darts);
  if(!fromSides){
    FolFold rawDisk,rawRem;
    fol_unfold_begin(&rawDisk,four_color_patch_require(s,PATCH_DISK_MAP));
    fol_unfold_begin(&rawRem,four_color_patch_require(s,PATCH_REMAINDER_MAP));
    Theorem result=snip_euler_planar_sides(&e,right,left,planar);
    fol_fold_end(&rawRem);fol_fold_end(&rawDisk);
    return result;
  }
  Theorem diskPlanar=rewrite(logic_and_left(planar),fact(s,"map-planarity-euler",d,Y,g));
  Theorem remPlanar=rewrite(logic_and_right(planar),fact(s,"map-planarity-euler",r,Y,g));
  Theorem parts=snip_face_count_sum(plus,diskPlanar,remPlanar);
  Theorem sums=chain(chain(logic_eq_symmetry(right),parts),left);
  Theorem result=sew_euler_cancel(&e,sums);
  return rewrite(result,logic_eq_symmetry(fact(s,"map-planarity-euler",m,Y,g)));
}

static Theorem sew_planarity_theorem(DefinitionState *s,Symbol target,bool fromSides){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"patch-connected-components","patch-boundary-lengths","patch-edge-node-count","patch-face-count","patch-dart-count",
    "map-connected-component","component-family-singleton","map-planarity-euler"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const counts[]={"finite-singleton","finite-cardinality","cardinality-singleton"};
  for(unsigned i=0;i<sizeof(counts)/sizeof(*counts);++i)(void)cardinal_truth(s,counts[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-valid","list-length-normalized"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)integer_equation(s,"int-add-assoc",pair(X,Y),Y);(void)integer_equation(s,"int-add-comm",X,Y);
  if(fromSides)(void)sew_euler_cancel_law(s,X,Y,X,boolean.True);
  else{
    (void)four_color_finitary_fact(s,"map-euler-inequality",X,Y);
    (void)integer_le_translate(s,X,Y,X);(void)integer_eq_order(s,X,Y);
  }
  FolOperator ops[]={{require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},{require_map_components(s),0,1},
    {require_map_component(s),0,2},{require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_edge(s),0,1},
    {require_map_face(s),0,1},{require_orbit_family(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_connected(s),0,1},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_integer_add(s),0,2},
    {require_integer_le(s),0,2},
    {require_to_int(s),0,1},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_is_list(s),0,1},
    {require_graph_apply(s),0,2},{require_function_image(s),0,1},{require_map_node_perimeter(s),0,2},{require_map_simple_edge_cycle(s),0,2},
    {four_color_patch_require(s,PATCH_DISK_MAP),0,1},
    {four_color_patch_require(s,PATCH_REMAINDER_MAP),0,1},{four_color_patch_require(s,PATCH_DISK_BOUNDARY),0,1},
    {four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),0,1},{four_color_patch_require(s,PATCH_VALID),0,1}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(patch_planarity(s,logic_assume(rule.x),fromSides),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
