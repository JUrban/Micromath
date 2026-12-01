static Theorem snip_color_row(const DiskRegion *v,Symbol k,Symbol x,Theorem coloring,Theorem in){
  Symbol g=get_thm(in)->x,op=require_map_coloring(v->s);
  Theorem def=opened(op,v->m,k);
  Theorem all=fol_rewrite(logic_weaken(g,coloring),def);
  return apply(fol_all_eliminate(all,x),in);
}

static Theorem snip_color_orbit(const DiskRegion *v,Symbol k,Symbol x,Symbol y,Theorem given,Theorem contractRows){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x,b=context.Bvar0;
  Symbol clamp=require_to_four_color(s),body=unary(clamp,term(v->at,ctx_lift(k),b));
  Symbol graph=term(require_function_graph(s),v->darts,body);
  SnipFaceSpace space=snip_face_space(v,g);
  Theorem coloring=logic_and_left(given),rest=logic_and_right(given),xIn=logic_and_left(rest),yFace=logic_and_right(rest);
  Theorem yRaw=move_set(y,yFace,exact(g,snip_face_view(&space,x)));
  Theorem below=fact(s,"orbit-subset",space.space,x,g);
  Theorem yIn=disk_bounded_member(y,term(space.orbit,space.space,x),v->darts,below,yRaw);
  Theorem law=fact(s,"orbit-invariant",space.space,pair(graph,x),g);
  ThmBody pre=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And);
  Symbol all=view(pre.y,boolean.And).y,z=fol_witness(all,false),fz=term(v->at,v->face,z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem live=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(z,v->darts));
  Theorem next=snip_closed_value(v,v->darts,v->face,z,space.closed,live);
  Theorem first=graph_body_value(s,graph,fz,next),current=graph_body_value(s,graph,z,live);
  Theorem values=contractRows?apply(fol_all_eliminate(logic_weaken(h,contractRows),z),live):
    logic_and_left(snip_color_row(v,k,z,coloring,live));
  Theorem eq=chain(chain(first,values),logic_eq_symmetry(current));
  Theorem invariant=fol_all_intro(all,logic_curry(fol_align_conclusion(eq,row.y)));
  Theorem result=apply(law,bool_implications_conjoin(space.closed,bool_implications_conjoin(xIn,invariant)));
  Theorem same=apply(fol_all_eliminate(result,y),yRaw);
  return chain(chain(logic_eq_symmetry(graph_body_value(s,graph,y,yIn)),same),graph_body_value(s,graph,x,xIn));
}

static Theorem map_coloring_face_orbit_theorem(DefinitionState *s,Symbol target,bool contract){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-permutations","permutation-closed-carrier","orbit-invariant","orbit-subset"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  if(contract)(void)four_color_finitary_fact(s,"contract-coloring-face",X,Y);
  (void)fun_graph_value(s,X,Y,X);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},{require_map_coloring(s),0,2},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_to_four_color(s),0,1},
    {require_map_contract_coloring(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  size_t count=sizeof(ops)/sizeof(*ops)-(contract?0:1);
  fol_operators_begin(folds,count,ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(rule.x),rows=0;
  Symbol record=p0(X),k=p1(X);
  if(contract)rows=apply(fact(s,"contract-coloring-face",record,k,rule.x),logic_and_left(input));
  DiskRegion v=disk_region(s,contract?p0(record):record,boolean.False);
  Theorem result=fol_align_conclusion(snip_color_orbit(&v,k,p0(Y),p1(Y),input,rows),rule.y);
  fol_operators_end(folds,count);
  return theory_scratch_return(mark,result);
}
