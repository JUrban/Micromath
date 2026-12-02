typedef struct {
  EarMap primal;
  Symbol dual, coloring, vertices, edges, palette, clamp, assignment, body, three;
  Symbol darts, edge, node;
  Theorem simple, primalPlain, given, rows, edgeDarts, carrier, dualColor, dualRows;
  Theorem field[3], dualCarrier;
} PrimalColors;

static Symbol primal_color(const PrimalColors *p,Symbol dart) {
  return unary(p->clamp,at(p->coloring,pair(dart,boolean.False)));
}

static Symbol outgoing_body(Symbol vertex) {
  return eq_value(fst(context.Bvar0),ctx_lift(vertex));
}

static Symbol outgoing_set(const PrimalColors *p,Symbol vertex) {
  return set_select(p->primal.d,outgoing_body(vertex));
}

/* A color representative is chosen from the checked outgoing fiber. */
static Symbol primal_coloring_body(const PrimalColors *p) {
  DefinitionState *s=topology_state;
  Symbol b=context.Bvar0,rep=set_select(ctx_lift(p->primal.d),outgoing_body(b));
  Symbol choice=set_nonempty_witness(rep),live=neg(eq_value(rep,boolean.False));
  Symbol value=term(require_graph_apply(s),ctx_lift(p->coloring),pair(choice,boolean.False));
  return unary(p->clamp,ite(live,value,boolean.False));
}

static Theorem primal_color_pair(const PrimalColors *p,Symbol dart,Theorem live) {
  Symbol g=get_thm(live)->x,z=pair(dart,boolean.False),d=unary(p->darts,p->dual);
  Symbol old=unary(p->darts,p->primal.map);
  Theorem same=eq_under(g,z),tag=logic_from_truth(g,proof_equation(four_color_ordinal_literal_member(topology_state,0,3)));
  Theorem member=replace_set(dart,live,logic_eq_symmetry(logic_weaken(g,p->field[0])));
  Theorem product=fol_rewrite_reverse(conjoin(same,conjoin(member,tag)),set_product_membership(z,old,p->three));
  return topology_matched(replace_set(z,product,logic_eq_symmetry(logic_weaken(g,p->dualCarrier))),set_in(z,d));
}

static Theorem condition_true(Theorem p) {
  Symbol test=get_thm(p)->y;
  Theorem rounded=logic_proposition(test);
  Theorem unfold=proof_congruence(equality_axioms.Eq,rounded,proof_refl(boolean.True));
  Theorem exact=proof_trans(unfold,proof_trans(eq_round_true(test),proof_symm(rounded)));
  return fol_rewrite_reverse(p,exact);
}

static Theorem primal_vertex_value(const PrimalColors *p,Symbol vertex,Symbol dart,Theorem live,Theorem tail,Theorem vertexIn) {
  DefinitionState *s=topology_state;
  Symbol g=get_thm(live)->x,d=p->primal.d,z=pair(dart,boolean.False),r=outgoing_set(p,vertex);
  Symbol choose=set_nonempty_witness(r),a=pair(choose,boolean.False),read=at(p->coloring,a);
  Theorem known=fol_rewrite_reverse(conjoin(live,tail),evaluated_selection(d,outgoing_body(vertex),dart));
  Theorem nonempty=set_member_nonempty(r,dart,known);
  Theorem selected=apply(nonempty,set_nonempty_member(r));
  Theorem representative=fol_rewrite(selected,evaluated_selection(d,outgoing_body(vertex),choose));
  Theorem choiceLive=logic_and_left(representative);
  Theorem sameTail=topology_equal_chain(logic_and_right(representative),logic_eq_symmetry(tail));
  Theorem rootRows=guarded_all_at(p->rows,dart,live);
  Theorem fiber=logic_and_left(logic_and_right(logic_and_right(rootRows)));
  Symbol normalizedD=unary(p->darts,p->primal.map),normalizedN=unary(p->node,p->primal.map),b=context.Bvar0;
  Symbol oldOrbit=map_orbit(normalizedD,normalizedN,dart),rawOrbit=map_orbit(d,p->primal.n,dart);
  Theorem normPair=logic_eq_congruence(boolean.Pair,logic_weaken(g,p->field[0]),logic_weaken(g,p->field[2]));
  Theorem orbit=fol_object_congruence(normPair,term(require_finite_orbit(s),b,ctx_lift(dart)));
  orbit=topology_matched(orbit,eq_value(oldOrbit,rawOrbit));
  fiber=topology_equal_chain(orbit,fiber);
  Theorem member=fol_rewrite_reverse(conjoin(choiceLive,sameTail),evaluated_selection(d,same_tail_body(dart),choose));
  member=replace_set(choose,member,logic_eq_symmetry(fiber));

  Theorem typed=conjoin(logic_weaken(g,p->primal.valid),logic_weaken(g,p->primalPlain));
  Theorem sourceLive=replace_set(dart,live,logic_eq_symmetry(logic_weaken(g,p->field[0])));
  Theorem coneFaces=node_named_law("occurrence-cone-dual-faces",p->primal.map,dart,conjoin(typed,sourceLive));
  Theorem first=logic_and_left(coneFaces);
  ThmBody eq=topology_application(get_thm(first)->y,equality_axioms.Eq);
  ThmBody sel=topology_application(eq.y,require_select(s));
  Symbol shape=get_thm(fol_evaluate(a,sel.y))->f;
  ThmBody options=topology_application(shape,boolean.Or);
  Theorem tagged=logic_or_intro(conjoin(eq_under(g,boolean.False),member),options.y,false);
  Theorem selection=fol_rewrite_reverse(conjoin(primal_color_pair(p,choose,choiceLive),tagged),evaluated_selection(sel.x,sel.y,a));
  Theorem inFace=replace_set(a,selection,logic_eq_symmetry(first));
  Symbol faceOrbit=require_map_face_orbit(s);
  inFace=fol_rewrite_reverse(inFace,proof_congruence(sets.In,proof_refl(a),topology_opened(faceOrbit,p->dual,z)));
  Theorem inD=primal_color_pair(p,dart,live);
  Theorem sameColor=node_named_law("map-coloring-face-orbit",pair(p->dual,p->coloring),pair(z,a),
      conjoin(logic_weaken(g,p->given),conjoin(inD,inFace)));

  Theorem label=topology_finite_label_value(p->vertices,p->body,vertex,vertexIn);
  Theorem whenLive=condition_true(nonempty);
  Theorem start=fol_object_congruence(whenLive,unary(p->clamp,ite(b,ctx_lift(read),boolean.False)));
  Theorem chooseColor=topology_exact_under(g,proof_diagonal_congruence(p->clamp,ite_true(read,boolean.False)));
  return topology_equal_chain(label,topology_equal_chain(start,topology_equal_chain(chooseColor,sameColor)));
}

static Theorem primal_color_edge(const PrimalColors *p,Symbol all) {
  Symbol w=fol_witness(all,false),u=fst(w),v=snd(w),d=pair(u,v),r=pair(v,u),z=pair(d,boolean.False),b=context.Bvar0;
  ThmBody clause=topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(get_thm(p->simple)->x,clause.x);
  Theorem edgeIn=logic_and_right(logic_assume(g));
  Theorem original=guarded_all_at(p->edgeDarts,w,edgeIn),dLive=logic_and_left(original),rLive=logic_and_right(original);
  Theorem canonical=replace_set(d,dLive,logic_weaken(g,p->carrier));
  canonical=logic_and_left(fol_rewrite(canonical,drawn_dart_member(d,p->vertices,p->edges)));
  Theorem coordinates=logic_and_right(fol_rewrite(canonical,set_product_membership(d,p->vertices,p->vertices)));
  Theorem uIn=topology_matched(logic_and_left(coordinates),set_in(u,p->vertices));
  Theorem vIn=topology_matched(logic_and_right(coordinates),set_in(v,p->vertices));
  Theorem uColor=primal_vertex_value(p,u,d,dLive,topology_matched(eq_under(g,u),eq_value(fst(d),u)),uIn);
  Theorem vColor=primal_vertex_value(p,v,r,rLive,topology_matched(eq_under(g,v),eq_value(fst(r),v)),vIn);

  Symbol edge=unary(p->edge,p->dual),dualMate=at(edge,z);
  Theorem mate=logic_and_left(guarded_all_at(p->rows,d,dLive));
  Theorem normalized=fol_object_congruence(logic_weaken(g,p->field[1]),at(b,ctx_lift(d)));
  Theorem originalMate=topology_equal_chain(normalized,mate);
  Theorem inOld=replace_set(d,dLive,logic_eq_symmetry(logic_weaken(g,p->field[0])));
  Theorem steps=guarded_all_at(p->dualRows,d,inOld);
  Theorem edgeStep=logic_and_left(logic_and_left(steps));
  Theorem same=fol_object_congruence(originalMate,pair(b,boolean.False));
  Theorem mateTag=topology_equal_chain(edgeStep,same);
  Theorem read=fol_object_congruence(mateTag,unary(p->clamp,at(ctx_lift(p->coloring),b)));
  Symbol leftColor=primal_color(p,d),rightColor=primal_color(p,r);
  Symbol edgeColor=unary(p->clamp,at(p->coloring,dualMate));
  Theorem proper=logic_and_right(guarded_all_at(p->dualColor,z,primal_color_pair(p,d,dLive)));
  Theorem bridge=fol_object_congruence(topology_matched(read,eq_value(edgeColor,rightColor)),neg(eq_value(b,ctx_lift(leftColor))));
  proper=rewrite(proper,bridge);
  Theorem order=proof_diagonal_congruence(boolean.Not,eq_symmetric_values(rightColor,leftColor));
  proper=fol_rewrite(proper,order);
  Theorem colors=logic_eq_symmetry(logic_eq_congruence(boolean.Pair,uColor,vColor));
  proper=rewrite(proper,fol_object_congruence(colors,neg(eq_value(fst(b),snd(b)))));
  return fol_all_intro(all,logic_curry(topology_matched(proper,clause.y)));
}

static Theorem primal_color_range(const PrimalColors *p) {
  DefinitionState *s=topology_state;
  Symbol g=get_thm(p->simple)->x;
  Theorem rule=fun_graph_range_subset(s,p->vertices,p->body,p->palette);
  Symbol all=get_thm(rule)->x,x=fol_witness(all,false);
  ThmBody row=topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),value=get_thm(fol_value(x,p->body))->f;
  ThmBody app=topology_application(value,p->clamp);
  Theorem in=logic_from_truth(h,four_color_member(s,app.x));
  Theorem allValues=fol_all_intro(all,logic_curry(topology_matched(in,row.y)));
  Theorem range=apply(allValues,rule);
  Theorem shape=topology_opened(require_function_image(s),p->assignment,p->assignment);
  return fol_rewrite_reverse(range,proof_congruence(sets.Subset,shape,proof_refl(p->palette)));
}

static Theorem drawn_primal_cone_coloring(void) {
  DefinitionState *s=topology_state;
  const char *names[]={"occurrence-cone-dual-fields","occurrence-cone-dual-faces","map-coloring-face-orbit","to-finite-map-identity"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  (void)four_color_member(s,X);
  (void)fun_graph_range_subset(s,X,Y,require_four_colors(s));
  Symbol graphColor=require_graph_coloring(s),mapColor=require_map_coloring(s),primal=require_drawn_primal_map(s),
    ctor=require_occurrence_cone_dual(s),field=require_occurrence_cone_dual_fields(s),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),valid=require_is_finite_map(s),
    plain=require_map_plain(s),clamp=require_to_four_color(s),orbit=require_finite_orbit(s),simple=require_simple_graph(s);
  FolOperator operators[]={{graphColor,0,2},{mapColor,0,2},{primal,0,2},{ctor,0,1},{field,0,2},
    {darts,0,1},{edge,0,1},{node,0,1},{face,0,1},{valid,0,1},{plain,0,1},{clamp,0,1},{orbit,0,2},
    {require_map_face_orbit(s),0,2},{require_to_finite_map(s),0,1},{require_graph_apply(s),0,2},
    {require_function_graph(s),2,2},{require_function(s),0,1},{require_function_domain(s),0,1},
    {require_function_image(s),0,1},{require_select(s),2,2},{sets.CartProd,0,2},{simple,0,1}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  ThmBody statement=law("drawn-primal-cone-coloring");
  Symbol g=statement.x,map=fst(Y),colors=snd(Y),dual=unary(ctor,map);
  Theorem input=logic_assume(g),rest=logic_and_right(input),m=logic_and_left(rest),given=logic_and_right(rest);
  Theorem raw=fol_rewrite(m,topology_opened(primal,X,map));
  Theorem oldValid=logic_and_left(raw),details=logic_and_right(raw),oldPlain=logic_and_left(details);
  details=logic_and_right(details);
  Theorem carrier=logic_and_left(details),tail=logic_and_right(details),rows=logic_and_left(tail);
  Theorem edgeDarts=logic_and_right(logic_and_right(tail));
  PrimalColors p={.primal=ear_map_view(map,oldValid),.dual=dual,.coloring=colors,.vertices=fst(X),.edges=snd(X),
    .palette=require_four_colors(s),.three=four_color_replacement_ordinal(s,3),.clamp=clamp,.darts=darts,.edge=edge,
    .node=node,.simple=logic_and_left(input),.primalPlain=oldPlain,.given=given,.rows=rows,.edgeDarts=edgeDarts,
    .carrier=carrier};
  p.body=primal_coloring_body(&p);
  p.assignment=fun_graph(s,p.vertices,p.body);
  p.dualColor=fol_rewrite(given,topology_opened(mapColor,dual,colors));
  Theorem fields=node_named_law("occurrence-cone-dual-fields",map,Y,conjoin(oldValid,oldPlain));
  fields=fol_rewrite(fields,topology_opened(field,map,dual));
  p.dualCarrier=logic_and_left(logic_and_right(fields));
  p.dualRows=logic_and_right(logic_and_right(fields));
  Theorem normalized=node_named_law("to-finite-map-identity",map,Y,oldValid);
  p.field[0]=primal_field(darts,fst(context.Bvar0),map,normalized);
  p.field[1]=primal_field(edge,fst(snd(context.Bvar0)),map,normalized);
  p.field[2]=primal_field(node,fst(snd(snd(context.Bvar0))),map,normalized);

  Theorem def=topology_opened(graphColor,X,pair(p.palette,p.assignment));
  ThmBody shape=topology_application(get_thm(def)->f,boolean.And);
  for(unsigned i=0;i<3;++i)shape=topology_application(shape.y,boolean.And);
  Theorem proper=primal_color_edge(&p,shape.y);
  Theorem isFunction=logic_from_truth(g,proof_equation(fun_graph_function(s,p.vertices,p.body)));
  isFunction=fol_rewrite_reverse(isFunction,topology_opened(require_function(s),p.assignment,p.assignment));
  Theorem domain=logic_from_truth(g,proof_equation(fun_graph_domain(s,p.vertices,p.body)));
  Theorem namedDomain=topology_exact_under(g,topology_opened(require_function_domain(s),p.assignment,p.assignment));
  domain=topology_equal_chain(namedDomain,domain);
  Theorem checked=conjoin(p.simple,conjoin(isFunction,conjoin(domain,conjoin(primal_color_range(&p),proper))));
  Theorem record=fol_rewrite_reverse(topology_matched(checked,get_thm(def)->f),def);
  Theorem result=fol_exists_intro(statement.y,p.assignment,record);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return result;
}
