static Theorem primal_normalized_distinct(Symbol graph,Symbol map,Theorem primalProof,Symbol all) {
  DefinitionState *s=topology_state;
  Symbol primal=require_drawn_primal_map(s),normalD=require_map_darts(s),normalE=require_map_edge(s),
    normalN=require_map_node(s),orbit=require_finite_orbit(s),b=context.Bvar0;
  Theorem record=fol_rewrite(primalProof,topology_opened(primal,graph,map));
  Theorem valid=logic_and_left(record),tail=logic_and_right(record);
  Theorem incidence=logic_and_left(logic_and_right(logic_and_right(tail)));
  Theorem identity=node_named_law("to-finite-map-identity",map,Y,valid);
  Symbol d=fol_witness(all,false);
  ThmBody row=topology_application(get_thm(fol_evaluate(d,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(get_thm(valid)->x,row.x);
  identity=logic_weaken(g,identity);
  Theorem carrier=primal_field(normalD,fst(b),map,identity);
  Theorem edge=primal_field(normalE,fst(snd(b)),map,identity);
  Theorem node=primal_field(normalN,fst(snd(snd(b))),map,identity);
  Theorem onRaw=replace_set(d,logic_and_right(logic_assume(g)),carrier);
  Theorem edges=guarded_all_at(incidence,d,onRaw);
  Theorem separate=logic_and_right(logic_and_right(logic_and_right(edges)));
  Theorem space=logic_eq_congruence(boolean.Pair,carrier,node);
  Theorem toEdge=fol_object_congruence(edge,at(b,ctx_lift(d)));
  Theorem change=logic_eq_symmetry(logic_eq_congruence(boolean.Pair,space,toEdge));
  Symbol different=neg(eq_value(term(orbit,fst(b),ctx_lift(d)),term(orbit,fst(b),snd(b))));
  Theorem translated=rewrite(separate,fol_object_congruence(change,different));
  return fol_all_intro(all,logic_curry(topology_matched(translated,row.y)));
}

static Theorem drawn_primal_eligible(Symbol graph,Symbol map,Theorem primal,Theorem planar) {
  DefinitionState *s=topology_state;
  Theorem def=topology_opened(require_drawn_primal_map(s),graph,map);
  Theorem data=fol_rewrite(primal,def);
  Theorem finite=logic_and_left(data),plain=logic_and_left(logic_and_right(data));
  Theorem law=four_color_finitary_fact(s,"occurrence-cone-dual-eligible",map,Y);
  ThmBody rule=topology_application(get_thm(law)->f,boolean.Impl);
  ThmBody pair0=topology_application(rule.x,boolean.And), pair1=topology_application(pair0.y,boolean.And);
  Symbol every=topology_application(pair1.y,boolean.And).y;
  Theorem distinct=primal_normalized_distinct(graph,map,primal,every);
  return apply(conjoin(finite,conjoin(plain,conjoin(planar,distinct))),law);
}

static Theorem public_palette(DefinitionState *s,Symbol g) {
  Symbol two=four_color_replacement_ordinal(s,2),colors=require_four_colors(s);
  Theorem natural=logic_from_truth(g,four_color_ordinal_literal_natural(s,2));
  Theorem amount=arithmetic_natural_add_two(s,natural);
  Theorem palette=topology_exact_under(g,topology_opened(colors,colors,colors));
  NumeralProver *numerals=numeral_prover_begin(s);
  Theorem numeral=numeral_prove_add(numerals,two,two);
  Theorem result=topology_equal_chain(palette,topology_equal_chain(amount,topology_exact_under(g,numeral)));
  numeral_prover_end(numerals);
  return result;
}

static Theorem four_color_from_combinatorial(void) {
  DefinitionState *s=topology_state;
  const char *topology[]={"finite-drawn-graph-euler-map","drawn-primal-cone-coloring"};
  for(size_t i=0;i<sizeof(topology)/sizeof(*topology);++i)
    (void)require_topology_theorem(s,jordan_challenge(topology[i]));
  const char *finite[]={"occurrence-cone-dual-eligible","graph-chromatic-bound","to-finite-map-identity"};
  for(size_t i=0;i<sizeof(finite)/sizeof(*finite);++i)(void)four_color_finitary_fact(s,finite[i],X,Y);
  (void)four_color_ordinal_literal_natural(s,4);
  Symbol comb=require_combinatorial_four_color(s),formal=definition_require(s,&four_color_challenge("four-color")->recipe),
    plane=require_finite_planar_graph(s),planarGraph=require_planar_graph(s),finiteGraph=require_finite_graph(s),
    embed=require_plane_graph_embedding(s),primal=require_drawn_primal_map(s),planar=require_map_planar(s),
    dualCtor=require_occurrence_cone_dual(s),eligible=require_map_eligible(s),colorable=require_map_colorable(s),
    graphColor=require_graph_coloring(s),mapColor=require_map_coloring(s),valid=require_is_finite_map(s),
    palette=require_four_colors(s),degree=require_chromatic_number(s),le=require_integer_le(s);
  FolOperator operators[]={{comb,0,0},{formal,0,1},{plane,0,1},{planarGraph,0,1},{finiteGraph,0,1},{embed,0,2},
    {primal,0,2},{planar,0,1},{dualCtor,0,1},{eligible,0,1},{colorable,0,1},{graphColor,0,2},{mapColor,0,2},
    {valid,0,1},{require_map_plain(s),0,1},{require_simple_graph(s),0,1},{degree,0,1},{le,0,2},{require_natural(s),0,1},
    {require_graph_apply(s),0,2},{require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_edge(s),0,1},
    {require_finite_orbit(s),0,2},{require_to_finite_map(s),0,1},{require_map_component(s),0,2},{require_map_restriction(s),0,2}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);
  ThmBody statement=law("four-color-from-combinatorial");
  Theorem public=topology_opened(formal,X,X);
  ThmBody premise=topology_application(get_thm(public)->f,boolean.Impl);
  Symbol g=both(statement.x,premise.x);
  Theorem input=logic_assume(g),assumed=logic_and_left(input),drawing=logic_and_right(input);
  Theorem planarData=fol_rewrite(drawing,topology_opened(plane,X,X));
  Theorem original=logic_and_left(planarData),plan=logic_and_right(planarData);
  Theorem exists=fol_rewrite(plan,topology_opened(planarGraph,X,X));
  Symbol embedding=fol_witness(get_thm(exists)->y,true);
  Theorem witness=fol_exists_eliminate(exists);
  Theorem found=topology_implication("finite-drawn-graph-euler-map",X,embedding,conjoin(original,witness));
  Symbol map=fol_witness(get_thm(found)->y,true),dual=unary(dualCtor,map);
  Theorem maps=fol_exists_eliminate(found), pr=logic_and_left(maps),prPlan=logic_and_left(logic_and_right(maps));
  Theorem good=logic_and_right(drawn_primal_eligible(X,map,pr,prPlan));
  Theorem theorem=fol_rewrite(assumed,topology_opened(comb,comb,comb));
  Theorem canColor=guarded_all_at(theorem,dual,good);
  Theorem someColor=fol_rewrite(canColor,topology_opened(colorable,dual,dual));
  Symbol coloring=fol_witness(get_thm(someColor)->y,true);
  Theorem c=fol_exists_eliminate(someColor);
  Theorem simple=logic_and_left(fol_rewrite(original,topology_opened(finiteGraph,X,X)));
  Theorem assigned=topology_implication("drawn-primal-cone-coloring",X,pair(map,coloring),conjoin(simple,conjoin(pr,c)));
  Symbol assignment=fol_witness(get_thm(assigned)->y,true);
  Theorem proper=fol_exists_eliminate(assigned);
  Theorem natural=logic_from_truth(g,four_color_ordinal_literal_natural(s,4));
  natural=topology_matched(natural,unary(require_natural(s),palette));
  Theorem bound=node_named_law("graph-chromatic-bound",X,pair(palette,assignment),conjoin(natural,proper));
  Theorem paletteEq=public_palette(s,g);
  Theorem order=fol_object_congruence(paletteEq,term(le,ctx_lift(unary(degree,X)),context.Bvar0));
  Theorem publicBound=rewrite(logic_and_right(bound),order);
  Theorem conditional=logic_curry(topology_matched(publicBound,premise.y));
  Theorem result=fol_rewrite_reverse(conditional,public);
  result=topology_matched(result,statement.y);
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return result;
}
