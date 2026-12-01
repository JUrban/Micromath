static Theorem diagram_good_extension(DefinitionState *s,Symbol occurrence,Symbol data,Symbol t,Theorem base,Theorem labeling,Theorem member,Theorem good){
  Symbol g=get_thm(base)->x,b=context.Bvar0,diagram=p0(data),labels=p1(data),ring=p1(p0(occurrence));
  Symbol outer=unary(require_map_occurrence_decoded_exterior(s),occurrence),at=require_graph_apply(s),len=require_list_length(s);
  Theorem fields=fol_rewrite(labeling,opened(require_map_diagram_labeling(s),p0(occurrence),data));
  Theorem ringEq=logic_and_right(logic_and_right(fields));
  Symbol body=term(at,ctx_lift(labels),b);
  Theorem length=chain(fol_object_congruence(ringEq,unary(len,b)),list(s,"list-map-length",ring,body,g));
  Theorem ext=logic_and_right(apply(fact(s,"embedding-occurs-exterior-closed",occurrence,Y,g),base));
  Symbol closed=require_kempe_closed(s);
  Theorem moved=fol_object_congruence(logic_eq_symmetry(length),term(closed,b,ctx_lift(outer)));
  Theorem closure=rewrite(ext,moved);
  Theorem semantic=fol_rewrite(good,opened(require_diagram_good_at_trace(s),diagram,t));
  Theorem all=logic_and_right(semantic);
  return rows_at(all,outer,bool_implications_conjoin(closure,member));
}

static Theorem diagram_good_occurrence(DefinitionState *s,Theorem given){
  Symbol g=get_thm(given)->x,occurrence=p0(X),data=p1(X),source=p0(occurrence),diagram=p0(data),labels=p1(data);
  Symbol m=p0(source),r=p1(source),ambient=p0(p1(occurrence));
  Symbol outer=unary(require_map_occurrence_decoded_exterior(s),occurrence),ext=require_diagram_extension_at_trace(s);
  Theorem base=logic_and_left(given),other=logic_and_right(given),labeling=logic_and_left(other),condition=logic_and_right(other);
  Theorem exists=diagram_good_extension(s,occurrence,data,Y,base,labeling,logic_and_left(condition),logic_and_right(condition));
  Symbol u=fol_witness(get_thm(exists)->y,true);
  Theorem witness=fol_exists_eliminate(exists),extending=logic_and_right(witness),outside=logic_and_left(witness);
  Theorem viewExt=fol_rewrite(extending,opened(ext,diagram,u));
  Theorem graphColors=logic_and_right(viewExt);
  Symbol k=fol_witness(get_thm(graphColors)->y,true);
  Theorem table=fol_exists_eliminate(graphColors);
  Theorem emb=apply(fact(s,"embedding-occurs-patch",source,p1(occurrence),g),logic_and_left(base));
  Theorem valid=apply(fact(s,"embedding-patch-valid",m,r,g),emb);
  Theorem colors=apply(fact(s,"map-diagram-coloring-pullback",pair(source,data),k,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(labeling,logic_and_left(table))));
  Symbol pulled=term(require_map_pullback_diagram_coloring(s),pair(m,labels),k);
  Theorem same=chain(logic_and_right(colors),logic_and_right(table));
  Theorem compatible=move_point(outer,outside,logic_eq_symmetry(same));
  Theorem glued=apply(fact(s,"embedding-occurs-seam-glue",occurrence,pulled,g),
    bool_implications_conjoin(base,bool_implications_conjoin(logic_and_left(colors),compatible)));
  Theorem minimal=fol_rewrite(logic_and_right(base),opened(require_map_minimal_counterexample(s),ambient,ambient));
  Theorem impossible=logic_and_left(logic_and_right(minimal));
  return logic_contradiction(glued,impossible,boolean.False);
}

static Theorem diagram_good_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"embedding-occurs-exterior-closed","embedding-occurs-seam-glue","map-diagram-coloring-pullback",
    "embedding-occurs-patch","embedding-patch-valid"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  (void)list_truth(s,"list-map-length",X,Y);
  FolOperator ops[]={{require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},
    {require_map_embeddable(s),0,2},{require_is_finite_map(s),0,1},{require_map_eligible(s),0,1},
    {require_map_diagram_labeling(s),0,2},{require_map_pullback_diagram_coloring(s),0,2},{require_four_coloring(s),0,2},
    {require_diagram_good_at_trace(s),0,2},{require_diagram_extension_at_trace(s),0,2},{require_diagram_trace(s),0,2},
    {require_map_occurrence_cotrace(s),0,1},{require_map_occurrence_decoded_exterior(s),0,1},{require_kempe_closed(s),0,2},
    {require_map_coloring(s),0,2},{require_map_colorable(s),0,1},{require_color_trace(s),0,1},{require_trace_space(s),0,1},
    {require_list_length(s),0,1},{require_list_map(s),2,2},{require_graph_apply(s),0,2},
    {four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(diagram_good_occurrence(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
