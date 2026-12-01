typedef struct {
 Symbol darts,edge,face,at,orbit,finite_orbit,card,observations,sector,cons,cat,rec;
} DischargeFitSelectors;

/* Expose only the degree observation constructors. The observable tuple
 * contains the carrier, edge and face graphs. The original map may be an
 * arbitrary object whose selectors have those values. */
static Symbol selector_degree(const DischargeFitSelectors *v,Symbol graphs,Symbol anchor){
 Symbol d=score_p0(graphs),e=score_p0(score_p1(graphs)),f=score_p1(score_p1(graphs));
 Symbol spoke=term(v->at,e,anchor),value[5],dart=spoke;
 value[0]=unary(v->card,term(v->finite_orbit,score_pair(d,f),spoke));
 dart=term(v->at,f,dart);
 for(unsigned j=1;j<5;++j){
  dart=term(v->at,f,dart);
  Symbol end=term(v->at,e,dart);
  value[j]=unary(v->card,term(v->finite_orbit,score_pair(d,f),end));
 }
 Symbol word=boolean.False;
 for(unsigned j=5;j-->0;)word=term(v->cons,value[j],word);
 return word;
}

static Theorem discharge_fit_selectors(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"discharge-map-exact-fit-observations",X,Y);
 DischargeFitSelectors v={.darts=require_map_darts(s),.edge=require_map_edge(s),.face=require_map_face(s),
  .at=require_graph_apply(s),.orbit=require_map_face_orbit(s),.finite_orbit=require_finite_orbit(s),
  .card=require_nat_cardinality(s),.observations=require_map_degree_observations(s),.sector=require_map_degree_sector(s),
  .cons=require_list_cons(s),.cat=require_list_concat(s),.rec=require_natural_recursion(s)};
 Symbol exact=require_discharge_map_exact_fit(s),norm=require_to_discharge_part(s),len=require_list_length(s),
  decode=four_color_discharge_require(s,DR_BOX),fit=four_color_parts_require(s,PT_FIT),
  b=context.Bvar0,z=boolean.False;
 FolOperator ops[]={{v.darts,0,1},{v.edge,0,1},{v.face,0,1},{v.at,0,2},{v.finite_orbit,0,2},
  {v.card,0,1},{v.observations,0,2},{v.cons,0,2},{v.cat,0,2},{v.rec,2,2},
  {exact,0,2},{norm,0,1},{len,0,1},{decode,0,1},{fit,0,2}};
 FolFold folds[sizeof ops/sizeof *ops],expose[2];
 fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 fol_unfold_begin(expose,v.sector);fol_unfold_begin(expose+1,v.orbit);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,a=score_p1(Y),p=score_p0(Y),size=unary(len,unary(norm,p));
 Symbol map[]={score_p0(X),score_p1(X)},point[]={score_pair(map[0],a),score_pair(map[1],a)};
 Theorem given=logic_assume(g),darts=logic_and_left(given),rest=logic_and_right(given),
  edge=logic_and_left(rest),face=logic_and_right(rest);
 Theorem fields=logic_eq_congruence(boolean.Pair,darts,logic_eq_congruence(boolean.Pair,edge,face));
 Symbol state=score_p1(b),cursor=score_p0(state),word=score_p1(state),free=ctx_lift(b);
 Symbol graph=score_p1(score_p1(free)),advance=term(v.at,graph,cursor);
 Symbol next=score_pair(advance,term(v.cat,word,selector_degree(&v,free,cursor)));
 Symbol traversal=score_p1(term(v.rec,score_pair(score_pair(ctx_lift(a),z),ctx_lift(size)),next));
 Theorem observations=fol_object_congruence(fields,traversal);
 Symbol at=score_pair(a,size);
 Theorem before=opened(v.observations,map[0],at),after=opened(v.observations,map[1],at);
 observations=fol_align_conclusion(observations,eq_value(get_thm(before)->f,get_thm(after)->f));
 observations=typed_cell_chain(typed_cell_chain(under(g,before),observations),under(g,proof_symm(after)));
 Theorem orbit=logic_eq_congruence(boolean.Pair,darts,face);
 Theorem width=fol_object_congruence(orbit,unary(v.card,term(v.finite_orbit,b,ctx_lift(a))));
 Symbol a_size=unary(v.card,term(v.orbit,map[0],a)),b_size=unary(v.card,term(v.orbit,map[1],a));
 width=fol_align_conclusion(width,eq_value(a_size,b_size));
 Theorem arity=fol_object_congruence(width,eq_value(b,ctx_lift(size)));
 Symbol decoded=unary(decode,unary(norm,p));
 Theorem fits=fol_object_congruence(observations,term(fit,ctx_lift(decoded),b));
 Theorem condition=logic_eq_congruence(boolean.And,arity,fits);
 Theorem left=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",p,point[0]));
 Theorem right=exact_value(four_color_finitary_fact(s,"discharge-map-exact-fit-observations",p,point[1]));
 Theorem result=typed_cell_chain(typed_cell_chain(under(g,left),condition),under(g,proof_symm(right)));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(expose,2);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
