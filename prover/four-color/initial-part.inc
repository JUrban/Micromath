/* The two constrained cells in a plain initial sector read live faces.
 * The remaining cells use the universal interval by decoded tag zero. */
typedef struct {
 DefinitionState *s;
 DischargeEquality rows;
 Symbol minimal,darts,valid,edge,face,apply,sector,has,lt,orbit,card,list;
 Symbol map,anchor,standard,box,word,carrier;
 Theorem guard,edge_closed,face_closed,read_minimum,word_len,subset,irreflexive,asymmetric;
} InitialSector;

static Theorem initial_closed_step(Theorem closed,Symbol input,Theorem member){
 Symbol g=get_thm(member)->x;
 return fol_apply_bounded(fol_all_eliminate(logic_weaken(g,closed),input),member,NULL);
}

static Theorem initial_sector_row(unsigned i,Theorem index,void *data){
 const InitialSector *v=data;const DischargeEquality *r=&v->rows;const DischargeOrdinals *n=&r->ordinal;
 DefinitionState *s=v->s;Symbol g=get_thm(index)->x,b=context.Bvar0,z=boolean.False;
 Symbol k=n->raw[i],read=term(r->at,v->word,k),range=score_pair(i<2?n->raw[5]:z,z);
 Theorem decoded=discharge_decoded_slot(r,v->standard,i),read_range;
 if(i<2){
  Symbol fields=view(v->standard,boolean.Pair).y;
  Theorem opened_fields=fol_equal(score_p1(v->standard),fields);
  Theorem inside=proof_congruence(r->at,opened_fields,proof_refl(k));
  Theorem row=discharge_cons_coordinate(n,fields,i,r->head,r->tail);
  read_range=chain(chain(decoded,inside),row);
 }else{
  ThmBody gate=view(get_thm(decoded)->f,conditional.Ite),lt=view(view(gate.x,boolean.Not).x,v->lt);
  Theorem tag=proof_diagonal_congruence(n->normal,fol_equal(view(lt.x,n->normal).x,z));
  tag=chain(tag,n->fixed[0]);
  Theorem native=discharge_literal_lt(n,0,i-1,v->irreflexive,v->asymmetric);
  Theorem comparison=chain(proof_congruence(v->lt,tag,proof_refl(lt.y)),native);
  Theorem select=proof_diagonal_congruence(boolean.Not,comparison);
  select=chain(select,bool_evaluate(unary(boolean.Not,boolean.True)));
  ThmBody branches=view(gate.y,boolean.Pair);
  Theorem lowered=proof_congruence(conditional.Ite,select,proof_refl(gate.y));
  read_range=chain(chain(decoded,lowered),ite_false(branches.x,branches.y));
 }
 read_range=chain(read_range,fol_equal(get_thm(read_range)->f,range));

 Theorem result;
 if(i<2){
  Symbol e=unary(v->edge,v->map),f=unary(v->face,v->map),x=v->anchor;
  Theorem guard=logic_weaken(g,v->guard),live=logic_and_left(logic_and_right(guard));
  Theorem member=initial_closed_step(v->edge_closed,x,live);
  x=term(v->apply,e,x);
  if(i==1){
   for(unsigned turns=0;turns<2;++turns){
    member=initial_closed_step(v->face_closed,x,member);
    x=term(v->apply,f,x);
   }
   member=initial_closed_step(v->edge_closed,x,member);
   x=term(v->apply,e,x);
  }
  Theorem valid=use(four_color_finitary_fact(s,"embedding-dart-valid",v->map,x),member);
  Theorem minimum=use(four_color_finitary_fact(s,"map-spoke-face-arity",v->map,x),
   bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_left(guard),member)));
  Symbol face=term(v->orbit,v->map,x),degree=unary(v->card,face);
  Theorem number=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",face,Y));
  result=discharge_free_fit(n,v->has,degree,number,minimum,v->subset,v->irreflexive);
  Theorem values=logic_weaken(g,v->read_minimum);
  if(i)values=logic_and_right(values);
  Theorem value=logic_and_left(values);
  Theorem ord=logic_from_truth(g,four_color_ordinal_literal_member(s,i,5));
  Theorem member_view=under(g,proof_congruence(sets.In,proof_symm(n->literal[i]),proof_symm(n->literal[5])));
  Theorem inside=fol_eq_rewrite_bounded(ord,member_view,NULL);
  inside=discharge_move(inside,logic_eq_symmetry(logic_weaken(g,v->word_len)),set_in(ctx_lift(k),b));
  Theorem k_nat=logic_from_truth(g,n->typed[i]);
  Theorem native=four_color_bounded_value(s,v->word,k,k_nat,inside);
  value=weighted_eq_chain(native,value);
  value=fol_align_conclusion(value,eq_value(read,degree));
  result=discharge_move(result,logic_eq_symmetry(value),term(v->has,ctx_lift(range),b));
 }else result=logic_from_truth(g,four_color_finitary_fact(s,"part-fit-universal-range",X,read));
 result=discharge_move(result,under(g,proof_symm(read_range)),term(v->has,b,ctx_lift(read)));
 index=weighted_eq_chain(index,under(g,proof_symm(n->literal[i])));
 Symbol goal=term(v->has,term(r->at,ctx_lift(v->box),b),term(r->at,ctx_lift(v->word),b));
 return discharge_move(result,logic_eq_symmetry(index),goal);
}

static Theorem map_initial_sector_fits(DefinitionState *s,Symbol target){
 const char *deps[]={"map-permutations","permutation-closed-carrier","map-degree-sector-reads","map-degree-sector-shape","map-spoke-face-arity",
  "embedding-dart-valid","part-fit-universal-range"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 InitialSector v={.s=s,.minimal=require_map_minimal_counterexample(s),.darts=require_map_darts(s),.valid=require_is_finite_map(s),
  .edge=require_map_edge(s),.face=require_map_face(s),.apply=require_graph_apply(s),.sector=require_map_degree_sector(s),
  .has=four_color_parts_require(s,PT_CONTAINS),.lt=four_color_structure_require(s,SC_LT),.orbit=require_map_face_orbit(s),
  .card=require_nat_cardinality(s),.list=require_to_list(s),
  .subset=discharge_set_template(s,"transitive-successor-subset"),
  .irreflexive=discharge_set_template(s,"membership-irreflexive"),.asymmetric=discharge_set_template(s,"membership-asymmetric")};
 DischargeEquality *r=&v.rows;DischargeOrdinals *n=&r->ordinal;
 r->s=s;r->at=four_color_structure_require(s,SC_AT);r->cons=require_list_cons(s);r->decode_sector=require_discharge_box_sector(s);
 *n=(DischargeOrdinals){.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 r->head=four_color_structural_law(s,"at-head",term(r->at,term(r->cons,X,Y),boolean.False),X);
 r->tail=four_color_structural_law(s,"at-tail",term(r->at,term(r->cons,boolean.P0,boolean.P1),unary(n->next,Y)),
  term(r->at,boolean.P1,unary(n->normal,Y)));
 Symbol close=require_closed_under(s);
 FolOperator ops[]={{v.minimal,0,1},{v.darts,0,1},{v.valid,0,1},{v.edge,0,1},{v.face,0,1},{v.apply,0,2},{v.sector,0,2},
  {v.has,0,2},{v.lt,0,2},{v.orbit,0,2},{v.card,0,1},{v.list,0,1},{r->at,0,2},{r->cons,0,2},{r->decode_sector,0,1},
  {require_list_length(s),0,1},{n->normal,0,1},{n->natural,0,1},{n->next,0,1},{n->succ,0,1},{require_ordinal(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof ops/sizeof *ops,ops);
 discharge_ordinals(n,5);
 v.map=score_p0(X);v.anchor=score_p1(X);v.carrier=unary(v.darts,v.map);
 v.standard=four_color_presentation_initial_sector(s);v.box=unary(r->decode_sector,v.standard);v.word=term(v.sector,v.map,v.anchor);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=goal.x;
 v.guard=logic_assume(g);
 Symbol e=unary(v.edge,v.map),f=unary(v.face,v.map);
 Theorem shapes=logic_and_right(logic_from_truth(g,four_color_finitary_fact(s,"map-permutations",v.map,Y)));
 Theorem pe=logic_and_left(shapes),pf=logic_and_right(logic_and_right(shapes));
 v.edge_closed=use(four_color_finitary_fact(s,"permutation-closed-carrier",v.carrier,e),pe);
 v.edge_closed=fol_rewrite(v.edge_closed,opened(close,v.carrier,e));
 v.face_closed=use(four_color_finitary_fact(s,"permutation-closed-carrier",v.carrier,f),pf);
 v.face_closed=fol_rewrite(v.face_closed,opened(close,v.carrier,f));
 v.read_minimum=logic_from_truth(g,four_color_finitary_fact(s,"map-degree-sector-reads",v.map,v.anchor));
 v.word_len=logic_and_right(logic_from_truth(g,four_color_finitary_fact(s,"map-degree-sector-shape",v.map,v.anchor)));
 Theorem membership=logic_and_right(logic_and_right(v.guard));
 Theorem ordinal=fol_rewrite(membership,proof_congruence(sets.In,proof_refl(Y),n->literal[5]));
 Theorem result=four_color_ordinal_cases(s,Y,5,ordinal,goal.y,initial_sector_row,&v);
 fol_operators_end(folds,sizeof ops/sizeof *ops);
 return result;
}
