static Theorem discharge_exact_observations(DefinitionState *s,Symbol target){
 Theorem identity_law=arithmetic_template(s,"to-nat-identity");
 (void)four_color_finitary_fact(s,"discharge-box-width",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol direct=require_discharge_map_exact_fit(s),exact=require_part_map_exact_fit(s),partial=require_part_map_fit(s),
  decode=four_color_discharge_require(s,DR_BOX),normalized=require_to_discharge_part(s),len=require_list_length(s),
  nat=require_natural(s),normal=require_to_nat(s),native=four_color_structure_require(s,SC_ADD),
  fit=four_color_parts_require(s,PT_FIT),obs=require_map_degree_observations(s);
 FolOperator ops[]={{direct,0,2},{exact,0,2},{partial,0,2},{decode,0,1},{normalized,0,1},{len,0,1},{nat,0,1},
  {normal,0,1},{native,0,2},{fit,0,2},{obs,0,2},{require_nat_cardinality(s),0,1},{require_map_face_orbit(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem result=opened(direct,X,Y);
 ThmBody call=view(get_thm(result)->f,exact);
 Theorem wrapper=opened(exact,call.x,call.y);result=chain(result,wrapper);
 ThmBody conjunction=view(get_thm(wrapper)->f,boolean.And),part=view(conjunction.y,partial);
 Theorem meaning=opened(partial,part.x,part.y);
 result=chain(result,proof_congruence(boolean.And,proof_refl(conjunction.x),meaning));
 Symbol normal_part=unary(normalized,X),n=unary(len,normal_part),g=boolean.True,b=context.Bvar0;
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",normal_part,Y));
 Theorem fixed=use(proof_equation(proof_template_instantiate(identity_law,n,Y)),natural);
 ThmBody goals=view(get_thm(meaning)->f,boolean.And),arity=view(conjunction.x,equality_axioms.Eq);
 Theorem actual_size=proof_congruence(equality_axioms.Eq,proof_refl(arity.x),exact_value(logic_close(fixed)));
 Theorem extent=exact_value(four_color_finitary_fact(s,"discharge-box-width",normal_part,Y));
 Symbol twice=term(native,b,b),width=term(native,b,term(native,twice,twice));
 Theorem normalize_width=fol_object_congruence(fixed,width);
 Theorem equal_width=chain(exact_value(logic_close(normalize_width)),proof_symm(extent));
 ThmBody sizes=view(goals.x,equality_axioms.Eq);
 Theorem same_length=proof_congruence(equality_axioms.Eq,proof_refl(sizes.x),equal_width);
 same_length=chain(same_length,proof_equation_symm(eq_reflexive(sizes.x)));
 Theorem value=proof_congruence(boolean.And,same_length,proof_refl(goals.y));
 value=chain(value,proof_equation(proof_instantiate(boolean.commutative,boolean.True,goals.y)));
 value=chain(value,proof_equation_symm(proof_instantiate(boolean.identity,goals.y,Y)));
 result=chain(result,proof_congruence(boolean.And,actual_size,value));
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 result=chain(fol_equal(goal.x,get_thm(result)->out),result);
 result=chain(result,fol_equal(get_thm(result)->f,goal.y));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return proof_equation(eq_introduce(result));
}

static Theorem discharge_fit_sector(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-cell-fits","discharge-box-sector-read"};
 for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol direct=require_discharge_map_exact_fit(s),normal=require_to_discharge_part(s),
  decode=four_color_discharge_require(s,DR_BOX),len=require_list_length(s),cell=four_color_quiz_match_require(s,QM_CELL),
  has=four_color_parts_require(s,PT_CONTAINS),fit=require_part_map_exact_fit(s);
 FolOperator ops[]={{direct,0,2},{normal,0,1},{decode,0,1},{len,0,1},{cell,0,2},{has,0,2},{fit,0,2},
  {four_color_discharge_require(s,DR_BOX_ROW),0,2},{four_color_structure_require(s,SC_AT),0,2},
  {four_color_structure_require(s,SC_ADD),0,2},{require_map_degree_sector(s),0,2},{require_map_face_cycle(s),0,2},
  {require_natural(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_map_darts(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,raw=unary(boolean.P0,X),point=unary(boolean.P1,X),part=unary(normal,raw),n=unary(len,part),box=unary(decode,part);
 Symbol quiz=term(boolean.Pair,boolean.False,term(boolean.Pair,n,term(boolean.Pair,box,boolean.False)));
 Symbol location=term(boolean.Pair,point,Y);
 Theorem given=logic_assume(g),rest=logic_and_right(given),inside=logic_and_right(rest);
 Theorem exact=fol_rewrite(logic_and_left(rest),opened(direct,raw,point));
 Theorem nat=logic_from_truth(g,list_truth(s,"list-length-natural",part,Y));
 Theorem coordinates=bool_implications_conjoin(nat,inside);
 Theorem evidence=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(exact,coordinates));
 Theorem fitted=use(four_color_finitary_fact(s,deps[0],location,quiz),evidence);
 Theorem degree_eq=logic_and_right(use(four_color_finitary_fact(s,deps[1],part,Y),inside));
 Symbol degree=view(get_thm(fitted)->y,has).y;
 Theorem from_cell=proof_congruence(has,opened(cell,Y,quiz),proof_refl(degree));
 Theorem raw_fit=fol_rewrite(fitted,from_cell);
 Theorem rewritten=fol_object_congruence(degree_eq,term(has,context.Bvar0,ctx_lift(degree)));
 Theorem result=fol_align_conclusion(fol_eq_rewrite_bounded(raw_fit,rewritten,NULL),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_ite_case_with_round(Theorem definition,Theorem chosen,bool yes,Theorem round){
 ThmBody branch=view(get_thm(definition)->f,conditional.Ite),values=view(branch.y,boolean.Pair);
 Symbol gate=branch.x,a=values.x,b=values.y,selected=yes?a:b,other=yes?b:a;
 Theorem expose=definition;
 if(!yes){
  expose=chain(expose,proof_symm(ite_swap(gate,b,a)));
  gate=unary(boolean.Not,gate);
 }
 Theorem selection=chain(ite_same_then(gate,selected,other,selected),ite_diagonal(gate,selected));
 ConditionalEquation choice=conditional_selection(gate,ite(gate,selected,other),selected,selection);
 Theorem rule=round?conditional_predicate_with_round(choice,round):conditional_predicate(choice);
 Theorem value=use(rule,chosen);
 return logic_eq_transitive(under(get_thm(chosen)->x,expose),value);
}
static Theorem discharge_ite_case(Theorem definition,Theorem chosen,bool yes){
 return discharge_ite_case_with_round(definition,chosen,yes,0);
}

static Theorem discharge_part_positive(DefinitionState *s,Symbol target){
 (void)list_equation(s,"list-length-empty",X,Y);
 Symbol norm=require_to_discharge_part(s),valid=four_color_discharge_require(s,DR_VALID),
  list=require_is_list(s),to_list=require_to_list(s),len=require_list_length(s);
 FolOperator ops[]={{norm,0,1},{valid,0,1},{list,0,1},{to_list,0,1},{len,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol zero=boolean.False,c=unary(valid,X),typed=unary(list,X),p=ite_round(c),q=ite_round(typed);
 Symbol g=rule.x,gate=both(p,q),leave=unary(boolean.Not,gate);
 Theorem inner=chain(opened(to_list,X,X),proof_symm(ite_round_condition(typed,X,zero)));
 Theorem outer=chain(opened(norm,X,X),proof_symm(ite_round_condition(c,unary(to_list,X),zero)));
 outer=chain(outer,ite_rewrite(proof_refl(p),inner,proof_refl(zero)));
 Theorem def=chain(outer,proof_symm(ite_and_condition(p,q,X,zero)));

 Symbol home=both(g,gate),away=both(g,leave);
 Theorem yes=logic_and_right(logic_assume(home)),no=logic_and_right(logic_assume(away));
 Theorem accepted=discharge_ite_case(def,yes,true);
 Theorem checked=fol_rewrite_reverse(logic_and_left(yes),ite_round_definition(c));
 accepted=fol_align_conclusion(bool_implications_conjoin(accepted,checked),rule.y);
 Theorem empty=discharge_ite_case(def,no,false);
 empty=fol_object_congruence(empty,unary(len,context.Bvar0));
 empty=logic_eq_transitive(empty,under(away,list_equation(s,"list-length-empty",X,Y)));
 empty=fol_align_conclusion(empty,view(g,boolean.Not).x);
 Theorem impossible=logic_contradiction(empty,logic_and_left(logic_assume(away)),rule.y);
 Symbol choice=term(boolean.Or,gate,leave);
 Theorem cases=logic_from_truth(g,boolean_tautology(choice,1,&gate));
 Theorem result=logic_or_cases(cases,accepted,impossible);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_valid_sector(DefinitionState *s,Symbol target){
 Theorem nat_identity=arithmetic_template(s,"to-nat-identity");
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_equation(s,"natural-and-fold-round",X,Y);
 Symbol valid=four_color_discharge_require(s,DR_VALID),op=four_color_discharge_require(s,DR_VALID_ALL),
  row=four_color_discharge_require(s,DR_VALID_ROW),fold=require_natural_and_fold(s),
  len=require_list_length(s),normal=require_to_nat(s),round=conditional.RoundBool,b=context.Bvar0;
 FolOperator ops[]={{valid,0,1},{op,0,2},{row,0,2},{fold,2,2},{len,0,1},{normal,0,1},
  {require_natural(s),0,1},{four_color_discharge_require(s,DR_SECTOR_VALID),0,1},
  {four_color_structure_require(s,SC_AT),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,n=unary(len,X),body=term(row,b,ctx_lift(X));
 Theorem given=logic_assume(g),natural=logic_from_truth(g,list_truth(s,"list-length-natural",X,Y));
 Theorem normal_n=use(proof_template_instantiate(nat_identity,n,Y),natural);
 Theorem native=four_color_raw_bounded_conjunction(s,op,n,X,n,body,natural);
 Theorem normalized=logic_eq_transitive(under(g,opened(valid,X,X)),native);
 Theorem rounded=fol_object_congruence(normalized,ite_round(b));
 Theorem check=fol_rewrite(logic_and_left(given),ite_round_definition(unary(valid,X)));
 Theorem all=fol_eq_rewrite_bounded(check,rounded,NULL);
 all=fol_rewrite_reverse(all,ite_round_definition(term(fold,n,body)));
 all=fol_rewrite(all,list_equation(s,"natural-and-fold-round",n,body));
 Theorem membership=fol_object_congruence(logic_eq_symmetry(normal_n),set_in(ctx_lift(Y),b));
 Theorem index=fol_eq_rewrite_bounded(logic_and_right(given),membership,NULL);
 Theorem result=fol_apply_bounded(fol_all_eliminate(all,Y),index,NULL);
 result=fol_rewrite_reverse(result,ite_round_definition(term(row,Y,X)));
 result=fol_rewrite(result,proof_diagonal_congruence(round,opened(row,Y,X)));
 result=fol_align_conclusion(result,rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

typedef struct {
 DefinitionState *s;
 Symbol at,face,mate,darts,orbit,space;
 Theorem finite,permutation,closed,injective,domain,image;
} OutgoingAnchor;

static Theorem fold_face_orbit(const OutgoingAnchor *v,Symbol x){
 Theorem named=opened(v->orbit,X,x);
 Symbol orbit=require_finite_orbit(v->s);
 Symbol node=term(orbit,v->space,x);
 if(get_thm(named)->f==node)return proof_symm(named);
 Symbol value=get_thm(named)->f;
 FolFold view;fol_unfold_begin(&view,v->orbit);
 Theorem expose=fol_equal(node,value);
 fol_fold_end(&view);
 return proof_trans(expose,proof_symm(named));
}

static Theorem read_face_predecessor(const OutgoingAnchor *v,Symbol x,Theorem member){
 DefinitionState *s=v->s;
 Symbol image=view(get_thm(v->image)->y,equality_axioms.Eq).x,next=term(v->at,v->mate,x);
 Theorem hits=fol_eq_rewrite_bounded(member,fol_object_congruence(logic_eq_symmetry(v->image),set_in(ctx_lift(x),context.Bvar0)),NULL);
 hits=fol_align_conclusion(hits,set_in(x,image));
 Theorem inverse=proof_equation(fun_inverse_readback(v->face,x));
 Symbol needed=view(view(get_thm(inverse)->f,boolean.Impl).x,boolean.And).x;
 FolFold injective_view;fol_unfold_begin(&injective_view,require_injective_function(s));
 Theorem injective=fol_align_conclusion(v->injective,needed);
 fol_fold_end(&injective_view);
 Theorem read=use(inverse,bool_implications_conjoin(injective,hits));
 Symbol domain=unary(require_function_domain(s),v->face);
 FolFold graph_view;fol_unfold_begin(&graph_view,v->at);
 Theorem live=fol_align_conclusion(logic_and_left(read),set_in(next,domain));
 Theorem forward=fol_align_conclusion(logic_and_right(read),eq_value(term(v->at,v->face,next),x));
 fol_fold_end(&graph_view);
 live=fol_eq_rewrite_bounded(live,fol_object_congruence(v->domain,set_in(ctx_lift(next),context.Bvar0)),NULL);
 live=fol_align_conclusion(live,set_in(next,v->darts));
 Symbol finite_orbit=require_finite_orbit(s),
  old=term(finite_orbit,v->space,next),closed=require_closed_under(s);
 Theorem self=use(four_color_finitary_fact(s,"orbit-self",v->space,next),live);
 Theorem step=use(four_color_finitary_fact(s,"orbit-closed",v->space,next),v->closed);
 step=fol_rewrite(step,opened(closed,old,v->face));
 Theorem advances=fol_apply_bounded(fol_all_eliminate(step,next),self,NULL);
 Theorem move=fol_object_congruence(forward,set_in(context.Bvar0,ctx_lift(old)));
 advances=fol_eq_rewrite_bounded(advances,move,NULL);
 Theorem ready=bool_implications_conjoin(v->finite,bool_implications_conjoin(v->permutation,advances));
 Theorem same=use(four_color_finitary_fact(s,"orbit-equal",v->space,term(boolean.Pair,next,x)),ready);
 same=fol_align_conclusion(same,eq_value(old,term(finite_orbit,v->space,x)));
 Theorem bracket=proof_congruence(equality_axioms.Eq,fold_face_orbit(v,next),fold_face_orbit(v,x));
 same=fol_rewrite(same,bracket);
 return bool_implications_conjoin(live,same);
}

static Theorem discharge_outgoing_anchor(DefinitionState *s,Symbol target){
 const char *deps[]={"map-permutations","orbit-self","orbit-closed","orbit-equal","permutation-closed-carrier"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)fun_inverse_readback(X,Y);
 Symbol face=require_map_face(s),darts=require_map_darts(s),inverse=require_inverse(s),at=require_graph_apply(s),
  orbit=require_map_face_orbit(s),perm=require_permutation_on(s),valid=require_is_finite_map(s);
 FolOperator ops[]={{face,0,1},{darts,0,1},{inverse,0,1},{at,0,2},{orbit,0,2},{perm,0,2},{valid,0,1},
  {require_finite_orbit(s),0,2},{require_finite(s),0,1},{require_closed_under(s),0,2},
  {require_function_domain(s),0,1},{require_function_image(s),0,1},{require_injective_function(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=rule.x,F=unary(face,X),D=unary(darts,X);
 Theorem condition=logic_assume(g),member=logic_and_right(condition);
 Theorem typed=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 Theorem finite=logic_and_left(typed);
 for(unsigned j=0;j<3;++j)typed=logic_and_right(typed);
 Theorem permutation=fol_rewrite(typed,opened(perm,D,F));
 Theorem closed=use(four_color_finitary_fact(s,deps[4],D,F),typed);
 OutgoingAnchor a={.s=s,.at=at,.face=F,.mate=unary(inverse,F),.darts=D,.orbit=orbit,
  .space=term(boolean.Pair,D,F),.finite=finite,.permutation=typed,.closed=closed,.injective=logic_and_left(permutation),
  .domain=logic_and_left(logic_and_right(permutation)),.image=logic_and_right(logic_and_right(permutation))};
 Theorem first=read_face_predecessor(&a,Y,member);
 Theorem second=read_face_predecessor(&a,term(at,a.mate,Y),logic_and_left(first));
 Theorem same=logic_eq_transitive(logic_and_right(second),logic_and_right(first));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(logic_and_left(second),same),rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return result;
}

static Theorem discharge_converse_anchor(DefinitionState *s,Symbol target){
 const char *deps[]={"map-closed-carrier","map-discharge-outgoing-anchor"};
 for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol dart=require_map_darts(s),valid=require_is_finite_map(s),face=require_map_face(s),edge=require_map_edge(s),
  at=require_graph_apply(s),closed=require_closed_under(s),map_closed=require_map_closed(s),
  converse=require_map_discharge_converse_anchor(s),orbit=require_map_face_orbit(s),inv=require_inverse(s);
 FolOperator ops[]={{dart,0,1},{valid,0,1},{face,0,1},{edge,0,1},{at,0,2},
  {map_closed,0,2},{closed,0,2},{converse,0,2},{orbit,0,2},{inv,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,D=unary(dart,X),F=unary(face,X),E=unary(edge,X);
 Symbol forward=term(at,F,Y),twice=term(at,F,forward),mate=term(at,E,twice);
 Theorem hypotheses=logic_assume(g),finite=logic_and_left(hypotheses),live=logic_and_right(hypotheses);
 Theorem map=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 Theorem carrier=fol_rewrite(map,opened(map_closed,X,D));
 Theorem edge_closed=fol_rewrite(logic_and_left(carrier),opened(closed,D,E));
 Theorem face_closed=fol_rewrite(logic_and_right(logic_and_right(carrier)),opened(closed,D,F));
 live=fol_apply_bounded(fol_all_eliminate(face_closed,Y),live,NULL);
 live=fol_apply_bounded(fol_all_eliminate(face_closed,forward),live,NULL);
 live=fol_apply_bounded(fol_all_eliminate(edge_closed,twice),live,NULL);
 Theorem anchor=use(four_color_finitary_fact(s,deps[1],X,mate),bool_implications_conjoin(finite,live));
 FolFold view;fol_unfold_begin(&view,converse);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(live,anchor),rule.y);
 fol_fold_end(&view);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_face_step(DefinitionState *s,Symbol target){
 const char *deps[]={"map-closed-carrier","map-face-orbit-step"};
 for(unsigned j=0;j<2;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Symbol darts=require_map_darts(s),face=require_map_face(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),
  valid=require_is_finite_map(s),normal=require_to_finite_map(s),closed=require_closed_under(s),map_closed=require_map_closed(s);
 fol_prove_unary(normal);
 FolOperator ops[]={{darts,0,1},{face,0,1},{at,0,2},{orbit,0,2},{valid,0,1},{normal,0,1},
  {closed,0,2},{map_closed,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,D=unary(darts,X),F=unary(face,X),b=context.Bvar0;
 Theorem given=logic_assume(g),finite=logic_and_left(given),member=logic_and_right(given);
 Theorem perm=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 perm=fol_rewrite(perm,opened(map_closed,X,D));
 Theorem face_closed=fol_rewrite(logic_and_right(logic_and_right(perm)),opened(closed,D,F));
 Theorem live=fol_apply_bounded(fol_all_eliminate(face_closed,Y),member,NULL);
 Theorem identity=four_color_normalization_identity(normal,X);
 Theorem normalized=use(identity,finite);
 Theorem raw=four_color_raw_map_field(s,darts,X,unary(boolean.P0,X),normalized);
 member=fol_eq_rewrite_bounded(member,fol_object_congruence(raw,set_in(ctx_lift(Y),b)),NULL);
 Theorem same=use(four_color_finitary_fact(s,deps[1],X,Y),bool_implications_conjoin(finite,member));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(live,same),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_converse_advance(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-converse-anchor","map-closed-carrier","map-face-inverse-normalized","map-rotation-products"};
 for(unsigned j=0;j<4;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Symbol darts=require_map_darts(s),face=require_map_face(s),edge=require_map_edge(s),node=require_map_node(s),
  at=require_graph_apply(s),inv=require_inverse(s),valid=require_is_finite_map(s),converse=require_map_discharge_converse_anchor(s),
  closed=require_closed_under(s),map_closed=require_map_closed(s);
 FolOperator ops[]={{darts,0,1},{face,0,1},{edge,0,1},{node,0,1},{at,0,2},{inv,0,1},{valid,0,1},
  {converse,0,2},{closed,0,2},{map_closed,0,2},{require_map_face_orbit(s),0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=rule.x,b=context.Bvar0;
 Symbol D=unary(darts,X),F=unary(face,X),E=unary(edge,X),N=unary(node,X),I=unary(inv,F);
 Symbol forward=term(at,F,term(at,F,Y)),mate=term(at,E,forward),back=term(at,I,mate),q=term(converse,X,Y);
 Theorem given=logic_assume(g),finite=logic_and_left(given);
 Theorem ready=use(four_color_finitary_fact(s,deps[0],X,Y),given),on_mate=logic_and_left(ready);
 Theorem first=use(four_color_finitary_fact(s,deps[2],X,mate),bool_implications_conjoin(finite,on_mate));
 Theorem closure=fol_rewrite(logic_from_truth(g,four_color_finitary_fact(s,deps[1],X,Y)),opened(map_closed,X,D));
 Theorem nodes=fol_rewrite(logic_and_left(logic_and_right(closure)),opened(closed,D,N));
 Theorem edges=fol_rewrite(logic_and_left(closure),opened(closed,D,E));
 Theorem node_live=fol_apply_bounded(fol_all_eliminate(nodes,mate),on_mate,NULL);
 Theorem back_live=fol_apply_bounded(fol_all_eliminate(edges,term(at,N,mate)),node_live,NULL);
 back_live=fol_eq_rewrite_bounded(back_live,fol_object_congruence(logic_eq_symmetry(first),set_in(b,ctx_lift(D))),NULL);
 Theorem typed=bool_implications_conjoin(finite,back_live);
 Theorem second=use(four_color_finitary_fact(s,deps[2],X,back),typed);
 Theorem left=under(g,opened(converse,X,Y));
 FolFold raw;fol_unfold_begin(&raw,converse);
 left=fol_align_conclusion(left,eq_value(q,term(at,I,back)));
 fol_fold_end(&raw);
 second=fol_align_conclusion(second,eq_value(term(at,I,back),term(at,E,term(at,N,back))));
 Theorem alternative=logic_eq_transitive(left,second);
 Theorem paired=fol_object_congruence(first,term(at,ctx_lift(E),term(at,ctx_lift(N),b)));
 Theorem position=logic_eq_transitive(alternative,paired);

 Theorem product=use(four_color_finitary_fact(s,deps[3],X,back),typed);
 Theorem returned=logic_and_left(logic_and_right(product));
 Theorem next=logic_eq_transitive(fol_object_congruence(alternative,term(at,ctx_lift(F),b)),returned);
 next=logic_eq_transitive(next,first);
 Theorem identities=use(four_color_finitary_fact(s,deps[3],X,mate),bool_implications_conjoin(finite,on_mate));
 Theorem final=logic_eq_transitive(fol_object_congruence(next,term(at,ctx_lift(F),b)),logic_and_left(logic_and_right(identities)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(position,bool_implications_conjoin(next,final)),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_face_back(DefinitionState *s,Symbol target){
 const char *deps[]={"map-face-inverse-normalized","map-closed-carrier","map-rotation-products"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol at=require_graph_apply(s),darts=require_map_darts(s),valid=require_is_finite_map(s),
  edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),inverse=require_inverse(s),
  closed=require_closed_under(s),map_closed=require_map_closed(s);
 FolOperator ops[]={{at,0,2},{darts,0,1},{valid,0,1},{edge,0,1},{node,0,1},{face,0,1},{inverse,0,1},
  {closed,0,2},{map_closed,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,b=context.Bvar0,D=unary(darts,X),E=unary(edge,X),N=unary(node,X),F=unary(face,X);
 Symbol previous=term(at,unary(inverse,F),Y),converted=term(at,E,term(at,N,Y));
 Theorem given=logic_assume(g),live=logic_and_right(given);
 Theorem difference=use(four_color_finitary_fact(s,deps[0],X,Y),given);
 difference=fol_align_conclusion(difference,eq_value(previous,converted));
 Theorem carrier=logic_from_truth(g,four_color_finitary_fact(s,deps[1],X,Y));
 carrier=fol_rewrite(carrier,opened(map_closed,X,D));
 Theorem nodes=fol_rewrite(logic_and_left(logic_and_right(carrier)),opened(closed,D,N));
 Theorem edges=fol_rewrite(logic_and_left(carrier),opened(closed,D,E));
 Theorem next=fol_apply_bounded(fol_all_eliminate(nodes,Y),live,NULL);
 next=fol_apply_bounded(fol_all_eliminate(edges,term(at,N,Y)),next,NULL);
 Theorem move=fol_object_congruence(logic_eq_symmetry(difference),set_in(b,ctx_lift(D)));
 next=fol_eq_rewrite_bounded(next,move,NULL);
 Theorem rotations=use(four_color_finitary_fact(s,deps[2],X,Y),given);
 Theorem returns=logic_and_left(logic_and_right(rotations));
 FolFold raw;fol_unfold_begin(&raw,face);
 returns=fol_align_conclusion(returns,eq_value(term(at,F,converted),Y));
 fol_fold_end(&raw);
 Theorem advances=logic_eq_transitive(fol_object_congruence(difference,term(at,ctx_lift(F),b)),returns);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(next,advances),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

static Theorem discharge_converse_outgoing_site(DefinitionState *s,Symbol target){
 const char *deps[]={"map-discharge-face-back","map-closed-carrier","map-quiz-permutation-laws"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol at=require_graph_apply(s),darts=require_map_darts(s),valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  edge=require_map_edge(s),face=require_map_face(s),inverse=require_inverse(s),anchor=require_map_discharge_converse_anchor(s),
  closed=require_closed_under(s),map_closed=require_map_closed(s);
 FolOperator ops[]={{at,0,2},{darts,0,1},{valid,0,1},{minimal,0,1},{edge,0,1},{face,0,1},{inverse,0,1},
  {closed,0,2},{map_closed,0,2},{anchor,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=rule.x,b=context.Bvar0;
 Symbol D=unary(darts,X),E=unary(edge,X),F=unary(face,X),I=unary(inverse,F);
 Symbol across=term(at,E,Y),one=term(at,I,across),source=term(at,I,one);
 Theorem given=logic_assume(g),finite=logic_and_left(given),live=logic_and_right(logic_and_right(given));
 Theorem carrier=logic_from_truth(g,four_color_finitary_fact(s,deps[1],X,Y));
 carrier=fol_rewrite(carrier,opened(map_closed,X,D));
 Theorem edges=fol_rewrite(logic_and_left(carrier),opened(closed,D,E));
 Theorem mate=fol_apply_bounded(fol_all_eliminate(edges,Y),live,NULL);
 Theorem first=use(four_color_finitary_fact(s,deps[0],X,across),bool_implications_conjoin(finite,mate));
 Theorem second=use(four_color_finitary_fact(s,deps[0],X,one),bool_implications_conjoin(finite,logic_and_left(first)));
 Theorem first_back=fol_align_conclusion(logic_and_right(first),eq_value(term(at,F,one),across));
 Theorem second_back=fol_align_conclusion(logic_and_right(second),eq_value(term(at,F,source),one));
 Theorem advance=fol_object_congruence(second_back,term(at,ctx_lift(F),b));
 advance=logic_eq_transitive(advance,first_back);
 Symbol unary_at=term(at,ctx_lift(E),b),back=ctx_lift(I);
 Symbol body=term(at,back,term(at,back,unary_at));
 Theorem direct=fol_object_congruence(advance,body);
 Theorem involution=logic_and_left(use(four_color_finitary_fact(s,deps[2],X,Y),given));
 Theorem round=fol_object_congruence(involution,term(at,back,term(at,back,b)));
 Symbol start=term(anchor,X,source),q=term(at,F,term(at,F,source)),A=term(at,E,q),result=term(at,I,term(at,I,A));
 Theorem unfolded=under(g,opened(anchor,X,source));
 FolFold raw;fol_unfold_begin(&raw,anchor);
 unfolded=fol_align_conclusion(unfolded,eq_value(start,result));
 fol_fold_end(&raw);
 Symbol middle=term(at,I,term(at,I,term(at,E,across))),final=term(at,I,term(at,I,Y));
 fol_unfold_begin(&raw,edge);
 direct=fol_align_conclusion(direct,eq_value(result,middle));
 round=fol_align_conclusion(round,eq_value(middle,final));
 fol_fold_end(&raw);
 Theorem equality=logic_eq_transitive(logic_eq_transitive(unfolded,direct),round);
 Theorem checked=fol_align_conclusion(bool_implications_conjoin(logic_and_left(second),equality),rule.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return checked;
}
