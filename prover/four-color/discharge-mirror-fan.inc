/* The first mirror step enters the reversed enumeration of the spoke
 * face. The remaining prefix is the original enumeration at n-1-i. */
static Theorem discharge_mirror_fan(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-mirror-cycle","map-degree-prefix-head","map-degree-prefix-anchor",
  "map-mirror-face-orbit","map-mirror-valid","map-mirror-face-back","map-face-orbit-step",
  "map-closed-carrier","color-reverse-index-bound","ring-reverse-index-involution"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Symbol finite=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),darts=require_map_darts(s),
  edge=require_map_edge(s),face=require_map_face(s),cycle=require_map_face_cycle(s),list=require_to_list(s),
  card=require_nat_cardinality(s),at=require_graph_apply(s),rev=require_color_reverse_index(s),
  orbit=require_map_face_orbit(s),p=require_map_degree_prefix(s),succ=require_successor(s),nmap=require_to_finite_map(s),
  closed=require_map_closed(s),under=require_closed_under(s),b=context.Bvar0;
 FolOperator ops[]={{finite,0,1},{plain,0,1},{mirror,0,1},{darts,0,1},{edge,0,1},{face,0,1},{cycle,0,2},
  {list,0,1},{card,0,1},{at,0,2},{rev,0,2},{orbit,0,2},{p,0,2},{succ,0,1},{nmap,0,1},{closed,0,2},
  {under,0,2},{require_natural(s),0,1},{require_inverse(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,m=score_p0(X),x=score_p1(X),r=unary(mirror,m),e=unary(edge,m),er=unary(edge,r);
 Symbol a=term(at,e,x),ar=term(at,er,x),back=term(at,unary(face,r),a);
 Symbol n=unary(card,term(orbit,m,a)),j=term(rev,n,Y);
 Theorem given=logic_assume(g),location=logic_and_left(given),geometry=logic_and_left(location);
 Theorem valid=logic_and_left(geometry),live=logic_and_right(location),bounded=logic_and_right(given);
 Theorem reflected=use(four_color_finitary_fact(s,deps[4],m,Y),geometry);
 Theorem fields=logic_and_right(logic_and_right(reflected));
 Theorem normalized=use(four_color_normalization_identity(nmap,m),valid);
 Theorem raw=four_color_raw_map_field(s,darts,m,score_p0(m),normalized);
 Theorem raw_edge=four_color_raw_map_field(s,edge,m,score_p0(score_p1(m)),normalized);
 Theorem edge_same=typed_cell_chain(logic_and_left(logic_and_right(fields)),logic_eq_symmetry(raw_edge));
 Theorem spoke=fol_object_congruence(edge_same,term(at,b,ctx_lift(x)));
 Theorem closure=logic_from_truth(g,four_color_finitary_fact(s,deps[7],m,Y));
 closure=logic_and_left(fol_rewrite(closure,opened(closed,m,unary(darts,m))));
 closure=fol_rewrite(closure,opened(under,unary(darts,m),e));
 Theorem spoke_live=fol_apply_bounded(fol_all_eliminate(closure,x),live,NULL);
 Theorem predecessor=use(four_color_finitary_fact(s,deps[5],m,a),bool_implications_conjoin(geometry,spoke_live));
 Theorem prev_live=discharge_move(logic_and_left(predecessor),raw,set_in(ctx_lift(back),b));
 Theorem mirror_live=discharge_move(prev_live,logic_eq_symmetry(logic_and_left(fields)),set_in(ctx_lift(back),b));
 Theorem same=use(four_color_finitary_fact(s,deps[3],m,back),geometry);
 Theorem next_face=use(four_color_finitary_fact(s,deps[6],m,back),bool_implications_conjoin(valid,prev_live));
 Theorem forward=logic_and_left(logic_and_right(predecessor));
 same=typed_cell_chain(typed_cell_chain(same,logic_eq_symmetry(next_face)),
  fol_object_congruence(forward,term(orbit,ctx_lift(m),b)));
 Theorem size=fol_object_congruence(same,unary(card,b));
 Theorem number=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",term(orbit,m,a),Y));
 Theorem both_bounds=bool_implications_conjoin(number,bounded);
 Theorem reverse=use(four_color_finitary_fact(s,deps[8],n,Y),both_bounds);
 Theorem i_nat=use(discharge_template_at(discharge_set_template(s,"nat-member"),n,Y),both_bounds);
 Theorem twice=use(four_color_finitary_fact(s,deps[9],n,Y),both_bounds);
 Theorem cycle_read=use(four_color_finitary_fact(s,deps[0],score_pair(m,a),j),
  bool_implications_conjoin(bool_implications_conjoin(geometry,spoke_live),logic_and_right(reverse)));
 Symbol old_point=score_pair(m,a),new_point=score_pair(r,back),new_cycle=unary(list,term(cycle,r,back));
 Theorem reverse_read=fol_object_congruence(logic_eq_symmetry(twice),term(at,ctx_lift(new_cycle),b));
 cycle_read=typed_cell_chain(reverse_read,cycle_read);
 Theorem new_bound=discharge_move(bounded,logic_eq_symmetry(size),set_in(ctx_lift(Y),b));
 Theorem left=use(four_color_finitary_fact(s,deps[2],Y,new_point),bool_implications_conjoin(mirror_live,new_bound));
 Theorem right=use(four_color_finitary_fact(s,deps[2],j,old_point),bool_implications_conjoin(spoke_live,logic_and_right(reverse)));
 Theorem step=logic_and_left(use(four_color_finitary_fact(s,deps[1],Y,score_pair(r,a)),i_nat));
 Symbol count=unary(succ,Y);
 Theorem advance=fol_object_congruence(spoke,score_p0(term(p,ctx_lift(count),score_pair(ctx_lift(r),b))));
 Theorem anchor=typed_cell_chain(typed_cell_chain(advance,step),typed_cell_chain(left,typed_cell_chain(cycle_read,logic_eq_symmetry(right))));
 Symbol new_dart=score_p0(term(p,count,score_pair(r,ar)));
 Symbol new_end=term(at,er,new_dart);
 Theorem across=use(four_color_finitary_fact(s,deps[3],m,new_end),geometry);
 across=fol_object_congruence(across,unary(card,b));
 Theorem edge_and_point=logic_eq_congruence(boolean.Pair,edge_same,anchor);
 Symbol point_degree=unary(card,term(orbit,ctx_lift(m),term(at,score_p0(b),score_p1(b))));
 Theorem value=fol_object_congruence(edge_and_point,point_degree);
 Theorem result=fol_align_conclusion(typed_cell_chain(across,value),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
