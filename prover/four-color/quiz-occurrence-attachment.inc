static Theorem occurrence_structural_check(const QuizOccurrence *q){
 Symbol check=four_color_quiz_require(q->s,QZ_CHECK);
 Theorem data=fol_rewrite(q->checked,opened(check,q->quiz,q->quiz));
 return logic_and_right(logic_and_right(logic_and_right(data)));
}

static Theorem native_attachment(DefinitionState *s,Symbol target){
 const char *deps[]={"map-quiz-corner-extension","quiz-occurrence-face-morphism","quiz-occurrence-visit-image",
  "quiz-checked-source-start","quiz-checked-source-visit","map-degree-match-visit-motion","structure-map-valid",
  "structure-map-plain-connected","structure-map-arities","minimal-map-eligible","map-ring-kernel-face-closed"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 Symbol premise=require_quiz_occurrence_premise(s),env=require_quiz_occurrence_environment(s),
  starts=require_quiz_occurrence_start(s),corner=require_quiz_occurrence_corner(s),result=require_map_quiz_corner_result(s),
  move=require_map_quiz_source_visit(s),checked=four_color_quiz_match_require(s,QM_CHECK),source_checked=four_color_quiz_require(s,QZ_CHECK),
  raw=four_color_structure_require(s,SC_CHECK),read=four_color_structure_require(s,SC_AT),map=four_color_structure_require(s,SC_MAP),
  loc=require_map_quiz_location(s),graph=require_quiz_occurrence_map(s),apply=require_graph_apply(s),
  kernel=require_map_ring_kernel(s),eligible=require_map_eligible(s),tie=require_map_quiz_corner(s),
  at=require_map_quiz_visit_target(s),cent=require_map_edge_central(s);
 FolOperator ops[]={{premise,0,2},{env,0,2},{starts,0,2},{corner,0,2},{result,0,2},{move,0,2},{at,0,2},{checked,0,1},
  {source_checked,0,1},{raw,0,1},{read,0,2},{map,0,1},{loc,0,2},{graph,0,2},{apply,0,2},{kernel,0,2},
  {eligible,0,1},{tie,0,2},{require_part_map_exact_fit(s),0,2},{require_list_length(s),0,1},{cent,0,2},
  {require_map_darts(s),0,1},{require_map_quasicubic(s),0,2},{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},
  {require_map_preembedding_typed(s),0,2},{require_map_preembedding_faces(s),0,2},{require_map_face_orbit(s),0,2},
  {require_map_face(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,match=p0(Y),index=p1(Y),b=context.Bvar0;
 Theorem all=logic_assume(g),given=logic_and_left(all),rest=logic_and_right(all),active=logic_and_left(rest);
 QuizOccurrence q=occurrence_at(s,g,match,given,false);
 Symbol scope=term(env,X,match),address=term(starts,X,Y),row=term(read,field(q.quiz,1),index),tag=p0(row);
 Theorem open_pair=opened(starts,X,Y);
 ThmBody coordinates=view(get_thm(open_pair)->f,boolean.Pair);
 Symbol y=coordinates.x,a=coordinates.y,args=term(boolean.Pair,tag,address),test=field(row,5);

 Theorem source=occurrence_structural_check(&q);
 Theorem valid=use(occurrence_fact(&q,deps[6],q.data,Y,g),source);
 Theorem plain=logic_and_left(use(occurrence_fact(&q,deps[7],q.data,Y,g),source));
 Theorem quasi=logic_and_left(use(occurrence_fact(&q,deps[8],q.data,Y,g),source));
 Theorem source_setup=bool_implications_conjoin(valid,bool_implications_conjoin(plain,quasi));
 Theorem min=logic_and_left(logic_and_right(q.eligible));
 Theorem ambient=use(occurrence_fact(&q,deps[9],q.ambient,Y,g),min);
 ambient=fol_rewrite(ambient,opened(eligible,q.ambient,q.ambient));
 Theorem ambient_plain=logic_and_left(logic_and_right(logic_and_right(ambient)));
 Theorem destination_setup=bool_implications_conjoin(logic_and_left(q.eligible),bool_implications_conjoin(ambient_plain,min));

 Theorem graphical=use(occurrence_fact(&q,deps[1],X,match,g),q.premise);
 Theorem maps=logic_and_right(logic_and_right(graphical));
 Theorem morphism=bool_implications_conjoin(logic_and_left(maps),logic_and_left(logic_and_right(maps)));
 Theorem source_start=use(occurrence_fact(&q,deps[3],q.quiz,index,g),bool_implications_conjoin(q.checked,logic_and_left(active)));
 Theorem target_start=use(occurrence_fact(&q,deps[5],X,Y,g),bool_implications_conjoin(q.eligible,
  bool_implications_conjoin(q.fitted,bool_implications_conjoin(q.matched,active))));
 Theorem live=bool_implications_conjoin(source_start,logic_and_left(target_start));
 Theorem source_move=logic_and_left(logic_and_right(occurrence_source_visit(&q,index,active)));
 Symbol start_value=term(move,q.map,term(boolean.Pair,tag,y)),end_value=term(move,q.ambient,term(boolean.Pair,tag,a));
 source_move=fol_align_conclusion(source_move,eq_value(test,start_value));
 Theorem visit=use(occurrence_fact(&q,deps[2],X,Y,g),bool_implications_conjoin(q.premise,active));
 Theorem known=logic_and_left(visit);
 Theorem test_in=logic_eq_rewrite(known,logic_eq_argument(sets.In,source_move,q.K,false));
 Symbol address_pair=term(boolean.Pair,match,index),target_visit=term(at,X,address_pair);
 Theorem target_move=fol_align_conclusion(logic_and_right(target_start),eq_value(target_visit,end_value));
 Theorem src=fol_object_congruence(source_move,term(apply,ctx_lift(q.graph),b));
 src=fol_align_conclusion(src,eq_value(term(apply,q.graph,test),term(apply,q.graph,start_value)));
 Theorem image=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(src),logic_and_right(visit)),target_move);
 Theorem known_pair=bool_implications_conjoin(test_in,image);
 Theorem incident=fol_rewrite(logic_and_right(rest),opened(corner,X,Y));
 Theorem final_guard=bool_implications_conjoin(source_setup,bool_implications_conjoin(destination_setup,
  bool_implications_conjoin(morphism,bool_implications_conjoin(live,bool_implications_conjoin(known_pair,incident)))));
 FolFold exports[2];fol_unfold_begin(&exports[0],env);fol_unfold_begin(&exports[1],starts);
 Theorem attachment=use(occurrence_fact(&q,deps[0],scope,args,g),final_guard);
 Theorem named=opened(result,scope,args);
 if(get_thm(attachment)->y==get_thm(named)->out)attachment=fol_rewrite(attachment,named);
 attachment=fol_align_conclusion(attachment,get_thm(named)->f);
 Theorem test_central=logic_and_left(attachment);
 Symbol central=term(cent,term(boolean.Pair,q.map,q.ambient),q.graph);
 test_central=fol_align_conclusion(test_central,set_in(start_value,central));
 fol_fold_end(&exports[1]);fol_fold_end(&exports[0]);
 test_central=logic_eq_rewrite(test_central,logic_eq_argument(sets.In,logic_eq_symmetry(source_move),central,false));
 Theorem folded=fol_rewrite_reverse(attachment,named);
 Theorem proof=fol_align_conclusion(bool_implications_conjoin(test_central,folded),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return proof;
}
