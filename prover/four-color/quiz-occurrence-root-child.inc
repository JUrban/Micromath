typedef struct {
 const QuizOccurrence *o;
 CheckedRootPair roots;
 Symbol goal,child,space,edge[2],node[2];
 bool right;
 Theorem actual,source_valid,source_plain,ambient_plain,active;
} RootChild;

static Theorem root_child_faces(const RootChild *c,Theorem first,Theorem second){
 const QuizOccurrence *q=c->o;DefinitionState *s=q->s;
 Symbol g=get_thm(first)->x,orbit=require_map_face_orbit(s),b=context.Bvar0;
 Symbol old[2]={term(orbit,q->map,c->roots.root[0].test),term(orbit,q->map,c->roots.root[1].test)};
 Symbol source_faces=require_quiz_source_corner_faces(s),root_faces=require_quiz_source_root_faces(s);
 Symbol child=term(source_faces,q->quiz,c->child),roots=unary(root_faces,q->quiz);
 Theorem a=fol_object_congruence(first,term(orbit,ctx_lift(q->map),b));
 Theorem z=fol_object_congruence(second,term(orbit,ctx_lift(q->map),b));
 Theorem pair=occurrence_set_congruence(sets.Upair,a,z);
 if(!c->right)pair=logic_eq_transitive(pair,under(g,set_upair_commutative(old[1],old[0])));
 Theorem child_def=opened(source_faces,q->quiz,c->child),root_def=opened(root_faces,q->quiz,q->quiz);
 pair=fol_align_conclusion(pair,eq_value(get_thm(child_def)->f,get_thm(root_def)->f));
 pair=logic_eq_transitive(logic_eq_transitive(under(g,child_def),pair),under(g,proof_symm(root_def)));
 pair=fol_align_conclusion(pair,eq_value(child,roots));
 Theorem subset=logic_from_truth(g,proof_equation(set_subset_reflexive(roots)));
 return logic_eq_rewrite(subset,fol_object_congruence(logic_eq_symmetry(pair),set_subset(b,ctx_lift(roots))));
}

static Theorem root_right_child(const RootChild *c,Theorem arm){
 const QuizOccurrence *q=c->o;DefinitionState *s=q->s;Symbol g=get_thm(arm)->x,b=context.Bvar0;
 const RootVisit *r=&c->roots.root[c->right],*other=&c->roots.root[!c->right];
 Symbol at=q->at,e=c->edge[0],E=c->edge[1],hx=term(at,q->graph,r->test),ey=term(at,e,r->start);
 Theorem root_to_mate=logic_and_left(logic_weaken(g,c->actual));
 if(c->right){
  Theorem reverse=fol_object_congruence(root_to_mate,term(at,ctx_lift(e),b));
  Theorem back=occurrence_edge_back(q,q->map,other->test,logic_weaken(g,c->source_plain),logic_weaken(g,other->live));
  root_to_mate=logic_eq_transitive(logic_eq_symmetry(reverse),back);
 }
 root_to_mate=fol_align_conclusion(root_to_mate,eq_value(term(at,e,r->test),other->test));
 Theorem at_start=logic_weaken(g,r->at_start);
 Theorem start_edge=fol_object_congruence(at_start,term(at,ctx_lift(e),b));
 start_edge=fol_align_conclusion(start_edge,eq_value(term(at,e,r->test),ey));
 Theorem mate=logic_eq_transitive(logic_eq_symmetry(start_edge),root_to_mate);
 Theorem source_live=logic_eq_rewrite(logic_weaken(g,r->live),logic_eq_argument(sets.In,at_start,q->D,false));
 Theorem source_inside=logic_eq_rewrite(logic_weaken(g,r->inside),logic_eq_argument(sets.In,at_start,q->K,false));
 Theorem mate_inside=logic_eq_rewrite(logic_weaken(g,other->inside),logic_eq_argument(sets.In,logic_eq_symmetry(mate),q->K,false));
 Theorem loc=logic_weaken(g,r->location);
 Symbol a=view(get_thm(loc)->y,equality_axioms.Eq).y;
 Theorem actual_image=fol_object_congruence(at_start,term(at,ctx_lift(q->graph),b));
 actual_image=fol_align_conclusion(actual_image,eq_value(hx,term(at,q->graph,r->start)));
 Theorem start_image=logic_eq_transitive(logic_eq_symmetry(actual_image),loc);
 Theorem central=logic_and_right(logic_and_right(c->actual));
 central=logic_weaken(g,c->right?logic_and_right(central):logic_and_left(central));
 central=fol_rewrite(central,quiz_central_membership(q,r->test));
 Theorem mate_image=logic_and_right(central);
 Theorem named=fol_object_congruence(start_edge,term(at,ctx_lift(q->graph),b));
 Symbol t=term(at,q->graph,term(at,e,r->test));
 named=fol_align_conclusion(named,eq_value(t,term(at,q->graph,ey)));
 mate_image=fol_align_conclusion(mate_image,eq_value(t,term(at,E,hx)));
 Theorem target_edge=fol_object_congruence(loc,term(at,ctx_lift(E),b));
 mate_image=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(named),mate_image),target_edge);
 Theorem target=occurrence_target_visit(q,r->index,logic_weaken(g,r->active));
 Theorem target_live=logic_eq_rewrite(logic_and_left(target),logic_eq_argument(sets.In,logic_weaken(g,r->ambient_location),q->H,false));

 Theorem valid=bool_implications_conjoin(logic_weaken(g,c->source_valid),logic_weaken(g,c->source_plain));
 Theorem ambient=bool_implications_conjoin(logic_and_left(logic_weaken(g,q->eligible)),logic_weaken(g,c->ambient_plain));
 Theorem points=bool_implications_conjoin(source_inside,bool_implications_conjoin(mate_inside,bool_implications_conjoin(start_image,mate_image)));
 Theorem input=bool_implications_conjoin(bool_implications_conjoin(valid,ambient),
  bool_implications_conjoin(bool_implications_conjoin(source_live,target_live),points));
 FolFold env;fol_unfold_begin(&env,require_quiz_occurrence_environment(s));
 Theorem initial=use(occurrence_fact(q,"map-quiz-root-seed",c->space,term(boolean.Pair,r->start,a),g),input);
 Symbol ambient_next=term(at,c->node[1],term(at,E,a)),source_next=term(at,c->node[0],ey);
 Symbol op=require_map_quiz_corner(s);
 initial=fol_align_conclusion(initial,term(op,c->space,term(boolean.Pair,source_next,ambient_next)));
 fol_fold_end(&env);

 Symbol args=term(boolean.Pair,q->match,term(boolean.Pair,r->index,c->child));
 Theorem children=occurrence_fact(q,"quiz-occurrence-child-right",q->t,args,g);
 Theorem checks=bool_implications_conjoin(logic_weaken(g,q->premise),bool_implications_conjoin(logic_weaken(g,r->active),
  bool_implications_conjoin(logic_weaken(g,c->active),arm)));
 children=use(children,checks);
 Theorem not_six=unequal_quiz_tag(s,logic_weaken(g,r->three),r->tag,3,6);
 Theorem next[2]={logic_and_left(children),logic_and_right(children)};
 for(unsigned j=0;j<2;++j){
  Symbol rhs=view(get_thm(next[j])->y,equality_axioms.Eq).y;
  next[j]=logic_eq_transitive(next[j],selected_outcome(not_six,rhs,false));
 }
 Theorem child=child_corner_transport(q,c->space,c->child,next[0],next[1],initial);

 Symbol start=view(get_thm(next[0])->y,equality_axioms.Eq).x;
 Symbol field=term(at,ctx_lift(q->f),term(at,ctx_lift(e),b));
 Theorem bridge=fol_object_congruence(next[0],field);
 Theorem move=use(occurrence_fact(q,"map-quiz-corner-moves",q->map,r->start,g),
  bool_implications_conjoin(logic_weaken(g,c->source_valid),source_live));
 move=logic_and_left(logic_and_right(logic_and_right(move)));
 Symbol left=term(at,q->f,term(at,e,source_next)),x=term(at,q->f,term(at,e,start));
 bridge=fol_align_conclusion(bridge,eq_value(x,left));
 move=fol_align_conclusion(move,eq_value(left,ey));
 Theorem face=logic_eq_transitive(bridge,move);
 Theorem back=occurrence_edge_back(q,q->map,r->start,logic_weaken(g,c->source_plain),source_live);
 back=fol_align_conclusion(back,eq_value(term(at,e,ey),r->start));
 Theorem reverse=fol_object_congruence(face,term(at,ctx_lift(e),b));
 reverse=fol_align_conclusion(reverse,eq_value(term(at,e,x),term(at,e,ey)));
 Theorem first=logic_eq_transitive(face,mate);
 Theorem second=logic_eq_transitive(logic_eq_transitive(reverse,back),logic_eq_symmetry(at_start));
 Theorem support=root_child_faces(c,first,second);
 return fol_align_conclusion(bool_implications_conjoin(child,support),c->goal);
}

static Theorem native_root_child(DefinitionState *s,Symbol target,bool right){
 const char *deps[]={"quiz-occurrence-roots","quiz-occurrence-visit-image","quiz-checked-source-visit","map-degree-match-visit",
  "map-ring-kernel-face-closed","structure-map-valid","structure-map-plain-connected","minimal-map-eligible",
  "map-quiz-root-seed","quiz-occurrence-child-right","map-quiz-corner-moves"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 Symbol premise=require_quiz_occurrence_premise(s),env=require_quiz_occurrence_environment(s),starts=require_quiz_occurrence_start(s),
  read=four_color_structure_require(s,SC_AT),p=four_color_quiz_require(s,QZ_PARENT_ROW),eligible=require_map_eligible(s),
  edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s);
 FolOperator ops[]={{premise,0,2},{env,0,2},{starts,0,2},{read,0,2},{p,0,2},{eligible,0,1},{edge,0,1},{node,0,1},{face,0,1},
  {require_map_darts(s),0,1},{require_map_plain(s),0,1},{require_is_finite_map(s),0,1},{require_map_ring_kernel(s),0,2},
  {require_quiz_occurrence_map(s),0,2},{require_quiz_occurrence_corner(s),0,2},{require_map_quiz_corner(s),0,2},
  {require_map_quiz_source_visit(s),0,2},{require_map_quiz_visit_target(s),0,2},{require_quiz_match_test_location(s),0,2},
  {require_map_quiz_location(s),0,2},{require_map_face_orbit(s),0,2},{require_map_edge_central(s),0,2},
  {require_quiz_source_corner_faces(s),0,2},{require_quiz_source_root_faces(s),0,1},{require_graph_apply(s),0,2},
  {four_color_quiz_match_require(s,QM_CHECK),0,1},{four_color_quiz_require(s,QZ_CHECK),0,1},{four_color_structure_require(s,SC_MAP),0,1},
  {four_color_structure_require(s,SC_CHECK),0,1},{four_color_structure_require(s,SC_LT),0,2},{require_list_length(s),0,1},
  {require_to_nat(s),0,1},{require_natural(s),0,1},{require_select(s),2,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,match=p0(Y),j=p1(Y);
 Theorem given=logic_assume(g),rest=logic_and_right(given);
 QuizOccurrence q=occurrence_at(s,g,match,logic_and_left(given),false);
 RootChild c={.o=&q,.right=right,.child=j,.space=term(env,X,match),.goal=goal.y,.active=logic_and_left(rest),
  .edge={unary(edge,q.map),unary(edge,q.ambient)},.node={unary(node,q.map),unary(node,q.ambient)}};
 c.roots=occurrence_root_pair(&q);
 c.actual=use(occurrence_fact(&q,deps[0],X,match,g),q.premise);
 c.source_valid=use(occurrence_fact(&q,deps[5],q.data,Y,g),c.roots.source);
 c.source_plain=logic_and_left(use(occurrence_fact(&q,deps[6],q.data,Y,g),c.roots.source));
 Theorem minimal=logic_and_left(logic_and_right(q.eligible));
 Theorem properties=use(occurrence_fact(&q,deps[7],q.ambient,Y,g),minimal);
 properties=fol_rewrite(properties,opened(eligible,q.ambient,q.ambient));
 c.ambient_plain=logic_and_left(logic_and_right(logic_and_right(properties)));
 RootVisit *root=&c.roots.root[right];
 Theorem relation=fol_rewrite(logic_and_right(rest),opened(p,root->index,term(boolean.Pair,j,q.quiz)));
 ThmBody alternatives=view(get_thm(relation)->y,boolean.Or);
 Symbol L=both(g,alternatives.x),R=both(g,alternatives.y);
 Theorem does_left=logic_and_left(logic_and_right(logic_assume(L)));
 Theorem absent=quiz_side_excludes(s,root->tag,does_left,true,3);
 Theorem impossible=logic_contradiction(logic_weaken(L,root->three),absent,goal.y);
 Theorem next=root_right_child(&c,logic_and_right(logic_assume(R)));
 Theorem proof=fol_align_conclusion(logic_or_cases(relation,impossible,next),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return proof;
}
