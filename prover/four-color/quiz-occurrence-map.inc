typedef struct {
 DefinitionState *s;
 Symbol g,t,match,quiz,data,map,ambient,anchor,ring,K,D,H,graph,body,at,F,f;
 Symbol index,head,transport,transport_data,orbit,value;
 Theorem premise,checked,eligible,fitted,matched,subset,closed,graph_def;
} QuizOccurrence;

static Theorem occurrence_fact(const QuizOccurrence *q,const char *name,Symbol x,Symbol y,Symbol g){
 return logic_from_truth(g,four_color_finitary_fact(q->s,name,x,y));
}

static QuizOccurrence occurrence_at(DefinitionState *s,Symbol g,Symbol match,Theorem premise,bool need_closure){
 Symbol map=four_color_structure_require(s,SC_MAP),darts=require_map_darts(s),face=require_map_face(s),
   kernel=require_map_ring_kernel(s),graph=require_quiz_occurrence_map(s),at=require_graph_apply(s),
   check=four_color_quiz_match_require(s,QM_CHECK),premise_op=require_quiz_occurrence_premise(s);
 QuizOccurrence q={.s=s,.g=g,.t=X,.match=match,.quiz=p0(match),.ambient=p0(X),.anchor=p1(X),.at=at,
  .index=require_quiz_source_face_index(s),.head=require_quiz_source_face_head(s),.orbit=require_map_face_orbit(s),
  .transport=require_map_face_cycle_transport(s),.transport_data=require_quiz_face_transport_data(s),
  .value=require_quiz_occurrence_value(s),.premise=premise};
 q.data=p0(q.quiz);q.map=unary(map,q.data);q.ring=field(q.data,SC_RING);q.K=term(kernel,q.map,q.ring);
 q.D=unary(darts,q.map);q.H=unary(darts,q.ambient);q.graph=term(graph,X,match);
 q.F=unary(face,q.ambient);q.f=unary(face,q.map);
 q.graph_def=opened(graph,X,match);
 q.body=view(get_thm(q.graph_def)->f,require_function_graph(s)).y;
 Theorem all=fol_rewrite(premise,opened(premise_op,X,match));
 q.eligible=logic_and_left(all);q.fitted=logic_and_left(logic_and_right(all));q.matched=logic_and_right(logic_and_right(all));
 q.checked=fol_rewrite(q.matched,opened(check,match,match));
 for(unsigned i=0;i<5;++i)q.checked=logic_and_right(q.checked);
 Theorem area=occurrence_fact(&q,"map-ring-kernel-face-closed",q.map,q.ring,g);
 q.subset=logic_and_left(area);
 if(need_closure)q.closed=fol_rewrite(logic_and_right(area),opened(require_closed_under(s),q.K,q.f));
 return q;
}

static Symbol occurrence_row(const QuizOccurrence *q,Symbol x){
 return term(q->index,q->quiz,term(q->head,q->data,x));
}

static Symbol occurrence_args(const QuizOccurrence *q,Symbol i){
 return term(q->transport_data,q->t,term(boolean.Pair,q->match,i));
}

static Theorem occurrence_source_live(const QuizOccurrence *q,Symbol x,Theorem kernel){
 Symbol g=get_thm(kernel)->x;
 Theorem subset=logic_from_truth(g,proof_equation(set_subset_eliminate(x,q->K,q->D)));
 return use(use(subset,logic_weaken(g,q->subset)),kernel);
}

static Theorem occurrence_read(const QuizOccurrence *q,Symbol x,Theorem live){
 Symbol g=get_thm(live)->x;
 Theorem read=use(logic_from_truth(g,proof_equation(fun_graph_value(q->s,q->D,q->body,x))),live);
 Symbol value=term(q->value,q->t,term(boolean.Pair,q->match,x));
 Symbol image=get_thm(q->graph_def)->f;
 Theorem graph=proof_congruence(q->at,q->graph_def,proof_refl(x));
 graph=chain(graph,opened(q->at,image,x));
 Theorem body=fol_value(x,q->body);
 Theorem names=proof_congruence(equality_axioms.Eq,proof_symm(graph),body);
 read=fol_rewrite(fol_align_conclusion(read,get_thm(names)->out),names);
 return fol_align_conclusion(read,eq_value(term(q->at,q->graph,x),value));
}

static Theorem occurrence_value_at(const QuizOccurrence *q,Symbol x,Theorem live,Theorem inside,bool in_kernel){
 Symbol g=get_thm(live)->x;
 Theorem read=occurrence_read(q,x,live),def=opened(q->value,q->t,term(boolean.Pair,q->match,x));
 Symbol body=get_thm(def)->f;
 Theorem selected=selected_outcome(logic_weaken(g,inside),body,in_kernel);
 return logic_eq_transitive(logic_eq_transitive(read,under(g,def)),selected);
}

static Theorem occurrence_source_visit(const QuizOccurrence *q,Symbol i,Theorem active){
 Symbol g=get_thm(active)->x;
 return use(occurrence_fact(q,"quiz-checked-source-visit",q->quiz,i,g),bool_implications_conjoin(logic_weaken(g,q->checked),active));
}

static Theorem occurrence_target_visit(const QuizOccurrence *q,Symbol i,Theorem active){
 Symbol g=get_thm(active)->x,data=term(boolean.Pair,q->match,i);
 Theorem rule=occurrence_fact(q,"map-degree-match-visit",q->t,data,g);
 Theorem all=bool_implications_conjoin(logic_weaken(g,q->eligible),bool_implications_conjoin(logic_weaken(g,q->fitted),
  bool_implications_conjoin(logic_weaken(g,q->matched),active)));
 return use(rule,all);
}

static Theorem occurrence_head_step(const QuizOccurrence *q,Symbol x,Theorem live){
 DefinitionState *s=q->s;Symbol g=get_thm(live)->x,check=four_color_quiz_require(s,QZ_CHECK),
   fx=term(q->at,q->f,x),len=require_list_length(s),width=unary(len,field(q->data,SC_EDGE));
 Theorem data=fol_rewrite(logic_weaken(g,q->checked),opened(check,q->quiz,q->quiz));
 for(unsigned i=0;i<3;++i)data=logic_and_right(data);
 Theorem labels=use(occurrence_fact(q,"structure-diagram-label-rows",q->data,Y,g),data);
 Theorem raw=fol_align_conclusion(logic_and_left(labels),eq_value(q->D,width));
 Theorem bounded=logic_eq_rewrite(live,logic_eq_argument(sets.In,raw,x,true));
 Theorem view=use(occurrence_fact(q,"structure-quiz-face-view",q->data,Y,g),data);
 Theorem stable=logic_and_left(logic_and_right(use(fol_all_eliminate(view,x),bounded)));
 Symbol args=term(boolean.Pair,q->D,q->f),face=term(q->orbit,q->map,x),closed=require_closed_under(s);
 Symbol carrier=require_map_closed(s);
 Theorem map_closed=fol_rewrite(occurrence_fact(q,"map-closed-carrier",q->map,Y,g),opened(carrier,q->map,q->D));
 map_closed=logic_and_right(logic_and_right(map_closed));
 Theorem orbit_closed=use(occurrence_fact(q,"orbit-closed",args,x,g),map_closed);
 FolFold fold;fol_unfold_begin(&fold,q->orbit);
 orbit_closed=fol_align_conclusion(orbit_closed,term(closed,face,q->f));
 Theorem own=use(occurrence_fact(q,"orbit-self",args,x,g),live);
 own=fol_align_conclusion(own,set_in(x,face));
 fol_fold_end(&fold);
 Theorem step=use(fol_all_eliminate(fol_rewrite(orbit_closed,opened(closed,face,q->f)),x),own);
 return use(fol_all_eliminate(stable,fx),step);
}

static Theorem occurrence_point(const QuizOccurrence *q,Symbol x,Theorem inside){
 DefinitionState *s=q->s;Symbol g=get_thm(inside)->x,b=context.Bvar0,fx=term(q->at,q->f,x),i=occurrence_row(q,x),args=occurrence_args(q,i);
 Symbol at=q->at,h=q->graph,hx=term(at,h,x),value=term(q->transport,args,x);
 Theorem live=occurrence_source_live(q,x,inside);
 Theorem assignment=use(occurrence_fact(q,"quiz-checked-face-assignment",q->quiz,x,g),bool_implications_conjoin(q->checked,inside));
 Theorem active=logic_and_left(assignment),face=logic_and_left(logic_and_right(assignment));
 Theorem source=occurrence_source_visit(q,i,active),target=occurrence_target_visit(q,i,active);
 Theorem size=logic_eq_transitive(logic_and_right(logic_and_right(source)),logic_eq_symmetry(logic_and_right(target)));
 Theorem typed=bool_implications_conjoin(logic_and_left(source),logic_and_left(target));
 Theorem given=bool_implications_conjoin(typed,bool_implications_conjoin(size,face));
 Theorem args_def=opened(q->transport_data,q->t,term(boolean.Pair,q->match,i));
 FolFold unpack;fol_unfold_begin(&unpack,q->transport_data);
 Theorem point=use(occurrence_fact(q,"map-face-cycle-transport-point",args,x,g),given);
 Symbol a=view(view(get_thm(args_def)->f,boolean.Pair).y,boolean.Pair).y,A=term(q->orbit,q->ambient,a);
 Theorem land=fol_align_conclusion(logic_and_left(point),set_in(value,A));
 Symbol step=term(q->transport,args,fx),sread=term(at,h,fx);
 Theorem commute=fol_align_conclusion(logic_and_left(logic_and_right(point)),eq_value(step,term(at,q->F,value)));
 Symbol arity=require_nat_cardinality(s),degree=unary(arity,term(q->orbit,q->map,x));
 Symbol target_degree=unary(arity,term(q->orbit,q->ambient,value));
 Theorem arities=fol_align_conclusion(logic_and_right(logic_and_right(point)),eq_value(degree,target_degree));
 fol_fold_end(&unpack);
 Symbol space=term(boolean.Pair,q->H,q->F);
 Theorem limit=occurrence_fact(q,"orbit-subset",space,a,g);
 FolFold orbit;fol_unfold_begin(&orbit,q->orbit);
 limit=fol_align_conclusion(limit,set_subset(A,q->H));
 fol_fold_end(&orbit);
 land=use(use(logic_from_truth(g,proof_equation(set_subset_eliminate(value,A,q->H))),limit),land);

 Theorem read=fol_align_conclusion(occurrence_value_at(q,x,live,inside,true),eq_value(hx,value));
 Theorem image=logic_eq_rewrite(land,logic_eq_argument(sets.In,logic_eq_symmetry(read),q->H,false));
 Theorem step_inside=use(fol_all_eliminate(q->closed,x),inside);
 Theorem step_live=occurrence_source_live(q,fx,step_inside);
 Theorem head_eq=occurrence_head_step(q,x,live);
 head_eq=fol_align_conclusion(head_eq,eq_value(term(q->head,q->data,fx),term(q->head,q->data,x)));
 Theorem row_eq=fol_object_congruence(head_eq,term(q->index,ctx_lift(q->quiz),b));
 Symbol table=term(q->transport_data,ctx_lift(q->t),term(boolean.Pair,ctx_lift(q->match),b));
 Symbol move=term(q->transport,table,ctx_lift(fx));
 Theorem stable=fol_object_congruence(row_eq,move);
 stable=fol_align_conclusion(stable,eq_value(term(q->transport,occurrence_args(q,occurrence_row(q,fx)),fx),step));
 Theorem read_step=occurrence_value_at(q,fx,step_live,step_inside,true);
 read_step=fol_align_conclusion(read_step,eq_value(sread,view(get_thm(stable)->y,equality_axioms.Eq).x));
 Theorem end=fol_object_congruence(logic_eq_symmetry(read),term(at,ctx_lift(q->F),b));
 commute=logic_eq_transitive(logic_eq_transitive(logic_eq_transitive(read_step,stable),commute),end);
 Symbol formula=eq_value(ctx_lift(degree),unary(arity,term(q->orbit,ctx_lift(q->ambient),b)));
 arities=logic_eq_rewrite(arities,fol_object_congruence(logic_eq_symmetry(read),formula));
 return bool_implications_conjoin(image,bool_implications_conjoin(commute,arities));
}

static Theorem occurrence_visit_image(const QuizOccurrence *q,Symbol i,Theorem active){
 DefinitionState *s=q->s;Symbol g=get_thm(active)->x,read=four_color_structure_require(s,SC_AT),b=context.Bvar0;
 Symbol row=term(read,field(q->quiz,1),i),test=field(row,5),args=occurrence_args(q,i);
 Theorem assignment=use(occurrence_fact(q,"quiz-checked-row-index",q->quiz,i,g),bool_implications_conjoin(q->checked,active));
 Theorem inside=logic_and_left(assignment),choice=logic_and_right(assignment);
 Theorem live=occurrence_source_live(q,test,inside),value=occurrence_value_at(q,test,live,inside,true);
 choice=fol_align_conclusion(choice,eq_value(occurrence_row(q,test),i));
 Symbol move=term(q->transport,term(q->transport_data,ctx_lift(q->t),term(boolean.Pair,ctx_lift(q->match),b)),ctx_lift(test));
 Theorem selected=fol_object_congruence(choice,move);
 Symbol lhs=term(q->transport,occurrence_args(q,occurrence_row(q,test)),test);
 selected=fol_align_conclusion(selected,eq_value(lhs,term(q->transport,args,test)));
 value=fol_align_conclusion(value,eq_value(term(q->at,q->graph,test),lhs));
 Theorem source=occurrence_source_visit(q,i,active),target=occurrence_target_visit(q,i,active);
 Theorem typed=bool_implications_conjoin(logic_and_left(source),logic_and_left(target));
 FolFold unpack;fol_unfold_begin(&unpack,q->transport_data);
 Theorem law=use(occurrence_fact(q,"map-face-cycle-transport-anchor",args,Y,g),typed);
 Symbol dest=term(require_map_quiz_visit_target(s),q->t,term(boolean.Pair,q->match,i));
 law=fol_align_conclusion(law,eq_value(term(q->transport,args,test),dest));
 fol_fold_end(&unpack);
 return bool_implications_conjoin(inside,logic_eq_transitive(logic_eq_transitive(value,selected),law));
}

static Theorem occurrence_region_in(const QuizOccurrence *q,Symbol x,Theorem membership){
 Symbol region=require_map_region(q->s);
 Theorem definition=opened(region,q->map,q->K);
 ThmBody data=view(get_thm(definition)->f,require_select(q->s));
 Theorem w=proof_congruence(sets.In,proof_refl(x),definition);
 membership=fol_rewrite(fol_align_conclusion(membership,get_thm(w)->out),w);
 membership=fol_rewrite(membership,set_select_membership(x,data.x,data.y));
 membership=fol_rewrite(membership,proof_congruence(boolean.And,proof_refl(set_in(x,q->D)),fol_evaluate(x,data.y)));
 return fol_align_conclusion(logic_and_right(membership),set_in(x,q->K));
}

static Theorem occurrence_all(const QuizOccurrence *q,Symbol pre,unsigned kind){
 DefinitionState *s=q->s;Symbol env=term(boolean.Pair,q->map,term(boolean.Pair,q->ambient,q->K));
 Symbol op=kind==0?require_map_preembedding_typed(s):kind==1?require_map_preembedding_faces(s):require_map_preembedding_arities(s);
 Theorem statement=opened(op,env,q->graph);
 Symbol all=get_thm(statement)->f,x=fol_witness(all,false);
 Theorem at=fol_evaluate(x,fol_body(all,false));
 ThmBody row=view(get_thm(at)->f,boolean.Impl);
 Symbol h=both(q->g,row.x),pair=term(boolean.Pair,q->match,x);
 Theorem member=logic_and_right(logic_assume(h)),premise=logic_weaken(h,q->premise),value;
 if(kind){
  Theorem inside=occurrence_region_in(q,x,member);
  value=logic_and_right(use(occurrence_fact(q,"quiz-occurrence-point",q->t,pair,h),bool_implications_conjoin(premise,inside)));
  value=kind==1?logic_and_left(value):logic_and_right(value);
 }else{
  Symbol p=set_in(x,q->K),yes=both(h,p),no=both(h,unary(boolean.Not,p)),hx=term(q->at,q->graph,x);
  Theorem typed=use(occurrence_fact(q,"quiz-occurrence-point",q->t,pair,yes),bool_implications_conjoin(logic_weaken(yes,premise),logic_and_right(logic_assume(yes))));
  Theorem outside=occurrence_value_at(q,x,logic_weaken(no,member),logic_and_right(logic_assume(no)),false);
  outside=fol_align_conclusion(outside,eq_value(hx,q->anchor));
  Theorem there=logic_and_right(logic_and_right(logic_weaken(no,q->eligible)));
  there=fol_align_conclusion(there,set_in(q->anchor,q->H));
  there=logic_eq_rewrite(there,logic_eq_argument(sets.In,logic_eq_symmetry(outside),q->H,false));
  value=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(p))),logic_and_left(typed),there);
 }
 value=fol_align_conclusion(value,row.y);
 Theorem proved=fol_all_intro(all,logic_curry(value));
 proved=fol_rewrite_reverse(proved,statement);
 return fol_align_conclusion(proved,pre);
}

static Theorem occurrence_morphism(const QuizOccurrence *q,Symbol goal){
 Symbol fn_op=require_function(q->s),fn=unary(fn_op,q->graph),domain=require_function_domain(q->s);
 Symbol relation=require_relation(q->s),image=get_thm(q->graph_def)->f;
 Theorem graph_function=logic_from_truth(q->g,fun_graph_function(q->s,q->D,q->body));
 Theorem exact=chain(proof_diagonal_congruence(fn_op,q->graph_def),opened(fn_op,image,image));
 FolFold relation_fold;fol_unfold_begin(&relation_fold,relation);
 graph_function=fol_rewrite_reverse(fol_align_conclusion(graph_function,get_thm(exact)->f),exact);
 fol_fold_end(&relation_fold);
 Theorem graph_domain=logic_from_truth(q->g,fun_graph_domain(q->s,q->D,q->body));
 Theorem domain_view=chain(proof_diagonal_congruence(domain,q->graph_def),opened(domain,image,image));
 exact=proof_congruence(equality_axioms.Eq,domain_view,proof_refl(q->D));
 graph_domain=fol_rewrite_reverse(fol_align_conclusion(graph_domain,get_thm(exact)->f),exact);
 ThmBody all=view(view(goal,boolean.And).y,boolean.And),facts=view(all.y,boolean.And),rest=view(facts.y,boolean.And);
 Theorem typed=occurrence_all(q,facts.x,0),faces=occurrence_all(q,rest.x,1),arity=occurrence_all(q,rest.y,2);
 return bool_implications_conjoin(fol_align_conclusion(graph_function,fn),bool_implications_conjoin(graph_domain,
  bool_implications_conjoin(typed,bool_implications_conjoin(faces,arity))));
}

#include "quiz-occurrence-roots.inc"
#include "quiz-occurrence-child.inc"
#include "quiz-occurrence-attachment.inc"
#include "quiz-occurrence-child-attachment.inc"
#include "quiz-occurrence-root-child.inc"
#include "quiz-occurrence-forest.inc"
#include "quiz-source-suffix.inc"
#include "quiz-occurrence-connected.inc"

static Theorem quiz_occurrence_build(DefinitionState *s,Symbol target,unsigned kind){
 const char *common[]={"map-ring-kernel-face-closed","map-degree-match-visit","quiz-checked-source-visit"};
 const char *point[]={"quiz-checked-face-assignment","map-face-cycle-transport-point","structure-diagram-label-rows",
   "structure-quiz-face-view","map-closed-carrier","orbit-closed","orbit-self","orbit-subset"};
 for(unsigned i=0;i<sizeof common/sizeof *common;++i)(void)four_color_finitary_fact(s,common[i],X,Y);
 if(kind==0)for(unsigned i=0;i<sizeof point/sizeof *point;++i)(void)four_color_finitary_fact(s,point[i],X,Y);
 if(kind==1)(void)four_color_finitary_fact(s,"quiz-occurrence-point",X,Y);
 if(kind==2){
  (void)four_color_finitary_fact(s,"quiz-checked-row-index",X,Y);
  (void)four_color_finitary_fact(s,"map-face-cycle-transport-anchor",X,Y);
 }
 if(kind==3){
  const char *roots[]={"quiz-occurrence-visit-image","quiz-occurrence-face-morphism","structure-quiz-rotations",
   "structure-diagram-label-rows","map-degree-match-root-edge","structure-map-plain-connected","minimal-map-eligible"};
  for(unsigned i=0;i<sizeof roots/sizeof *roots;++i)(void)four_color_finitary_fact(s,roots[i],X,Y);
  (void)list_truth(s,"list-length-natural",X,Y);
 }
 if(kind!=3)(void)fun_graph_value(s,X,context.Bvar0,Y);
 if(kind==1){
  (void)fun_graph_function(s,X,context.Bvar0);
  (void)fun_graph_domain(s,X,context.Bvar0);
 }
 Symbol premise=require_quiz_occurrence_premise(s),scope=require_quiz_occurrence_map(s),value=require_quiz_occurrence_value(s),
   args=require_quiz_face_transport_data(s),at=require_graph_apply(s),head=require_quiz_source_face_head(s),
   index=require_quiz_source_face_index(s),orbit=require_map_face_orbit(s),check=four_color_quiz_require(s,QZ_CHECK);
 FolOperator ops[]={{premise,0,2},{scope,0,2},{value,0,2},{args,0,2},{at,0,2},{head,0,2},{index,0,2},{orbit,0,2},
  {require_map_face_cycle_transport(s),0,2},{require_map_darts(s),0,1},{require_map_ring_kernel(s),0,2},
  {require_map_face(s),0,1},{require_nat_cardinality(s),0,1},{require_closed_under(s),0,2},{require_map_region(s),0,2},
  {require_map_quiz_visit_target(s),0,2},{four_color_structure_require(s,SC_MAP),0,1},{four_color_structure_require(s,SC_AT),0,2},
  {four_color_structure_require(s,SC_CHECK),0,1},{check,0,1},{four_color_quiz_match_require(s,QM_CHECK),0,1},
  {require_part_map_exact_fit(s),0,2},{require_list_length(s),0,1},{require_select(s),2,2},{require_finite_orbit(s),0,2},
  {require_map_preembedding_typed(s),0,2},{require_map_preembedding_faces(s),0,2},{require_map_preembedding_arities(s),0,2},
  {require_function(s),0,1},{require_function_domain(s),0,1},{require_function_graph(s),2,2},{require_map_edge(s),0,1},{require_map_edge_central(s),0,2},
  {require_map_quiz_source_visit(s),0,2},{require_quiz_match_test_location(s),0,2},{require_map_quiz_location(s),0,2},
  {require_map_plain(s),0,1},{require_map_eligible(s),0,1},{four_color_structure_require(s,SC_LT),0,2},{require_to_nat(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody result=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 bool entire=kind==1||kind==3;
 Theorem given=logic_assume(result.x),p=entire?given:logic_and_left(given);
 Symbol match=entire?Y:p0(Y),x=p1(Y);
 QuizOccurrence q=occurrence_at(s,result.x,match,p,kind==0);
 Theorem answer=kind==0?occurrence_point(&q,x,logic_and_right(given)):kind==1?occurrence_morphism(&q,result.y):
  kind==2?occurrence_visit_image(&q,x,logic_and_right(given)):checked_roots(&q,result.y);
 answer=fol_align_conclusion(answer,result.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);return answer;
}
